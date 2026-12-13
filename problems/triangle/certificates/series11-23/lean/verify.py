"""Compile only the supplied Lean sources, check every named theorem and
replay all local modules. Requires Lean and prebuilt Mathlib dependencies.
Run with python3 -IB verify.py. No files are downloaded by this script.
"""
import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Use python3 -IB verify.py")
ROOT = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--lean", help="explicit path to the pinned Lean executable")
p.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages")
p.add_argument("--timeout", type=int, default=180, help="seconds per invocation")
args = p.parse_args()
modules = ("GridBase GridApex GridVertex GridChord GridEdge GridMesh GridCover "
           "GridSquare GridPosition GridBound").split()
if args.lean:
    lean = Path(args.lean).resolve()
else:
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True)
    lean = Path(prefix.strip()) / "bin" / "lean"
manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
libs = [args.packages.resolve() / pkg["name"] / ".lake/build/lib/lean"
        for pkg in manifest["packages"]]
libs = [lib for lib in libs if lib.is_dir()]
assert any((lib / "Mathlib/Data/Real/Sqrt.olean").is_file() for lib in libs), \
    "Build the dependencies first, or pass --packages"
assert [pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib"] == [
    "698d2b68b870f1712040ab0c233d34372d4b56df"]


@contextlib.contextmanager
def slot():
    """Optional coordination for a shared build host."""
    folder = os.environ.get("EQUIGRID_LOCKS")
    if folder is None:
        yield
        return
    import fcntl
    while True:
        for index in range(2):
            with (Path(folder) / ("lock" + str(index))).open("rb") as stream:
                try:
                    fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                yield
                return
        time.sleep(0.3)


def run(tmp, cmd, code=""):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp] + libs)),
               LEAN_SYSROOT=str(lean.parent.parent), LEAN_NUM_THREADS="1")
    with slot():
        result = subprocess.run([lean, "-j1", *cmd], text=True, input=code, env=env,
                                capture_output=True, cwd=tmp, timeout=args.timeout)
    out = result.stdout + result.stderr
    if result.returncode or "warning:" in out:
        raise RuntimeError(out)
    return out


def verify(tmp):
    version = run(tmp, ["--version"])
    assert "4.29.0-rc8" in version and "513160ea59dfd60defec325636bbc5215a8a6e7e" in version
    print("Lean 4.29.0-rc8, commit 513160ea59dfd60defec325636bbc5215a8a6e7e")
    print("Mathlib commit 698d2b68b870f1712040ab0c233d34372d4b56df")
    names = []
    for i, mod in enumerate(modules):
        file = mod + ".lean"
        data = (ROOT / file).read_bytes()
        text = data.decode()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|elab|run_cmd|run_tac|initialize)\b|#eval", text)
        imports = re.findall(r"^import (\S+)$", text, re.M)
        assert imports and all(m.startswith("Mathlib.") or m in modules[:i] for m in imports)
        assert re.findall(r"^namespace (\S+)$", text, re.M) == ["EquiGrid"]
        names.extend("EquiGrid." + n for n in re.findall(r"^theorem (\S+)", text, re.M))
        (tmp / file).write_bytes(data)
        run(tmp, ["-o", mod + ".olean", file])
        print("compiled", file, hashlib.sha256(data).hexdigest(), flush=True)
    assert len(names) == len(set(names))
    assert all("EquiGrid." + key in names for key in
               ["cover", "count", "captured", "lower_bound", "fifty_six", "sixty_seven"])
    checks = "".join(f"#check {n}\n#print axioms {n}\n" for n in names)
    out = run(tmp, ["--stdin"], "import GridBound\n" + checks)
    for name in names:
        match = re.search("^'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]$", out, re.M)
        assert match and set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name
    print(out[out.index("EquiGrid.lower_bound "):].strip())
    print("Standard axiom check passed for", len(names), "theorems", flush=True)
    for i in range(0, len(modules), 2):
        group = modules[i:i+2]
        replay = "".join("#eval replayFromImports " + chr(96) + m + "\n" for m in group)
        run(tmp, ["--stdin"], "import LeanChecker\n" + replay)
        print("replayed", *group, flush=True)
    for mod in modules:
        file = mod + ".lean"
        assert (tmp / file).read_bytes() == (ROOT / file).read_bytes()
    print("OK", len(modules), "local modules built and replayed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="equi-grid-") as folder:
        verify(Path(folder))
