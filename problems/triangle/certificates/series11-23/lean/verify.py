"""Compile the grid proof and the optional exact witness, check every named theorem and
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
p.add_argument("--lower-only", action="store_true", help="verify only the ten lattice modules")
p.add_argument("--entries", type=Path, help="use a separate, SHA-checked ExactEntries.lean")
args = p.parse_args()
if args.lower_only and args.entries:
    p.error("--lower-only does not take --entries")
modules = ("GridBase GridApex GridVertex GridChord GridEdge GridMesh GridCover "
           "GridSquare GridPosition GridBound").split()
theorems = ["lower_bound", "fifty_six", "sixty_seven"]
if not args.lower_only:
    modules += ["ExactRoot", "ExactData", "ExactSupport", "ExactSeparation",
                "ExactEntries", "ExactScale", "ExactWitness"]
    theorems += ["unit_witness", "packing_iff", "minimum"]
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
    source = {}
    if not args.lower_only:
        source["ExactEntries"] = entries()
    for i, mod in enumerate(modules):
        file = mod + ".lean"
        if mod not in source:
            source[mod] = (ROOT / file).read_bytes()
        data = source[mod]
        text = data.decode()
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|elab|run_cmd|run_tac|initialize)\b|#eval", text)
        imports = re.findall(r"^import (\S+)$", text, re.M)
        assert imports and all(m.startswith("Mathlib.") or m in modules[:i] for m in imports)
        names += declared(text)
        (tmp / file).write_bytes(data)
        run(tmp, ["-o", mod + ".olean", file])
        print("compiled", file, hashlib.sha256(data).hexdigest(), flush=True)
    assert len(names) == len(set(names))
    assert all("EquiGrid." + key in names for key in ["cover", "count", "captured"] + theorems)
    target = f"import {modules[-1]}\n"
    expected(tmp, target)
    for start in range(0, len(names), 90):
        group = names[start:start+90]
        commands = "".join(f"#check {n}\n#print axioms {n}\n" for n in group)
        out = run(tmp, ["--stdin"], target + commands)
        for n in group:
            match = re.search("^'" + re.escape(n) + r"' depends on axioms: \[([^\]]+)\]$", out, re.M)
            if not match:
                assert f"'{n}' does not depend on any axioms" in out, n
                continue
            assert set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, n
    print("Standard axiom check passed for", len(names), "theorems", flush=True)
    for i in range(0, len(modules), 2):
        group = modules[i:i+2]
        replay = "".join("#eval replayFromImports " + chr(96) + m + "\n" for m in group)
        run(tmp, ["--stdin"], "import LeanChecker\n" + replay)
        print("replayed", *group, flush=True)
    for mod in modules:
        file = mod + ".lean"
        assert (tmp / file).read_bytes() == source[mod]
        if mod != "ExactEntries":
            assert (ROOT / file).read_bytes() == source[mod]
    print(len(modules), "local modules built and replayed")


def entries():
    digest, name = (ROOT / "generated.sha256").read_text().split()
    assert name == "ExactEntries.lean"
    if args.entries:
        data = args.entries.read_bytes()
    else:
        src = ROOT.parent / "n56.json"
        assert hashlib.sha256(src.read_bytes()).hexdigest() == \
            "998a46a404b1f3fbb42aa4883271df6948a0ecead33c169f6602651dcb9cdafa"
        encoder = ROOT.parents[2] / "tools" / "encode56.py"
        data = subprocess.check_output([sys.executable, "-IB", encoder, "--input", src],
                                       timeout=args.timeout)
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("Generated input does not match generated.sha256")
    print("checked", name, digest, flush=True)
    return data


def declared(source):
    namespaces, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end "):
            assert namespaces and namespaces.pop() == line.split()[1]
        m = re.match(r"^(?:@\[simp\] )?theorem (\S+)", line)
        if m:
            names.append(".".join(namespaces + [m[1]]))
    assert not namespaces and names
    return names


def expected(tmp, target):
    checks = "".join(f"#check EquiGrid.{n}\n" for n in theorems)
    axioms = "".join(f"#print axioms EquiGrid.{n}\n" for n in theorems)
    src = target + "set_option pp.funBinderTypes true\n" + checks + axioms
    out = run(tmp, ["--stdin"], src)
    ix = out.index("'EquiGrid.lower_bound'")
    base = ROOT / "expected"
    if args.lower_only:
        base /= "lower"
    for name, actual in [("statement.txt", out[:ix]), ("axioms.txt", out[ix:])]:
        if actual.encode("utf-8") != (base / name).read_bytes():
            raise ValueError("Lean output differs from " + name)
    print(out, end="", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="equi-grid-") as folder:
        verify(Path(folder))
    print("VERIFIED")
