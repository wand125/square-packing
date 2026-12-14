"""Verify a selected proof or all four, with isolated temporary builds.

Run with python3 -IB verify.py after installing the pinned Lean toolchain
and the dependencies from lake-manifest.json. See README.md.
"""
from __future__ import annotations

import argparse
import contextlib
import fcntl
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
TOOLCHAIN = "leanprover/lean4:v4.29.0-rc8"
LEAN_REV = "513160ea59dfd60defec325636bbc5215a8a6e7e"
MATHLIB_REV = "698d2b68b870f1712040ab0c233d34372d4b56df"
UPSTREAM_REV = "d9f827b14804c6d5a673d00d898c116389ceb789"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
PRIMARY = {
    "width": [
        "Domino." + name + suffix
        for name in ("free", "ten_free", "width", "even", "odd", "all")
        for suffix in ("_iff", "_minimum")
    ],
    "equality": [
        "Domino.Equal.classification_iff",
        "Domino.Equal.nine_iff",
        "Domino.Equal.nine_coordinates",
    ],
    "four": [
        "SquarePacking.rect4_lower",
        "SquarePacking.rect4_friedman",
        "DominoFour.Root.minimum_on_interval",
        "DominoFour.dn4",
    ],
    "stagger": [
        "Stagger.grid_bound",
        "Stagger.width_least",
        "Stagger.domino_least",
        "Stagger.all_cases",
    ],
}
TARGETS = {
    "width": ("DomAll", 58, 269),
    "equality": ("EqClass", 67, 299),
    "four": ("D4Final", 10, 120),
    "stagger": ("MeshSummary", 14, 77),
}
ROOTS = {
    "width": [n for n in PRIMARY["width"] if n.endswith("_minimum")],
    "equality": PRIMARY["equality"],
    "four": ["DominoFour.dn4"],
    "stagger": ["Stagger.width_least", "Stagger.all_cases"],
}
LITERAL = {
    "width": {"ExactType": 6},
    "equality": {"ExactType": 6, "ShapeType": 2},
    "four": {"ExactType": 1},
    "stagger": {"ExactType": 2},
}
FORBIDDEN = r"\b(sorry|admit|axiom|unsafe|native_decide|elab|run_cmd|run_tac|initialize)\b|#eval"


def say(*parts):
    print(*parts, flush=True)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def filename(name):
    return Path(name.replace(".", "/") + ".lean")


def check_hashes():
    """Cover the tool, the pinned versions, all proofs, tests and expected text."""
    text = (ROOT / "SHA256SUMS").read_text(encoding="utf-8")
    expected = {}
    for line in text.splitlines():
        checksum, name = line.split("  ")
        assert re.fullmatch("[a-f0-9]{64}", checksum)
        assert name not in expected
        expected[name] = checksum
    actual = {}
    for folder, dirs, files in os.walk(ROOT):
        dirs[:] = [name for name in dirs if not name.startswith(".")]
        for name in dirs + files:
            path = Path(folder) / name
            relative = path.relative_to(ROOT)
            assert not path.is_symlink(), relative
            if path.is_file() and not name.startswith(".") and str(relative) != "SHA256SUMS":
                actual[relative.as_posix()] = digest(path.read_bytes())
    changed = sorted(k for k in set(expected) | set(actual) if expected.get(k) != actual.get(k))
    assert not changed, f"Input or checksum mismatch: {changed}"
    assert (ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN
    return digest(text.encode())


def check_upstream():
    """Undo the documented port of Daniel's sources and check the original Git blobs."""
    root = ROOT / "four"
    source = json.loads((root / "upstream.json").read_bytes())
    assert source["repo"] == "evand/square-packing" and source["ref"] == UPSTREAM_REV
    assert source["license"] == "MIT"
    assert set(source["files"]) == {"LICENSE"} | {
        "lean/Sqpack/" + name + ".lean"
        for name in ("Basic", "Rect", "RectChain", "Rect3", "Rect4Core", "Rect4")
    }
    for path, meta in source["files"].items():
        if path == "LICENSE":
            data = (root / "LICENSE-upstream").read_bytes()
        else:
            name = path.removeprefix("lean/")
            text = (root / name).read_text(encoding="utf-8")
            if name in ("Sqpack/Basic.lean", "Sqpack/Rect4Core.lean"):
                text = "import Mathlib\n\n" + text[text.index("/-!"):]
            if name == "Sqpack/Rect4.lean":
                start = (root / "Sqpack/Rect4Lower.lean").read_text(encoding="utf-8")
                start = start.removesuffix("end SquarePacking\n")
                start = start.replace("import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse\n", "")
                text = start + text[text.index("/-! ## Constructions -/"):]
            data = text.replace("Set.mem_setOf_eq", "Set.mem_ofPred_eq").encode()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
        assert blob == meta["blob"], (path, blob)
    say("Upstream Git blobs checked", UPSTREAM_REV)


def sources(package):
    """Traverse only the imports reachable from the selected root."""
    target, count, total = TARGETS[package]
    base = ROOT / package
    src, seen = {}, set()

    def visit(module):
        if module in src:
            return
        assert re.fullmatch(r"(?:(?:Tn5|Sqpack)\.)?[A-Za-z][A-Za-z0-9_]*", module)
        assert module not in seen, module
        seen.add(module)
        data = (base / filename(module)).read_bytes()
        text = data.decode()
        assert not re.search(FORBIDDEN, text), module
        imports = re.findall(r"^import (\S+)$", text, re.M)
        assert imports
        for imp in imports:
            if not imp.startswith("Mathlib."):
                visit(imp)
        src[module] = data

    visit(target)
    assert len(src) == count, (package, len(src))
    actual = {p.relative_to(base) for p in base.rglob("*.lean")}
    checks = {Path("checks") / (n + ".lean") for n in LITERAL[package]}
    assert actual == {filename(m) for m in src} | checks
    # Explicit lemmas in these sources use one-line names with named scopes.
    # Generated helpers are covered by module replay and the dependency walks.
    names = []
    for module, content in src.items():
        scopes = []
        for line in content.decode().splitlines():
            if line.startswith(("namespace ", "section ")):
                scopes.append(tuple(line.split()))
            if line.startswith("end "):
                assert scopes.pop()[1] == line.split()[1]
            match = re.match(r"^(?:@\[simp\] )?(private )?(?:theorem|lemma) ([^\s(:]+)", line)
            if not match:
                continue
            namespaces = [n for kind, n in scopes if kind == "namespace"]
            name = ".".join(namespaces + [match[2]])
            full = f"_private.{module}.0.{name}" if match[1] else name
            names.append((module, name, full))
        assert not scopes, module
    assert len(names) == len({full for _, _, full in names}) == total
    assert set(PRIMARY[package]) <= {full for _, _, full in names}
    say("Inputs", package, len(src), "modules", len(names), "named theorems and lemmas")
    return src, names


@contextlib.contextmanager
def seat(folder):
    """Optional two-slot coordination on a shared POSIX host."""
    if not folder:
        yield
        return
    while True:
        for i in (0, 1):
            with (Path(folder) / f"lock{i}").open("rb") as handle:
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                yield
                return
        time.sleep(0.3)


def environment(args):
    if args.lean:
        lean = args.lean.resolve()
    else:
        with seat(args.locks):
            prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT,
                                             text=True, timeout=args.timeout)
        lean = Path(prefix.strip()) / "bin" / "lean"
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    packages = manifest["packages"]
    libs = []
    assert [p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB_REV]
    for pkg in packages:
        path = args.packages.resolve() / pkg["name"]
        rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"],
                                      text=True, timeout=15).strip()
        assert rev == pkg["rev"], f"Unexpected revision for {pkg['name']}"
        lib = path / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    assert any((lib / "Mathlib/Tactic.olean").is_file() for lib in libs), "Install the Mathlib cache"
    say("Mathlib", MATHLIB_REV, "verified Git revisions", len(packages))
    return lean, libs


def validate_axioms(out, names):
    for n in names:
        m = re.search("^'" + re.escape(n) + r"' depends on axioms: \[([^\]]+)\]$", out, re.M)
        if m:
            assert set(m[1].split(", ")) <= ALLOWED, n
        else:
            assert f"'{n}' does not depend on any axioms" in out, n


def chunks(items, size):
    for i in range(0, len(items), size):
        yield items[i:i+size]


def verify(package, args, lean, libs, tmp, src, names):
    target = TARGETS[package][0]
    base = ROOT / package
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp] + libs)),
               LEAN_SYSROOT=str(lean.parent.parent), LEAN_NUM_THREADS="1",
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    env.pop("LEAN_SRC_PATH", None)

    def run(cmd, code=""):
        with seat(args.locks):
            started = time.monotonic()
            p = subprocess.run([lean, "-j1", *cmd], cwd=tmp, env=env, input=code,
                               capture_output=True, encoding="utf-8", timeout=args.timeout)
            elapsed = round(time.monotonic() - started, 3)
        if args.locks:
            # Give other jobs a chance to use a shared slot between calls.
            time.sleep(0.35)
        if p.returncode or p.stderr or re.search(r"warning:|error:|sorryAx", p.stdout):
            raise RuntimeError(p.stdout + p.stderr)
        return p.stdout, elapsed

    version, _ = run(["--version"])
    assert "4.29.0-rc8" in version and LEAN_REV in version
    say(version.strip())
    assert not list(tmp.iterdir())
    for name, contents in src.items():
        file = filename(name)
        (tmp / file).parent.mkdir(parents=True, exist_ok=True)
        (tmp / file).write_bytes(contents)
        obj = file.with_suffix(".olean")
        out, seconds = run(["-o", str(obj), str(file)])
        # A short name inside a namespace is printed fully qualified by Lean.
        for local in re.findall(r"^#print axioms (\S+)$", contents.decode(), re.M):
            qualified, = [full for mod, n, full in names
                          if mod == name and (n == local or n.endswith("." + local))]
            validate_axioms(out, [qualified])
        say("compiled", name, digest(contents), digest((tmp / obj).read_bytes()), seconds, "s")

    def batch(group, replay=False):
        if replay:
            code = "import LeanChecker\n"
            code += "".join("#eval replayFromImports " + chr(96) + m + "\n" for m in group)
        else:
            code = f"import {target}\nopen Lean Elab Command\n"
            for m, n, full in group:
                if n == full:
                    code += f"#check {n}\n#print axioms {n}\n"
                else:
                    code += f"""run_cmd do
  let id := mkIdent (Name.append (.num `_private.{m} 0) `{n})
  elabCommand (← `(#check $id:ident))
  elabCommand (← `(#print axioms $id:ident))
"""
        try:
            out, seconds = run(["--stdin"], code)
        except subprocess.TimeoutExpired:
            if len(group) == 1:
                raise
            say("Splitting a timed-out batch of", len(group))
            batch(group[:len(group)//2], replay)
            batch(group[len(group)//2:], replay)
            return
        if replay:
            say("replayed", *group, seconds, "s")
        else:
            validate_axioms(out, [full for _, _, full in group])
            say("checked", len(group), "statements and axiom closures", seconds, "s")

    for group in chunks(names, 36):
        batch(group)
    for group in chunks(list(src), 4):
        batch(group, replay=True)

    # No regeneration mode: both reference files are fixed inputs.
    statements, ax = "", ""
    for block in chunks(PRIMARY[package], 4):
        query = f"import {target}\n"
        query += "".join(f"#check {n}\n" for n in block)
        query += "".join(f"#print axioms {n}\n" for n in block)
        answer, _ = run(["--stdin"], query)
        validate_axioms(answer, block)
        off = answer.index("'" + block[0] + "' ")
        statements += answer[:off]
        ax += answer[off:]
    for name, actual in (("statement", statements), ("axioms", ax)):
        expected = base / "expected" / (name + ".txt")
        assert actual.encode() == expected.read_bytes(), f"Mismatch in {package}/expected/{name}.txt"
    say("Matched", len(PRIMARY[package]), "primary statements and axiom reports")

    for name, count in LITERAL[package].items():
        script = (base / "checks" / (name + ".lean")).read_text(encoding="utf-8")
        assert not re.search(FORBIDDEN, script)
        literal = re.findall(r"^#print axioms (audited_\w+)$", script, re.M)
        assert len(literal) == len(set(literal)) == count
        out, seconds = run(["--stdin"], script)
        validate_axioms(out, literal)
        say("Checked", name, *literal, seconds, "s")

    # TraceProof is a separate diagnostic. No proof imports it.
    (tmp / "TraceProof.lean").write_bytes((ROOT / "TraceProof.lean").read_bytes())
    (tmp / "modules.txt").write_text("".join(m + "\n" for m in src), encoding="utf-8")
    for name in ROOTS[package]:
        out, _ = run(["--run", "TraceProof.lean", target, "modules.txt", name])
        assert out.endswith("OK\n")
        lines = [line.split("\t") for line in out.splitlines()]
        assert {row[1] for row in lines if row[0] == "module"} == set(src)
        summary, = [row for row in lines if row[0] == "result"]
        assert summary[1] == name
        visits = [row for row in lines if row[0] == "visit"]
        assert {row[1] for row in visits} == {name}
        assert len({row[2] for row in visits}) == int(summary[2])
        assert len({row[3] for row in visits}) == int(summary[3])
        say("walk", *summary[1:])
    for module, source in src.items():
        assert (tmp / filename(module)).read_bytes() == source
    say("Passed", package, len(src), "modules compiled and replayed,", len(names), "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", nargs="?", choices=TARGETS, help="default: all four in order")
    parser.add_argument("--lean", type=Path, help="the pinned toolchain's bin/lean")
    parser.add_argument("--packages", type=Path, default=Path(os.getenv("DOMINO_PACKAGES", ROOT / ".lake/packages")))
    parser.add_argument("--locks", type=Path, default=os.getenv("DOMINO_LOCKS"), help="directory with lock0 and lock1")
    parser.add_argument("--timeout", type=int, default=55, help="seconds per Lean process")
    parser.add_argument("--inputs-only", action="store_true", help="static inspection only")
    args = parser.parse_args()
    assert args.timeout > 0
    signature = check_hashes()
    say("SHA256SUMS", signature)
    check_upstream()
    selected = [args.package] if args.package else list(TARGETS)
    prepared = {p: sources(p) for p in selected}
    if args.inputs_only:
        say("Static inputs checked. No Lean processes were run.")
        return
    lean, libs = environment(args)
    for pkg in selected:
        with tempfile.TemporaryDirectory(prefix="domino-") as temp:
            verify(pkg, args, lean, libs, Path(temp), *prepared[pkg])
    assert check_hashes() == signature
    say("VERIFIED", *selected)


if __name__ == "__main__":
    main()
