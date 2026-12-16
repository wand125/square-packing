"""Check the release and its two recorded builds without executing Lean.
Use python3 -IB check.py on Python 3.10 or later.
Optional --zip OUTPUT creates a deterministic uncompressed ZIP outside this folder.
"""
import argparse
import csv
import io
from pathlib import Path
import re
import sys
import zipfile

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Please use python3 -IB check.py")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "Kit"))
from inspect_source import (PUBLIC, SAFE, check_data, check_tree, encode,
                            read_manifest, require, sha, sha_file)

INPUTS = "ad824999449dd23333a74f821ddd3a66788fbfb7e237b8fc88941507cf165192"
OBJECTS = "3b7d6b536559881721054d7d09fb5056bbfcdfef2d7c1b6ab15626006ed1d94a"


def table(name, header):
    source = HERE / "evidence" / (name + ".tsv")
    rows = csv.reader(io.StringIO(source.read_text("utf-8")), delimiter="\t")
    cols = next(rows)
    require(cols == header.split(), "header " + name)
    return [dict(zip(cols, row, strict=True)) for row in rows]


def inputs(rows):
    path = HERE / "evidence/inputs.tsv"
    require(sha_file(path) == INPUTS, "frozen Lean inventory")
    required = [r["file"] for r in rows.values()]
    required.extend(r["audit"] for r in rows.values() if "audit" in r)
    items = table("inputs", "path bytes sha256")
    require([r["path"] for r in items] == sorted(required), "Lean inventory")
    require(len(items) == 121, "Lean file count")
    for r in items:
        f = HERE / "Kit" / r["path"]
        require(f.stat().st_size == int(r["bytes"]) and sha_file(f) == r["sha256"],
                "Lean input " + r["path"])


def builds(rows):
    items = table("builds", "module source_sha256 parents audit_sha256 new_compile "
                  "replay type_audit first_olean_sha256 rebuild_olean_sha256 "
                  "first_output_sha256 rebuild_output_sha256")
    require([t["module"] for t in items] == list(rows), "module sequence")
    objects = {}
    for t in items:
        name = t["module"]
        r = rows[name]
        require(t["source_sha256"] == r["source"] and t["parents"] == ",".join(r["parents"]),
                "source or parents " + name)
        require(t["new_compile"] == t["replay"] == "pass", "compile or replay " + name)
        require(t["type_audit"] == ("pass" if "audit" in r else "-") and
                t["audit_sha256"] == r.get("check", "-"), "audit " + name)
        expected = t["first_olean_sha256"]
        require(re.fullmatch("[a-f0-9]{64}", expected) and expected == t["rebuild_olean_sha256"],
                "object comparison " + name)
        require(re.fullmatch("[a-f0-9]{64}", t["first_output_sha256"]) and
                t["first_output_sha256"] == t["rebuild_output_sha256"], "output " + name)
        objects[name] = expected
    require(sha_file(HERE / "evidence/builds.tsv") == "b5c8af7248ac619323da98be6e9860754ef596e17891ec9cf6e3c960b2518beb",
            "published build table")
    require(sha(encode(objects)) == OBJECTS, "recorded object hashes")


def axioms(rows):
    actual = table("axioms", "audit theorem axioms")
    lines = [(r["audit"], name) for r in rows.values() for name in r.get("names", [])]
    require([(t["audit"], t["theorem"]) for t in actual] == lines, "query list")
    require({name for _, name in lines} >= set(PUBLIC), "final theorem coverage")
    for t in actual:
        deps = [] if t["axioms"] == "-" else t["axioms"].split(",")
        require(deps == sorted(set(deps)) and set(deps) <= SAFE, "axioms " + t["theorem"])

    require(sha_file(HERE / "evidence/axioms.tsv") == "3935b0ec29bacebd7baeba79b2f70c86923c9cdda3cb812a4264c24e179bfcfa",
            "published axiom table")


def make_zip(files, destination):
    path = destination.resolve()
    require(not path.is_relative_to(HERE) and not path.exists(), "choose a new path outside the release")
    with zipfile.ZipFile(path, "x", compression=zipfile.ZIP_STORED) as z:
        for name in sorted(files):
            data = (HERE / name).read_bytes()
            require(sha(data) == files[name], "changed while reading " + name)
            info = zipfile.ZipInfo("n11-four-sections/" + name, (2026, 12, 16, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data)
    print("ZIP SHA-256", sha_file(path))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, metavar="OUTPUT")
    args = parser.parse_args()
    files, digest = read_manifest(HERE)
    rows, _, _, sizes, _ = check_tree()
    numeric = check_data(rows)
    inputs(rows)
    builds(rows)
    axioms(rows)
    print("P1 Clip r9. Static checks passed. No Lean process was started.")
    print("Lean files: 114 modules, 7 audits, 21 type examples, 32 axiom reports.")
    print("All 114 pairs of recorded object hashes agree.")
    print("Updates:", numeric["steps"], "groups:", numeric["groups"])
    print("Release manifest SHA-256", digest)
    if args.zip:
        make_zip({**files, "SHA256SUMS": digest}, args.zip)


if __name__ == "__main__":
    main()
