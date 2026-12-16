"""Compare every Section 5 window against both Lean tables and the Section 11 example.
Read strings and exact fractions only. No Lean executable is required.
"""
import contextlib
from fractions import Fraction as F
import io
from pathlib import Path
import re
import runpy
import sys

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Run with python3 -IB")

ROOT = Path(__file__).resolve().parents[1]
GEO = (ROOT / "Kit/src/GeoNat.lean").read_text("utf-8")
NEAR = (ROOT / "Kit/src/ElevenNear.lean").read_text("utf-8")
with contextlib.redirect_stdout(io.StringIO()):
    example = runpy.run_path(str(ROOT / "examples/priority.py"))
names = "ABCDEFGIPJK"
assert len(names) == 11
where = GEO.split("def place : Nat → Nat\n", 1)[1].split("\n\n", 1)[0]
place = {int(i) if i != "_" else 11: int(t) for i, t in re.findall(r"\| (\d+|_) => (\d+)", where)}
slots = sorted(example["window"])
assert slots == [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11]
assert sorted(place[i] for i in slots) == list(range(11))
target = {}
for i, coords, lo, hi in re.findall(r"\| (\d+|_) => ⟨⟨([0-9,]+)⟩,(\d+),(\d+)⟩", GEO):
    box = [F(int(x), 10**6) for x in coords.split(",")]
    slope = [F(int(x) - 1000, 1000) for x in (lo, hi)]
    target[int(i) if i != "_" else 10] = [*box, *slope]
assert len(target) == 11
S = F("3.877084")
half = F("0.5")
shift = {"a": half, "b": S - half, "(b-1)": S - half - 1}
delta = F(".05")


def ranges(text):
    if text.endswith(r"\pm.05"):
        label = text[:-len(r"\pm.05")]
        center = shift[label]
        return [center - delta, center + delta], label
    assert text.startswith("[") and text.endswith("]")
    return list(map(F, text[1:-1].split(","))), None


def example_check(column, endpoints, direction):
    for value, number in zip(column, endpoints, strict=True):
        actual = example["I"](number)
        if direction in ("b", "(b-1)"):
            actual = example["L"] - S + number
        assert (actual.l, actual.r) == (value.l, value.r)


for file in ("PROOF.md", "PROOF.ja.md"):
    body = (ROOT / file).read_text("utf-8")
    records = re.findall(r"^\| ([0-9]+) \| ([A-Z]) \| \$([^$]+)\$ \| \$([^$]+)\$ \| \$([^$]+)\$ \|$", body, re.M)
    assert [int(row[0]) for row in records] == slots
    for i, name, x, y, slope in records:
        slot = int(i)
        j = place[slot]
        assert names[j] == name
        expected = []
        for column, raw in zip(example["window"][slot], (x, y, slope), strict=True):
            endpoints, direction = ranges(raw)
            assert len(endpoints) == 2
            example_check(column, endpoints, direction)
            expected.extend(endpoints)
        assert expected == target[j]
        if name in "ABDE":
            assert f"{name} : close (S {j}) (d.pose {j})" in NEAR
            assert "Band a (b.x-0.05) (b.x+0.05) (b.y-0.05) (b.y+0.05) (-0.05) 0.05" in NEAR
        else:
            rest = NEAR.split(f"{name} : Band (S {j}) ", 1)[1].splitlines()[0]
            assert [F(s.strip("()")) for s in rest.split()] == expected
print("All 11 windows agree in both manuscripts, the example and the two Lean source tables.")
