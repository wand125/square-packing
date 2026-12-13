"""Convert the exact 56-square certificate to a temporary Lean input.

All directions suggested below, and every integer in each tile record,
are checked again inside Lean. No search or numerical tolerance is used.
"""
import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import sys

DEFAULT = Path(__file__).resolve().parent.parent / "certificates/series11-23/n56.json"


def nonnegative(u, v):
    """Test u + v sqrt(3) >= 0, with integers u and v."""
    if v >= 0:
        return u >= 0 or u*u <= 3*v*v
    return u >= 0 and 3*v*v <= u*u


def tile(record):
    p, q, r, t = [[[Fraction(z) for z in value] for value in pt]
                  for pt in record["vertices"]]
    center = [[(a+b)/2 for a, b in zip(x, y)] for x, y in zip(p, r)]
    direction = [[a-b for a, b in zip(x, y)] for x, y in zip(q, p)]
    assert not direction[0][1] and not direction[1][1]
    c, s = direction[0][0], direction[1][0]
    assert c*c+s*s == 1
    assert t == [[p[0][0]-s, p[0][1]], [p[1][0]+c, p[1][1]]]
    assert r == [[q[0][0]-s, q[0][1]], [q[1][0]+c, q[1][1]]]
    values = center[0]+center[1]+[c, s]
    den = lcm(*(v.denominator for v in values))
    return (den,)+tuple(int(v*den) for v in values)


def high(p, a, b):
    _, x, u, y, v, c, s = p
    return 2*(a*x+b*y)+abs(a*c+b*s)+abs(b*c-a*s), 2*(a*u+b*v)


def digit(p, q):
    for i, square in enumerate([p, q]):
        c, s = square[-2:]
        for j, (a, b) in enumerate([(c, s), (-c, -s), (-s, c), (s, -c)]):
            u, v = high(p, a, b)
            w, z = high(q, -a, -b)
            if nonnegative(-q[0]*u-p[0]*w, -q[0]*v-p[0]*z):
                return 4*i+j
    raise ValueError("no candidate axis")


def rows(src):
    cert = json.loads(src.read_bytes())
    assert cert["container"]["side"] == ["11", "2/3"]
    tiles = list(map(tile, cert["squares"]))
    assert len(tiles) == cert["n"] == 56
    for i, p in enumerate(tiles):
        k = sum(digit(p, q)*8**j for j, q in enumerate(tiles[i+1:]))
        n, x, u, y, v, c, s = p
        yield i, f"⟨{n},⟨{x},{u}⟩,⟨{y},{v}⟩,{c},{s}⟩", k


def generate(src):
    entries = list(rows(src))
    out = ["import ExactSeparation", "namespace EquiGrid.Witness"]
    for i, record, _ in entries:
        out.append(f"def p{i} : Tile := {record}")
    out.append("def L56 : List Tile := []")
    for i, _, _ in reversed(entries):
        out.append(f"def L{i} : List Tile := p{i} :: L{i+1}")
    for i, _, k in entries:
        out.append(f"theorem ok{i} : p{i}.valid = true := by decide +kernel")
        out.append(f"theorem row{i} : p{i}.row L{i+1} {k} = true := by decide +kernel")
    out.append("theorem ready56 : Tile.Ready L56 := Tile.ready_nil")
    for i, _, _ in reversed(entries):
        out.append(f"theorem ready{i} : Tile.Ready L{i} := Tile.prepend ok{i} row{i} ready{i+1}")
    out.append("end EquiGrid.Witness")
    return ("\n".join(out)+"\n").encode("utf-8")


if __name__ == "__main__":
    if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode):
        raise SystemExit("Use python3 -IB encode56.py")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=DEFAULT)
    args = parser.parse_args()
    sys.stdout.buffer.write(generate(args.input))
