"""Rebuild the lattice inputs and check the exact 56-square construction.

Use --seed in the repository to verify the six-point lemma with checker/check.py.
The proof extending that lemma to all m >= 4 is in README.md.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SEED = "a43d8161b81a7150235910a4d4b97d3ff81fa0adc3871222cce4bf21c0a03ca0"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def triples(total):
    for x in range(total + 1):
        for y in range(total + 1 - x):
            yield x, y, total - x - y


def lattice(m):
    # Distance coordinates are d + q times the three nonnegative indices.
    # Unit lattice steps add 1 to one index and subtract 1 from another.
    keys = list(triples(m - 2))
    index = {p: i for i, p in enumerate(keys)}
    points, pairs = [], []
    for i, (r, u, v) in enumerate(keys):
        points.append({
            "x": f"{1 + u + F(r, 2)}+1/3*sqrt3",
            "y": f"1/3+{F(1, 3) + F(r, 2)}*sqrt3",
            "w": "1",
        })
        for next_key in ((r, u+1, v-1), (r+1, u-1, v), (r+1, u, v-1)):
            if next_key in index:
                pairs.append([i, index[next_key]])
    data = {"L": f"{m}+2/3*sqrt3", "symmetry": "D3",
            "points": points, "pairs": pairs}
    require(len(points) == m*(m-1)//2, "point count")
    require(len(pairs) == 3*(m-1)*(m-2)//2, "edge count")
    for shift in triples(m-4):
        for seed in triples(2):
            key = tuple(k + s for k, s in zip(shift, seed))
            require(key in index, "missing translated point")
    return data


def encode(certificate):
    return json.dumps(certificate, indent=1).encode("ascii")


def check_receipts():
    history = json.loads((HERE / "receipts.json").read_bytes())
    rows = history["records"]
    require([row["m"] for row in rows] == list(range(11, 24)), "index range")
    for row in rows:
        m = row["m"]
        data = lattice(m)
        require(row["L"] == data["L"] and row["pairs"] == len(data["pairs"]), "size")
        require(row["n"] - 1 == row["points"] == len(data["points"]), "weight count")
        require(row["total_weight"] == str(row["points"]), "weight")
        require(row["certificate_sha256"] == sha256(encode(data)).hexdigest(), "digest")
        rec = row["subdivision"]
        require(rec["status"] == "verified" and rec["uncertified"] == 0, "subdivision")
        require(0 < rec["max_depth"] <= rec["max_depth_limit"] == 60, "depth")
        require(("sweep" in row) == (m in (11, 12)), "sweep coverage")
        if "sweep" in row:
            sweep = row["sweep"]
            require(sweep["status"] == "verified" and sweep["min_capture_weight"] == "1",
                    "sweep result")
    print("OK 13 regenerated inputs, SHA-256 hashes, inclusions and historic summaries")


def check_seed(run, checker):
    seed = encode(lattice(4))
    require(sha256(seed).hexdigest() == SEED, "six-point input digest")
    if not run:
        print("Six-point input matched. Use --seed to run the capture checker.")
        return
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "six_points.json"
        path.write_bytes(seed)
        command = [sys.executable, "-IB", str(checker), str(path),
                   "--n", "7", "--max-depth", "36", "--jobs", "1"]
        run_result = subprocess.run(command, check=True, stdout=subprocess.PIPE)
    r = json.loads(run_result.stdout)
    require(r["certificate_sha256"] == SEED and r["L"] == "4+2/3*sqrt3", "seed input")
    require(r["points"] == 6 and r["pairs"] == 9 and r["total_weight"] == "6",
            "seed weights")
    require(r["n"] == 7 and r["total_weight_lt_n"] and r["status"] == "verified",
            "capture not verified")
    require(r["uncertified"] == 0 and r.get("excluded_leaves", 0) == 0 and
            r.get("exclusions", 0) == 0 and r.get("segments", 0) == 0 and
            r["features"] == 0, "unresolved or extra conditions")
    print(f"OK six-point capture lemma, {r['nodes']} nodes, zero uncertified")


# Arithmetic in Q(sqrt(3)). A scalar is a pair of exact rational coefficients.
def number(pair):
    require(isinstance(pair, list) and len(pair) == 2 and
            all(isinstance(z, str) for z in pair), "coefficient format")
    return tuple(map(F, pair))


def point(coords):
    require(isinstance(coords, list) and len(coords) == 2, "coordinate format")
    return tuple(map(number, coords))


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c+3*b*d, a*d+b*c


def nonnegative(x):
    a, b = x
    if b == 0:
        return a >= 0
    if b > 0:
        return a >= 0 or 3*b*b >= a*a
    return a >= 0 and a*a >= 3*b*b


def vector(a, b):
    return minus(b[0], a[0]), minus(b[1], a[1])


def dot(u, v):
    return plus(times(u[0], v[0]), times(u[1], v[1]))


def edges(vertices):
    return [vector(a, b) for a, b in zip(vertices, vertices[1:] + vertices[:1])]


def check_square(tile):
    require(len(tile) == 4, "corner count")
    u, v, w, z = edges(tile)
    require(dot(u, u) == dot(v, v) == (1, 0) and dot(u, v) == (0, 0),
            "unit orthogonal edges")
    require(w == vector(tile[1], tile[0]) and z == vector(tile[2], tile[1]),
            "opposite edges")
    for x, y in tile:
        # 0 <= y <= min(sqrt(3)*x, sqrt(3)*(L-x)).
        t = times((0, 1), x)
        require(nonnegative(y) and nonnegative(minus(t, y)) and
                nonnegative(minus((2, 11), plus(t, y))), "outside triangle")


def separated(p, r):
    # For each edge of P orient its line so P lies on the left.
    # The axis test includes contacts by allowing zero signed distance.
    for tile, other in ((p, r), (r, p)):
        for a, (x, y) in zip(tile, edges(tile)):
            normal = y, minus((0, 0), x)
            if not all(nonnegative(dot(normal, vector(v, a))) for v in tile):
                normal = minus((0, 0), y), x
            if all(nonnegative(dot(normal, vector(a, v))) for v in other):
                return True
    return False


def check_packing(path):
    data = json.loads(path.read_bytes())
    require(data["format"] == "packing-certificate/1" and
            data["field"] == {"generator": "sqrt3", "minpoly": ["-3", "0", "1"],
                             "interval": ["1", "2"]}, "number field")
    triangle = data["container"]
    require(triangle["kind"] == "equilateral_triangle" and
            number(triangle["side"]) == (11, F(2, 3)), "triangle side")
    expected = [((0, 0), (0, 0)), ((11, F(2, 3)), (0, 0)),
                ((F(11, 2), F(1, 3)), (1, F(11, 2)))]
    require(list(map(point, triangle["vertices"])) == expected, "triangle vertices")
    tiles = [list(map(point, t["vertices"])) for t in data["squares"]]
    require(data["n"] == len(tiles) == 56, "square count")
    for tile in tiles:
        check_square(tile)
    for i, j in combinations(range(56), 2):
        require(separated(tiles[i], tiles[j]), f"overlap of {i} and {j}")
    print("OK 56 closed unit squares, 224 vertices, 1540 pairs, side 11+2/sqrt(3)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", action="store_true",
                        help="also check the six-point lemma using the repository checker")
    parser.add_argument("--checker", type=Path, default=HERE.parent.parent / "checker/check.py",
                        help="path to the trusted six-point checker for --seed")
    args = parser.parse_args()
    check_receipts()
    check_packing(HERE / "n56.json")
    check_seed(args.seed, args.checker)


if __name__ == "__main__":
    main()
