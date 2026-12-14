"""Integer geometry check for a nested arrangement of translated rectangles.

No search code, interval file, count formula, trigonometry or floating point.
Homogeneous point (X,Y,D) denotes (X/D,Y/D), D positive. All hulls are CCW.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def need(ok, what):
    if not ok:
        raise ValueError(what)


def integers(row, size):
    need(type(row) is list and len(row) == size and all(type(x) is int for x in row),
         'expected a list of integers')


def hull(points, turn):
    """Upper and lower monotone chains of lexicographically sorted points."""
    def side(seq):
        out = []
        for p in seq:
            while len(out) > 1 and turn(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    poly = side(points) + side(reversed(points))
    need(len(poly) >= 3, 'zero area')
    return poly


def turn_xy(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])


def line(a, b):
    x, y, q = a
    u, v, d = b
    return y*d-v*q, u*q-x*d, x*v-y*u


def turn_rat(a, b, p):
    x, y, z = line(a, b)
    return x*p[0]+y*p[1]+z*p[2]


def key(p):
    return Fraction(p[0], p[2]), Fraction(p[1], p[2])


def separation(poly, other):
    a = poly[-1]
    for b in poly:
        x, y, z = line(a, b)
        if all(x*X+y*Y+z*D <= 0 for X, Y, D in other):
            return True
        a = b
    return False


def separated_intervals(intervals):
    intervals.sort()
    return all(a[1] <= b[0] for a, b in zip(intervals, intervals[1:]))


def vertices(r):
    x, y, c, s, w, h, n, dx, dy = r
    for j in ((0,) if n == 1 else (0, n-1)):
        u, v = x+j*dx, y+j*dy
        yield u, v
        yield u+w*c, v+w*s
        yield u-h*s, v+h*c
        yield u+w*c-h*s, v+w*s+h*c


def leaf(q, runs):
    need(type(q) is int and q > 0 and type(runs) is list and runs, 'leaf')
    count, points = 0, []
    axis, oblique = [], []
    normal = None
    for r in runs:
        integers(r, 9)
        x, y, c, s, w, h, n, dx, dy = r
        need(w > 0 and h > 0 and n > 0 and c*c+s*s == q*q, 'rectangle')
        if n > 1:
            need(abs(dx*c+dy*s) >= w*q*q or abs(dy*c-dx*s) >= h*q*q, 'step')
        corners = list(vertices(r))
        points.extend(corners)
        count += w*h*n
        if s == 0:
            axis.append(corners)
        else:
            if normal is None:
                normal = c, s
            need(normal == (c, s), 'different oblique bases in a leaf')
            oblique.append(corners)

    def interval(group, a, b):
        vals = [a*x+b*y for x, y in group]
        return (min(vals), max(vals))

    # Axis-parallel families are separable on y or (for a plain fill) on x.
    rows = sorted((interval(r, 0, 1), i) for i, r in enumerate(axis))
    y_ok = all(p[0][1] <= r[0][0] for p, r in zip(rows, rows[1:]))
    need(y_ok or (not oblique and separated_intervals([interval(r, 1, 0) for r in axis])),
         'axis families')
    if oblique:
        a, b = normal
        bounds = [interval(r, a, b) for r in oblique]
        need(separated_intervals(bounds.copy()), 'oblique families')
        # Rows ending at or below a family's lowest y are separated on y.
        # For all remaining rows a single suffix minimum tests the other axis.
        tops = [span[1] for span, i in rows]
        low = [interval(axis[i], a, b)[0] for span, i in rows]
        for j in range(len(low)-2, -1, -1):
            low[j] = min(low[j], low[j+1])
        for r, (left, right) in zip(oblique, bounds):
            j = bisect_right(tops, interval(r, 0, 1)[0])
            need(j == len(low) or right <= low[j], 'oblique and axis families')
    polygon = [(x, y, q) for x, y in hull(sorted(set(points)), turn_xy)]
    return count, len(runs), polygon


def transform(polygon, data):
    x, y, a, b, c, d, q = data
    need(q > 0 and a*a+b*b == c*c+d*d == q*q and a*c+b*d == 0, 'isometry')
    out = [(x*D+a*X+c*Y, y*D+b*X+d*Y, q*D) for X, Y, D in polygon]
    if a*d < b*c:
        out.reverse()
    return out


def join(nodes, children):
    need(type(children) is list and children, 'empty join')
    parts = []
    count, runs = 0, 0
    for h in children:
        integers(h, 8)
        need(0 <= h[0] < len(nodes), 'forward reference')
        n, r, shape = nodes[h[0]]
        count += n
        runs += r
        poly = transform(shape, h[1:])
        xs = [Fraction(x, d) for x, y, d in poly]
        parts.append((min(xs), max(xs), poly))
    parts.sort(key=lambda p: p[0])
    for i, (x, X, poly) in enumerate(parts):
        for j in range(i+1, len(parts)):
            y, Y, other = parts[j]
            if X <= y:
                break
            need(separation(poly, other) or separation(other, poly), 'hulls intersect')
    # Equal points can have distinct positive denominators.
    points = {key(p): p for _, _, poly in parts for p in poly}
    merged = hull([points[k] for k in sorted(points)], turn_rat)
    return count, runs, merged


def box(nodes, values):
    integers(values, 5)
    index, k, n, side, q = values
    need(0 <= index < len(nodes), 'box reference')
    count, runs, poly = nodes[index]
    need(k >= 2 and q > 0 and (k-1)*q < side < k*q and 0 < n == count < k*k, 'box')
    need(all(0 <= x*q <= side*d and 0 <= y*q <= side*d for x, y, d in poly), 'containment')
    return dict(K=k, N=n, C=k*k-n, side=f'{side}/{q}', runs=runs)


CASES = {
    'first': [(8589934593, 132606), (8623489024, 132606)],
    'tight': [(13354663937, 156694), (13388218368, 156694)],
    'point': [(10**11, 332224)],
}


def verify(stream, case='first'):
    nodes, boxes, stored, joins = [], [], 0, 0
    for i, raw in enumerate(stream, 1):
        try:
            data = json.loads(raw)
            need(type(data) is list and data, 'record')
            if data[0] == 'box':
                boxes.append(box(nodes, data[1:]))
            elif data[0] == 'runs':
                need(not boxes and len(data) == 3, 'leaf record')
                nodes.append(leaf(data[1], data[2]))
                stored += len(data[2])
            else:
                need(not boxes and data[0] == 'join' and len(data) == 2, 'join record')
                nodes.append(join(nodes, data[1]))
                joins += 1
        except ValueError as err:
            raise ValueError(f'line {i}: {err}') from err
    need([(b['K'], b['C']) for b in boxes] == CASES[case], 'wrong endpoints or deficit')
    return dict(boxes=boxes, stored_runs=stored, leaves=len(nodes)-joins, joins=joins)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', choices=CASES, default='first')
    parser.add_argument('file', nargs='?', type=Path)
    args = parser.parse_args()
    path = args.file or HERE/(args.case+'.jsonl.gz')
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rb') as source:
        print(json.dumps(verify(source, args.case), indent=2))
