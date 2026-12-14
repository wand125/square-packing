#!/usr/bin/env python3
"""Independent integer geometry checker. No solver or geometry package needed.

A run [x,y,c,s,w,h,n,dx,dy] describes n copies of a w-by-h tiled
rectangle with origin (x,y), basis (c,s),(-s,c), and step (dx,dy).
Divide all coordinates and basis components by Q. The box is [0,S/Q]^2.
"""
import argparse
import csv
import gzip
import json
from itertools import combinations
from pathlib import Path
from fractions import Fraction
from collections import Counter

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def projection(r, a, b):
    """Closed interval occupied by the convex hull of the entire run."""
    x, y, c, s, w, h, n, dx, dy = r
    p = a*x + b*y
    u = w*(a*c + b*s)
    v = h*(b*c - a*s)
    d = (n-1)*(a*dx + b*dy)
    return p + min(0, u) + min(0, v) + min(0, d), p + max(0, u) + max(0, v) + max(0, d)


def axes(r):
    _, _, c, s, _, _, n, dx, dy = r
    yield c, s
    yield -s, c
    if n > 1:
        yield -dy, dx


def disjoint(a, b):
    """Exhibit a separating line, subdividing a run if its hull is too coarse."""
    for item in (a, b):
        for u, v in axes(item):
            x0, x1 = projection(a, u, v)
            y0, y1 = projection(b, u, v)
            if x1 <= y0 or y1 <= x0:
                return True
    if a[6] < b[6]:
        a, b = b, a
    if a[6] == 1:
        return False
    x, y, c, s, w, h, n, dx, dy = a
    k = n // 2
    left = (x, y, c, s, w, h, k, dx, dy)
    right = (x+k*dx, y+k*dy, c, s, w, h, n-k, dx, dy)
    return disjoint(left, b) and disjoint(right, b)


def verify(obj, k):
    require(set(obj) == {'K', 'N', 'Q', 'S', 'runs'}, 'fields')
    K, N, Q, S = [obj[i] for i in ('K', 'N', 'Q', 'S')]
    require(all(type(t) is int for t in (K, N, Q, S)), 'integer dimensions')
    require(K == k and Q > 0 and (K-1)*Q < S < K*Q and 0 < N < K*K, 'box')
    runs = obj['runs']
    count = 0
    require(type(runs) is list, 'runs')
    for r in runs:
        require(type(r) is list and len(r) == 9 and all(type(t) is int for t in r), 'run')
        x, y, c, s, w, h, n, dx, dy = r
        require(c*c+s*s == Q*Q and min(w, h, n) > 0, 'unit vectors and counts')
        # One separating projection for consecutive members works for all pairs.
        if n > 1:
            require(abs(dx*c + dy*s) >= w*Q*Q or
                    abs(dy*c - dx*s) >= h*Q*Q, 'step too small')
        for a, b in ((1, 0), (0, 1)):
            lo, hi = projection(r, a, b)
            require(0 <= lo <= hi <= S, 'outside box')
        count += n*w*h
    require(count == N, 'wrong capacity')
    boxes = [(*projection(r, 1, 0), *projection(r, 0, 1)) for r in runs]
    for i, j in combinations(range(len(runs)), 2):
        x, X, y, Y = boxes[i]
        u, U, v, V = boxes[j]
        if x < U and u < X and y < V and v < Y:
            require(disjoint(runs[i], runs[j]), f'overlap in runs {i} and {j}')
    return count


def baseline(k, b):
    """Daniel's junction.py count for one width, in integer coordinates.

    The reference formula is independent of the certificate geometry.
    Source, exact revision and MIT notice are listed in the README.
    """
    t = 10**12
    p, q = t+b, t*b
    x, y, u = q*q-p*p, 2*p*q, q*q+p*p
    w, m = b*x+y, k-b
    side = m*u+w
    height = b*y+x
    vrows = 1 + (side-height)*x//(u*u)
    hrows = 1 + (m*u-height)*x//(u*u)
    require(0 < w < b*u and min(vrows, hrows) > 0, 'default size')
    ends = max(0, (w*y-x*u-y*y)//(y*u))
    a, h = vrows*u*u-y*y, hrows*u*u-y*y
    cols = []
    for j in range(1, m+1):
        m_j = min(b-1, ((m-j)*x*u-h)//(y*u))
        if m_j <= 0:
            break
        cols.append(m_j)
    best, used = sum(cols), 0
    for i in range(1, min(b, 6)):
        right = min(side*y, m*y*u+(side-i*u)*x-a)
        left = max(0, min(m*x*u, h+i*y*u))
        used += max(0, (right*x-left*y)//(x*u*y))
        best = max(best, used+sum(max(0, d-i) for d in cols))
    return m*m+b*(vrows+hrows)+2*ends+best


def reference(k):
    count, b = max((baseline(k, b), -b) for b in range(2, k-3))
    return count, -b


def read_records(path):
    if path.suffix == '.gz':
        with gzip.open(path, 'rt', encoding='utf-8') as f:
            return f.read().splitlines()
    return path.read_text(encoding='utf-8').splitlines()


def check(path=HERE/'packings.jsonl.gz', first=15, last=1000, writer=None):
    require(15 <= first <= last <= 1000, 'range')
    tab = [tuple(map(int, l.split())) for l in (HERE/'junction-table-15-400.txt').read_text().splitlines()
           if l.strip() and not l.startswith('#')]
    require([t[0] for t in tab] == list(range(15, 401)), 'published table coverage')
    records = read_records(path)
    require(len(records) == 986, 'certificate coverage')
    stats = Counter()
    hist = Counter()
    for k in range(first, last+1):
        obj = json.loads(records[k-15])
        try:
            n = verify(obj, k)
            e, b = reference(k)
            if k <= 400:
                require((b, k*k-e) == tab[k-15][3:5], 'published count or winning width')
            require(n > e, 'no gain')
        except ValueError as err:
            raise ValueError(f'K={k}: {err}') from err
        d = n-e
        hist[d] += 1
        stats.update(cases=1, squares=n, gain=d, runs=len(obj['runs']),
                     published_gain=d if k <= 400 else 0)
        if writer:
            writer.writerow([k, b, e, n, d, str(Fraction(obj['S'], obj['Q']))])
    if (first, last) == (15, 1000):
        require(hist == {2:4, 3:114, 4:456, 5:412} and stats['published_gain'] == 1576,
                'summary mismatch')
    return dict(first=first, last=last, **stats, histogram=dict(sorted(hist.items())))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--first', type=int, default=15)
    ap.add_argument('--last', type=int, default=1000)
    ap.add_argument('--file', type=Path, default=HERE/'packings.jsonl.gz')
    ap.add_argument('--csv', action='store_true')
    args = ap.parse_args()
    writer = None
    if args.csv:
        import sys
        writer = csv.writer(sys.stdout, lineterminator='\n')
        writer.writerow(('K', 'b_evand', 'N_evand', 'N', 'gain', 'side'))
    result = check(args.file, args.first, args.last, writer)
    if not args.csv:
        print(json.dumps(result, sort_keys=True))
