"""Expand the selected parameters into rational coordinates without a search."""
import argparse
import csv
import gzip
import json
import sys
from fractions import Fraction as F
from math import ceil, floor, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def axes(t):
    return (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)


def encode(k, side, runs):
    # Entries 4..6 are discrete multiplicities. All other entries are lengths.
    d = lcm(side.denominator, *(x.denominator for row in runs for x in row))
    scaled = [[x if 4 <= j <= 6 else int(x*d) for j, x in enumerate(row)] for row in runs]
    n = sum(row[4]*row[5]*row[6] for row in runs)
    return dict(K=k, N=n, Q=d, S=int(side*d), runs=scaled)


def levels(value):
    return [] if value == '-' else list(map(int, value.split(':')))


class Strip:
    def __init__(self, values):
        b, p, r, a, i, j = values
        self.b = b = int(b)
        self.r = r = int(r)
        self.A, self.I, self.J = map(levels, (a, i, j))
        self.c, self.s = c, s = axes(F(int(p), 10**9))
        self.w = b*c+s
        # Smallest offset compatible with the bottom wall and the starting steps.
        self.y = max([-len(self.I)/c] +
                     [-m*s-i/c for i, m in enumerate(self.I)] +
                     [i+(m-b*c)*s/c for i, m in enumerate(self.A, 1)])
        self.height = self.y + (r-1)/c + b*s + c

    def rows(self):
        b, r, c, s = self.b, self.r, self.c, self.s
        cuts = sorted({*range(len(self.I)+1), *(r-i for i in range(len(self.J)+1))})
        for i, stop in zip(cuts, cuts[1:]):
            left = self.I[i] if i < len(self.I) else 0
            right = self.J[r-1-i] if r-1-i < len(self.J) else 0
            yield s+left*c, self.y+i/c+left*s, c, s, b-left-right, 1, stop-i, 0, 1/c
        for j, width in enumerate(self.A):
            yield self.w-width, j, 1, 0, width, 1, 1, 0, 0


def corner(side, v, h):
    # Fill a horizontal interval at depth i. Candidate left limits come
    # from the exposed tips of the clockwise-rotated strip.
    center = side-v.w
    free = side-v.height
    roof = free + v.b*v.s
    for i in range(1, max(h.b, floor(roof))+1):
        x = 0 if i < h.b else center
        if i <= h.b:
            for j, cut in enumerate(h.J + [0]):
                delta = (h.b-cut)*h.c - (i-1)
                if delta <= -h.s:
                    continue
                tip = h.height - j/h.c - cut*h.s
                if delta < 0:
                    x = max(x, tip + delta*h.c/h.s)
                else:
                    x = max(x, tip - max(0, delta-1)*h.s/h.c)
        reach = v.w if free >= i else min(v.w, max(0, (roof-i)/v.s))
        width = floor(center+reach-x)
        if width > 0:
            yield x, side-i, 1, 0, width, 1, 1, 0, 0


def packing(row):
    k, n, ticks = map(int, row[:3])
    side = F(ticks, 10**15)
    v, h = Strip(row[3:9]), Strip(row[9:])
    runs = [[0, 0, 1, 0, k-v.b, k-h.b, 1, 0, 0]]
    for strip in (v, h):
        for x, y, c, s, w, a, count, dx, dy in strip.rows():
            if strip is v:
                x += side-v.w
            elif s:
                x, y, c, s, dx, dy = y, side-x, s, -c, dy, -dx
            else:
                x, y, w, a = y, side-x-w, a, w
            last = runs[-1]
            if (last[2:6] == [c, s, w, a] and last[7:] == [dx, dy]
                    and last[0]+last[6]*dx == x and last[1]+last[6]*dy == y):
                last[6] += count
            else:
                runs.append([x, y, c, s, w, a, count, dx, dy])
    runs.extend(corner(side, v, h))
    doc = encode(k, side, runs)
    if doc['N'] != n:
        raise ValueError(f'unexpected number of squares at K={k}')
    return doc


# Each end is specified by (height, width allocation, missing rows, extra columns).
# The two pairs of ends belong to the vertical and horizontal strips.
POWERS = {
    10**5: (9, ((82, 119, 2, 0), (107, 24, 3, 5)), ((82, 118, 2, 0), (107, 24, 3, 5))),
    10**6: (14, ((197, 256, 2, 2), (238, 34, 3, 4)), ((197, 255, 2, 1), (238, 34, 3, 4))),
}


def end(r, b, width, mu, spec):
    m, A, trim, extra = spec
    I, J = b-A, m-1
    v = r + F(1, r) - F(1, r**3) + F(3, r**5)
    a, u = axes(1/v)
    step, slope = 1/a, u/a
    alpha = r*((1-a)*(a+mu*u)/mu-r)
    X = A-slope-(b-width)
    g = m*(a+mu*u)+u-mu*(a+X-step*alpha)
    q = width-X-I*step
    last = min(J, floor(I/v))
    spans = []

    def row(x, y, c, s, w, h, count=1, dx=0, dy=0):
        if w > 0 and h > 0:
            spans.append((x, y, c, s, w, h, count, dx, dy))

    def prefix(j):
        return min(I, ceil((j+1)*v)-1)

    i = 0
    while i < I:
        j = min(J, floor((i+1)/v))
        stop = prefix(j)
        if stop <= i:
            raise ValueError('empty column range')
        row(X+i*step-j*slope, j, a, u, 1, m-j, stop-i, step)
        i = stop

    for i in range(extra):
        y = max(last, (a-q+i*step)/slope)
        x = X+(I+i)*step-y*slope
        height = floor((g+mu*(x+a)-y-u)/(a+mu*u))
        row(x, y, a, u, 1, height)

    def left(j):
        return A-ceil(F(2*(j+2), r)) if j < m-trim else 0

    def right(j):
        if j < last:
            return I-prefix(j)+max(0, floor((j+1)*slope-I*(step-1)))
        return max(0, floor(q+j*slope-extra*step))

    for size in (left, right):
        j = 0
        while j < J:
            w = size(j)
            stop = j+1
            while stop < J and size(stop) == w:
                stop += 1
            row(0 if size is left else width-w, j, 1, 0, w, 1, stop-j, 0, 1)
            j = stop
    top = max(0, min(floor(width+(g-m)/mu), floor(q+J*slope-extra*step)))
    row(width-top, J, 1, 0, top, 1)
    return g, spans


def power(k):
    r, vertical, horizontal = POWERS[k]
    b = r**3+6*r
    c, s = axes(F(b*b+1, b**3))
    width, mu = b*c+s, s/c
    side = k-b+width
    runs = [[0, 0, 1, 0, k-b, k-b, 1, 0, 0]]
    for band in (vertical, horizontal):
        first, second = band
        length = side if band is vertical else k-b
        count = (k if band is vertical else k-b) + 2 - first[0] - second[0]
        g0, low = end(r, b, width, mu, first)
        g1, high = end(r, b, width, mu, second)
        clear = length-(count-1)/c-b*s-c-g0-g1-2*mu*s
        spans = [(s, g0+mu*s+clear/2, c, s, b, 1, count, 0, 1/c)]
        spans.extend(low)
        for x, y, a, u, w, h, n, dx, dy in high:
            spans.append((width-x, length-y, -a, -u, w, h, n, -dx, -dy))
        for x, y, a, u, w, h, n, dx, dy in spans:
            if band is vertical:
                runs.append((k-b+x, y, a, u, w, h, n, dx, dy))
            else:
                runs.append((y, side-x, u, -a, w, h, n, dy, -dx))
    return encode(k, side, runs)


def records(name, only=None):
    if name == 'powers':
        for k in POWERS:
            if only in (None, k):
                yield power(k)
    else:
        with (HERE/'parameters.csv').open(encoding='ascii', newline='') as source:
            reader = csv.reader(source)
            next(reader)
            for row in reader:
                if only in (None, int(row[0])):
                    yield packing(row)


def generate(name, only=None):
    for doc in records(name, only):
        yield (json.dumps(doc, separators=(',', ':')) + '\n').encode('ascii')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true', help='compare both uncompressed streams')
    mode.add_argument('--powers', action='store_true', help='emit the two larger cases')
    mode.add_argument('--k', type=int, help='emit one example')
    args = ap.parse_args()
    if args.check:
        for name in ('packings', 'powers'):
            count = 0
            with gzip.open(HERE/(name+'.jsonl.gz'), 'rb') as stored:
                for line in generate(name):
                    if stored.readline() != line:
                        raise ValueError(f'{name} differs on line {count+1}')
                    count += 1
                if stored.readline():
                    raise ValueError('trailing data')
            print(name, count)
        return
    name = 'powers' if args.powers or args.k in POWERS else 'packings'
    if args.k is not None and not (15 <= args.k <= 1000 or args.k in POWERS):
        ap.error('choose K in [15,1000] or 100000 or 1000000')
    for line in generate(name, args.k):
        sys.stdout.buffer.write(line)


if __name__ == '__main__':
    main()
