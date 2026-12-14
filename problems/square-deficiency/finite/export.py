"""Write a coordinate certificate for one of three split examples, to standard output.

Boxes in one interval share the same end nodes. Coordinates inside a node use one
integer denominator. A join specifies rational isometries to the parent.
"""
import csv
import json
from fractions import Fraction as F
from math import ceil, floor, lcm, isqrt

from geometry import HERE, UNIT, need, trig, chain, box, start, columns, Angle, check_row
from check import floor_sum, row
from rules import recipe


def scaled(items):
    q = lcm(*(v.denominator for v in items))
    return [v.numerator*(q//v.denominator) for v in items] + [q]


def place(key, x=0, y=0, a=1, b=0, c=0, d=1):
    return [key] + scaled([x, y, a, b, c, d])


class Writer:
    def __init__(self, write):
        self.write = write
        self.size = 0

    def emit(self, item):
        self.write(json.dumps(item, separators=(',', ':')) + '\n')
        self.size += 1
        return self.size-1

    def leaf(self, rectangles):
        rectangles = list(rectangles)
        if not rectangles:
            return None
        q = lcm(*(v.denominator for item in rectangles for v in item))
        runs = [[v if 4 <= i <= 6 else v.numerator*(q//v.denominator)
                 for i, v in enumerate(item)] for item in rectangles]
        return self.emit(['runs', q, runs])

    def join(self, *parts):
        return self.emit(['join', [p for p in parts if p[0] is not None]])


def group(chi, z, s, M, a, P, L=None):
    """A family of neighboring columns has constant starting height."""
    i = 0
    limit = min(P, ceil(M*a.Z))
    while i < limit:
        j = floor(i/a.Z)
        after = min(limit, ceil((j+1)*a.Z))
        need(after > i, 'column group')
        yield box(s+i*a.lam-j*a.T, j, 1, M-j, a.a, a.u, after-i, a.lam, 0)
        i = after
    v = s+a.lam*P
    H = M if L is None else floor((chi+z*v)/a.d)
    for j in range(H):
        p = min(P, ceil((j+1)*a.Z))
        extent = P if L is None else floor(L-s+j*a.T-(a.lam-1)*min(P, (j+1)*a.Z+1))
        need(extent >= p, 'horizontal extent')
        if extent > p:
            yield box(s+p*a.lam-j*a.T, j, extent-p, 1)
    if L is not None:
        j = H
        while True:
            x = a.T+(j+1-chi)/z
            if L-x < 1:
                return
            yield box(x, j, floor(L-x), 1)
            j += 1


def wall(out, chi, z, L, h, alpha, optional=False):
    if optional:
        plain = floor_sum(floor(L), z, chi)
        try:
            count = chain(chi, z, L, h, alpha, True)[0]
        except ValueError:
            count = 0
        if count <= plain:
            return out.leaf(columns(chi, z, L))
    Q = h**10
    bias = F(4*isqrt(floor(z*Q*Q)), Q)
    a = Angle(alpha/h, z)
    M = ceil((chi-a.w)/a.g)
    s = F(ceil(Q*(a.rho(M)-chi)/z), Q)
    parts = [place(out.leaf(start(chi, s, a.T)))]
    while True:
        u = a.next_angle(Q, z)
        height = floor((M*u.d-u.w)/(u.a*u.d)+F(1, 2)+bias)
        c = F(ceil(Q*a.c), Q)
        P = ceil((u.rho(height)-chi)/z-s-c)
        if s+P+c > L:
            break
        need(P > 0, 'short step')
        parts.append(place(out.leaf(group(chi, z, s, M, a, P))))
        s, M, a = s+P+c, height, u
    P = min(floor((L-s)*a.a), floor(M*a.Z))
    parts.append(place(out.leaf(group(chi, z, s, M, a, P, L))))
    return out.join(*parts)


def end(out, spec, vertical):
    k, h, b = spec[1], spec[4], spec[5]
    need(0 <= spec[3] < 14, 'biased split profile')
    v, _, alpha, _, beta, _, phi, cap, omega = (F(i, UNIT) for i in spec[6:15])
    gamma, sigma = trig(F(b*b+1, b**3))
    z, W = sigma/gamma, b*gamma+sigma
    S, L = (k, k-b+W) if vertical else (k-b, F(k-b))
    idx = 15 if vertical else 24
    m, I, J = spec[idx:idx+3]
    chi = (L-(S-2*m-1)/gamma-b*sigma-gamma)/2-sigma*z
    a = Angle(1/v, z)
    s = (a.rho(m)-chi)/z
    s2 = s+a.a*a.d/z
    e, e2 = s+I+a.c, s2+J+a.c
    first = out.leaf(group(chi, z, s, m, a, I))
    second = out.leaf(group(chi, z, s2, m+1, a, J))
    left = wall(out, s-a.T*chi, a.T, chi, h, alpha)
    right = wall(out, W-e2, a.tau, (chi+z*e2)/(1+z*a.tau), h, beta)

    den = a.a+a.u*a.tau
    width = (s2-e)/den
    slope = (a.u-a.a*a.tau)/den
    H, S = (chi+z*s2)/(a.a+a.u*z), a.w/(a.a+a.u*z)
    G = cap*h*h
    U, X, Y = H-G, width-slope*G, width-slope*(H+S*width)
    low = wall(out, G-X*a.T, a.T, X, h, omega, True)
    high = wall(out, G, S, Y, h, omega, True)
    mid = wall(out, width-slope*U, slope, U-G, h, phi, True)
    fill = out.join(place(low, X, G, -1, 0, 0, -1), place(high, 0, U),
                    place(mid, 0, U, 0, -1, 1, 0))
    return out.join(place(first), place(second), place(left, 0, chi, 0, -1, 1, 0),
                    place(right, W, 0, 0, 1, -1, 0), place(fill, s2, 0, -a.a, -a.u, -a.u, a.a))


def export(write, case):
    if case == 'point':
        k = 10**11
        spec = row(k, k, 12, recipe(k, 12))
    else:
        lo = {'first': 2**33+1, 'tight': 13354663937}[case]
        with (HERE/'intervals.csv').open(encoding='ascii') as f:
            stream = csv.reader(f)
            next(stream)
            spec = next(tuple(map(int, r)) for r in stream if int(r[0]) == lo)
    check_row(spec)
    lo, hi, C, _, _, b = spec[:6]
    gamma, sigma = trig(F(b*b+1, b**3))
    W = b*gamma+sigma
    out = Writer(write)
    ends = (end(out, spec, True), end(out, spec, False))
    boxes = []
    for k in sorted({lo, hi}):
        side = k-b+W
        core = out.leaf([box(0, 0, k-b, k-b)])
        bands = []
        for i, key in enumerate(ends):
            m = spec[15+9*i]
            S, L = (k, side) if i == 0 else (k-b, F(k-b))
            R = S-2*m
            y0 = (L-(R-1)/gamma-b*sigma-gamma)/2
            center = out.leaf([box(sigma, y0, b, 1, gamma, sigma, R, 0, 1/gamma)])
            bands.append(out.join(place(key), place(center), place(key, W, L, -1, 0, 0, -1)))
        root = out.join(place(core), place(bands[0], k-b), place(bands[1], 0, side, 0, -1, 1, 0))
        boxes.append(['box', root, k, k*k-C, side.numerator, side.denominator])
    for entry in boxes:
        out.emit(entry)


if __name__ == '__main__':
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', choices=('first', 'tight', 'point'), default='first')
    args = parser.parse_args()
    export(sys.stdout.write, args.case)
