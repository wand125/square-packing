"""Verify explicit finite certificates in exact arithmetic, without expanding cells.

Every record covers a closed integer interval. The cuts are computed at its
right endpoint; the regular bands can be shortened to its left endpoint.
The optional C++ program recomputes the geometry without the search rules.
"""
from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path
import argparse
import csv
import json

HERE = Path(__file__).resolve().parent
END = 2**92
UNIT = 10_000
KEYS = 'lo hi C profile h b v A alpha B beta gap phi cap omega'.split()
PIECES = 'm I J left right bottom top bridge steps'.split()
HEADER = KEYS + [p+'_'+k for k in ('V', 'H') for p in PIECES]


def need(ok, name):
    if not ok:
        raise ValueError(name)


def trig(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def floor_sum(n, step, base):
    """Sum floor(base + i*step) for 0 <= i < n, including negative steps."""
    need(n >= 0, 'floor sum length')
    d = step.denominator * base.denominator
    a = step.numerator * base.denominator
    b = base.numerator * step.denominator
    s = 0
    while n:
        u, a = divmod(a, d)
        v, b = divmod(b, d)
        s += u*n*(n-1)//2 + v*n
        n, b = divmod(a*n+b, d)
        a, d = d, a
    return s


def close(chi, z, L, s, m, a, u):
    """Close with tilted columns, horizontal rows and a final top triangle."""
    T, lam = u/a, 1/a
    Z = (1-a)*(a+z*u)/z
    need(0 < a and z <= T < 1 and T > Z*(lam-1), 'closing angle')
    need(m > 0 and L >= s >= m*T and chi+z*s >= m*(a+z*u)+u-z*a, 'closing block')
    p = min(floor((L-s)*a), floor(m*Z))
    v = s+p*lam
    H = floor((chi+z*v)/(1+z*T))
    need(0 <= H <= m and H*T <= v <= L and p >= 0 and p-1 < (H+1)*Z, 'exit')
    # Use W_j = min(p, (j+1)Z+1). Its two affine pieces meet at (p-1)/Z.
    l = min(H, max(0, floor((p-1)/Z)))
    n = (m-H)*p
    n += floor_sum(l, T-(lam-1)*Z, L-s-(lam-1)*(Z+1))
    n += floor_sum(H-l, T, L-s-(lam-1)*p+T*l)
    j = max(0, floor(chi+z*(L-T))-H)
    n += floor_sum(j, -1/z, L-T-(H+1-chi)/z)
    return n, p


def up(x, y):
    return -(-x//y)


def chain(chi, z, L, h, alpha, biased):
    """Use a common grid Q for intercepts and for all but the first half-angle.

    The integer loop avoids reducing a fraction for every coordinate. Write
    (cos,sin,1-cos)=(A,C,D)/B, z=u/v, chi=x/y, s=U/Q.
    """
    Q = h**10
    x, y = chi.numerator, chi.denominator
    u, v = z.numerator, z.denominator
    need(chi >= 1 and L > 0 and z > 0 and 0 < alpha < h and h >= 2, 'wall')
    shift = 4*isqrt(u*Q*Q//v) if biased else 0

    def angle(p, q):
        return q*q-p*p, q*q+p*p, 2*p*q, 2*p*p

    def cut(m, A, B, C):
        return up(Q*(y*(m*(A*v+C*u)+C*v-A*u)-x*B*v), B*y*u)

    A, B, C, D = angle(alpha.numerator, alpha.denominator*h)
    d = A*A*v-D*C*u
    need(d > 0 and C*v >= A*u and 0 < C < A, 'first angle')
    m = up(A*(x*B*v-y*(C*v-A*u)), y*d)
    U = cut(m, A, B, C)
    l = floor(chi)
    need(m >= l and F(U, Q) < L, 'left height')
    count = floor_sum(l, -F(C, A), F(U, Q)-F(C, A))
    stop = floor(Q*L)
    steps = 0
    while True:
        # The free outgoing slope T-kappa is X/Y.
        X = C*B*B*u-D*D*(A*v+C*u)
        Y = A*B*B*u
        need(0 < X < Y and C*v >= A*u and C < A and
             m >= 1 and U*A >= m*Q*C and U >= cut(m, A, B, C), 'input block')
        p = (isqrt((X*X+Y*Y)*Q*Q)-Y*Q)//X
        a, b, c, d = angle(p, Q)
        need(0 < p < Q and c*Y <= a*X and c*v >= a*u and
             d*d*(a*v+c*u) < c*b*b*u, 'next angle')
        # Round (m d' - w')/(a' d') with optional shift/Q.
        den = a*(a*v+c*u)
        num = m*b*(a*v+c*u)-a*(c*v-a*u)
        m2 = (2*Q*num+(Q+2*shift)*den)//(2*Q*den)
        gap = up(Q*(C+D), A)
        P = up(cut(m2, a, b, c)-U-gap, Q)
        need(P >= 1 and m2 >= 1, 'positive length')
        next_u = U+P*Q+gap
        if next_u > stop:
            break
        count += m*P
        steps += 1
        A, B, C, D = a, b, c, d
        m, U = m2, next_u
    last, _ = close(chi, z, L, F(U, Q), m, F(A, B), F(C, B))
    return count+last, steps


def wedge(chi, z, L, h, t, biased):
    need(chi >= 0 and z > 0 and L >= 0, 'wedge')
    plain = floor_sum(floor(L), z, chi)
    try:
        q, steps = chain(chi, z, L, h, t, biased)
    except ValueError:
        return plain, 0
    return (q, steps) if q > plain else (plain, 0)


def channel(chi, z, a, u, tau, s2, e, h, angle, cap, omega, biased):
    den = a+u*tau
    T = u/a
    r = (u-a*tau)/den
    W = (s2-e)/den
    H = (chi+z*s2)/(a+z*u)
    S = (u-z*a)/(a+z*u)
    G = cap*h*h
    U = H-G
    X = W-r*G
    Y = W-r*(H+S*W)
    need(0 < X <= W and 0 < Y <= W and 0 < r < 1 and 0 < S < T < 1
         and 0 < G < U and G >= T*X, 'rotated channel')
    bottom, c1 = wedge(G-T*X, T, X, h, omega, biased)
    top, c2 = wedge(G, S, Y, h, omega, biased)
    middle, c3 = wedge(W-r*U, r, U-G, h, angle, biased)
    return bottom, top, middle, c1+c2+c3


def packing(lo, hi, i, args):
    need(1 < lo <= hi and len(args) == 11 and -2 <= i <= 14, 'input')
    h, b = args[:2]
    v, A, alpha, B, beta, gap, phi, cap, omega = (F(t, UNIT) for t in args[2:])
    gamma, sigma = trig(F(b*b+1, b**3))
    z = sigma/gamma
    w = gamma*b+sigma
    need(2 < b < lo and b-1 < w < b, 'strip width')
    biased = 0 <= i < 14

    def band(S, L):
        def height(m):
            R = S-2*m
            c = (L-(R-1)/gamma-b*sigma-gamma)/2-z*sigma
            need(R > hi-lo and 0 < c and c+z*w < L-(hi-lo), 'strip transfer')
            return c

        if i == -2:
            need(h == 0 and not any(args[2:]), 'grid parameters')
            c = height(2)
            return (2, 0, 0, floor_sum(floor(w), z, c), 0, 0, 0, 0, 0)

        need(v > 1, 'angle')
        a, u = trig(1/v)
        T = u/a
        tau = T-(1-a)**2*(1+z*T)/z
        need(z < T < 1 and 0 < tau < T, 'main slope')
        base = ((S-1)/gamma+b*sigma+gamma-L)/2+z*sigma
        den = 1/gamma-a+z*(T-u)
        step = T+1/a-1

        if i == -1:
            need(h == 0 and not any(args[3:]), 'single block parameters')
            M = floor((base+1/gamma+u-a*z)/den)
            c = height(M-1)
            s0 = (M*(a+z*u)+u-z*a-c)/z
            extra = step+b-w
            s = ceil(s0+extra)-extra
            need(M >= floor(c) and M*T <= s, 'single start')
            left = floor_sum(floor(c), -T, s-T)
            right, P = close(c, z, w, s, M, a, u)
            return (M-1, P, 0, left, right, 0, 0, 0, 0)

        need(h >= 3 and min(args[2:]) > 0, 'split parameters')
        m = ceil((base+u-a*z-z*A*h**3)/den)
        c = height(m)
        s = (m*(a+z*u)+u-z*a-c)/z if biased else A*h**3+m*T
        s2 = s+a/z+u
        I = floor(s2-s-step-gap*h**3)
        J = floor(w-s2-step-B*h**3)
        e, e2 = s+I+step, s2+J+step
        need(m > 0 and I > 0 and J > 0 and e < s2 and e2 <= w, 'two groups')
        for x, n in [(s, m), (s2, m+1)]:
            need(x >= n*T and c+z*x >= n*(a+z*u)+u-z*a, 'main contact')
        Lr = (c+z*e2)/(1+z*tau)
        need(e2 >= tau*Lr, 'right cut')
        left, sl = chain(s-c*T, T, c, h, alpha, biased)
        right, sr = chain(w-e2, tau, Lr, h, beta, biased)
        g, t, j, sn = channel(c, z, a, u, tau, s2, e, h, phi, cap, omega, biased)
        return (m, I, J, left, right, g, t, j, sl+sr+sn)

    bands = [band(hi, hi-b+w), band(hi-b, F(hi-b))]
    C = 0
    for m, I, J, l, r, g, t, j, _ in bands:
        blocks = (m*I+(m+1)*J) if i >= 0 else 0
        C += 2*(m*b-blocks-l-r-g-t-j)
    need(0 < C < 2*lo-1, 'deficit')
    return (C, *bands[0], *bands[1])


def row(lo, hi, i, args):
    c, *parts = packing(lo, hi, i, args)
    return (lo, hi, c, i, *args, *parts)


def check_row(r):
    need(len(r) == len(HEADER) and all(type(x) is int for x in r), 'columns')
    l, k, c, i = r[:4]
    need(c > 0 and c**8 < 25**8*l**3, 'coefficient')
    need(r == row(l, k, i, r[4:15]), f'counts at {k}')


def verify(path, a=6, b=92):
    need(6 <= a <= b <= 92, 'bit range')
    # Below 33 the (K-1)-by-(K-1) grid is sufficient.
    need(all((2*k-1)**8 < 25**8*k**3 for k in range(2, 33)), 'grid')
    first = 2**(a-1)+1
    prev = 32
    count = steps = total = 0
    worst = (1, 0, 0)
    with path.open(encoding='ascii') as stream:
        src = csv.reader(stream)
        need(next(src) == HEADER, 'column names')
        for line, fields in enumerate(src, 2):
            r = tuple(map(int, fields))
            l, k, c = r[:3]
            need(len(r) == len(HEADER) and prev+1 == l <= k <= END, f'coverage on line {line}')
            prev = k
            if k < first or l > 2**b:
                continue
            need(first <= l <= k <= 2**b, 'chunk boundary')
            try:
                check_row(r)
            except ValueError as exc:
                raise ValueError(f'line {line}, {l} to {k}: {exc}') from exc
            count += 1
            steps += r[23]+r[32]
            total += c
            if c**8*worst[0]**3 > worst[2]**8*l**3:
                worst = (l, k, c)
    need(prev == END and count > 0, 'full range')
    return dict(first=first, last=2**b, intervals=count, blocks=steps,
                sum_C=total, worst=list(worst))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--from-bit', type=int, default=6)
    parser.add_argument('--to-bit', type=int, default=92)
    parser.add_argument('--file', type=Path, default=HERE/'intervals.csv')
    arg = parser.parse_args()
    print(json.dumps(verify(arg.file, arg.from_bit, arg.to_bit), sort_keys=True))
