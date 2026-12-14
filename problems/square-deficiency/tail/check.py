#!/usr/bin/env python3
"""Rational arithmetic for the large-K part of the split-band proof.

Checks the hypotheses of the five wall estimates and the dimension and
loss bounds that combine them. Decimal strings denote exact rationals.
No numerical estimate of an individual large packing is used.
"""
import json
from fractions import Fraction as F
from math import ceil

one = F(1)
half = F(1, 2)


def need(condition, name):
    if not condition:
        raise ValueError(name)


def display(x):
    """Upper bound for the report only, in units of 10^-8."""
    t = ceil(x*10**8)
    return f'{t//10**8}.{t%10**8:08d}'


# n0, p, X-, X+, A, B, E, alpha, W, upper bound on D/n^p.
ROWS = {
    'outside': (1764, 3, '1.99', '2.001', '.625', '.626', '.501', '1.5', '.76', F(1,84)),
    'cap': (1764, 3, '1.99', '2.001', '.00999', '.01', '.00115', '2.5', '.28', 0),
    'left': (42, 5, 3, '3.001', '.5', '.514', '.626', '1.3', '1.25', 0),
    'right': (42, 5, '1.34', '1.39', '.5', '.555', '.63', '1.3', '1.27', 0),
    'channel': (42, 5, '1.45', '2.31', '1.5', '1.62', '2.01', '1.3', '1.35', 0)
}


class Wall:
    def __init__(self, row):
        n, p, *args = ROWS[row]
        x, X, A, B, E, t, W, D = map(F, args)
        e = F(1, n)
        need(p in (3, 5) and 0 < x <= X and 0 < A <= B and E > 0, 'domain')
        need(0 < t*e < F(1, 4) and D >= 0, 'first angle')
        w0 = (1-t*t*e*e)/(2*t)
        w1 = 1/(2*t)
        T, L = 1/w0, 1/W
        lam = 1+T*T*e*e/2
        g = lam*(lam+1)
        low, f = L*L/g, T*T/2
        d = 1+X*T*e**3
        need(f*d*e*e < 1 and T*e+X*e**2 < 1, 'height denominator')
        M = (B+X*E*e)/(1-f*e*e)
        # For s_0 < L, M bounds all accepted heights. The following bound
        # for s_0-T chi also works if s_0 >= L and the wall is filled by columns.
        gap = 1/x+e**12+T*((B*f*d+X*D)/(1-f*d*e*e)*e**(5-p)+e**3)
        delta = half+X*e*e
        R = e*(T**3*d/(4*x)+3*e**8/L)
        need(R < 1 and (1-R)*L > g*X*e, 'slope')
        need(A*((1-R)*L)**2/g > T*e**(p-1), 'height increase')
        lo = 1-f*e*e-(delta+T*e+X*e*e)*e**(p-2)/(A*low)-3*X*e**10/low
        hi = 1+delta*e**(p-2)/(A*low)
        need(lo > 0 and A*low*lo/X > e**p and A*L*lo > M*g*X*e, 'step')
        need(T*e+(lam-1)+e**10 < 1, 'cut gap')
        slow = 1/(M*g*hi)
        fast = (1+3*X*e**8/low**2)/(2*A*lo*(1-R))
        S = M*f*d*hi*e/x
        initial = (D+T*B*e+gap*e**(p-2))*e
        Y = M+(T*e+X*e*e)*e**p
        V = w1+fast*E
        need(w0 > 0 and V < W, 'reciprocal angle invariant')

        def loss(w):
            return (X*g*w+1/w+delta**2*g*w*w*e**(p-3)/(2*A)
                    + X*g*e/2+X*e**9/low+X*f*e**3+3*M*X*e**(9-p)/(2*low))/lo

        peak = max(loss(w0), loss(V))
        # Normalized bound on the two ends of a wall closed by horizontal rows.
        rem = (lam*e**2+delta/x)*e**(p-2)
        left = B+gap*e**(p-2)+T*e*(B+e**p)+X*gap*gap*e**(p-2)/2
        right = M*f/x*(T*e+X*e**2)+T*T*e*e/2*(M*f*d/x+Y)
        right += (1+2*T*e)*Y+rem+(rem+T*e*Y)*(half+X*e**2*(1+T*e))
        short = B+(B*T*e+gap*e**(p-2))*(1+2*X*e**2)
        endpoints = max(left+right, short)
        self.V, self.peak, self.ends, self.E = V, peak, endpoints, E
        self.info = dict(reciprocal=display(V), step_lower_trillionths=lo*10**12//1,
                         peak=display(peak), ends=display(endpoints))

        if row == 'cap':
            need(initial < F('1.999')*e, 'short caps')
        if row != 'outside':
            return
        minimum = F('.499')
        need(initial+D*e < minimum and w0 > slow*S, 'outside width')

        def envelope(y):
            return max(loss(w0+slow*(y-S)), loss(w1+fast*y))

        values = [envelope(E*i/4) for i in range(5)]
        self.integral = E*(2*sum(values)-values[0]-values[-1])/8
        wlast = w0+slow*(minimum-S-initial-D*e)
        need(wlast > F('.73') and V < F('.736') and R < F('.002'), 'last slope')
        need((1-R)/V > F('1.34') and 1/wlast < F('1.39'), 'right wall slopes')
        need(3 <= 2*t <= T < F('3.001'), 'left wall slope')
        need(Y < F('.63') and X*e*e+half < F('.501'), 'last height')
        need(D > T*Y*e and D > 0, 'nonnegative top intercept')
        # Each of these two terms bounds a length divided by n^5, n=sqrt(h).
        self.lb = half + gap/42
        rem2 = e*e+delta/x+e*M*f*f*d/x
        self.rb = half+(rem2+Y/wlast)/42
        need(self.lb < F('.514') and self.rb < F('.555'), 'secondary bases')
        c = T*e+f*e**2
        self.final = M*c+(M*f/x+c*e**p)*(T*e+X*e*e)+X*e**(p+2)*c*c/2
        self.info.update(integral=display(self.integral), terminal=display(self.final),
                         left_base=display(self.lb), right_base=display(self.rb))


def dimensions():
    # n >= 42, h = n^2, y >= 1/n, e >= 1/h.
    y, e = F(1,42), F(1,1764)
    rho, top = F('.61'), F('.641')
    need((41**2/rho)**8 < 2**92 and rho/(1-y)**2 < top, 'scale')
    low, high = F('4.18'), F('5.11')
    need(2*low*low*top**8 < 1 < 2*(high-e**5)**2*rho**8, 'strip width')
    A, W, G = F('.625'), F(2), F('.01')
    up = 2+3*e**4
    D, E = F('.499'), F('.501')
    need(half-20*e**2>D and half+20*e**2<E, 'main lengths')
    need(2-14*e>F('1.99') and up<F('2.001') and A+2*e**3<F('.626'), 'outer wall')
    # Main blocks and the two unused slivers beyond their side walls.
    main = 2*(half+20*e**2)*(up*e+3*e**3)+60*high*e**2
    main += high*((20+W)**2+(20+A)**2)*e**2/4+(A+1)**2*e**2+e**3
    need(main < F('.002'), 'main waste')
    x, X = F('8.34'), F('10.24')
    need(2*low-100*e**4 > x and 2*high+100*e**4 < X, 'channel slope')
    P, p = F('2.001'), F('1.999')
    need(W+3*e**3 < P and X*(E+up*P*e**3) < 7, 'projected width')
    need(W*(1-3*e**4)-7*e**2 > p and P*e < F('.00115'), 'short sides')
    need(G-up*P*e**2 > F('.00999') and 2*G*e<D, 'cap dimensions')
    trim = X*(G+up*P*e**2)**2
    need(trim < F('.002'), 'trim')
    # One contact block runs along the channel.
    j, B = F('1.15'), F('1.5')
    T = 2*j/(1-(j*e)**2)
    lam = 1+T*T*e*e/2
    f0, f = 2*j*j/(1+(j*e)**2), 2*j*j
    d = 1+X*T*e**4
    k0, k1 = f0*f0/X, f*f*d/x
    need(X*e**2 < 2*j and T*e < 1 and f*d*e**2 < F('.01'), 'middle angle')
    need(F('1.45') < 2*j-k1 and T < F('2.31') and p*f0 > T*e**2, 'middle heights')
    M = (P+X*B*y*e**3)/(1-f*d*e*e)+e**3
    c = T*e+lam-1
    span = D-(2*G+2*B*y+M*T*e)*e-(1+c)*e**4
    l, u = x*span/(f*d), X*E*lam/f0
    top_m = M+e**3
    need(span > F('.498') and 0 < l < u < p and top_m < F('2.003'), 'middle length')
    need(T*top_m*e**2 < span and T*e+X*e**3*c < 1, 'middle cut')
    left_base = B+(M-p)*T*y
    right_base = B+y**5+T*top_m*y
    need(left_base < F('1.501') and right_base < F('1.62'), 'inner sides')
    need(half+X*e**3 < F('.501') and P+top_m < F('4.01'), 'inner triangles')
    block = M*c+(E*lam+c*e**4)*T+X*e**6*c*c/2
    need(block < F('1.155'), 'contact block')
    return {key: display(v) for key, v in
            [('main',main), ('trim',trim), ('contact_block',block),
             ('contact_height',top_m), ('break_height',u), ('turn',k1)]}


def check():
    dims = dimensions()
    walls = {row:Wall(row) for row in ROWS}
    o, g, a, b, c = [walls[name] for name in ('outside','cap','left','right','channel')]
    need(o.integral < F('2.127') and o.final < F('.004'), 'outer chain')
    need(a.peak*a.E+a.ends < F('5.794') and b.peak < F('3.97') and b.ends < F('1.36'),
         'outer fillers')
    need(g.peak*g.E+g.ends < F('.029'), 'cap')
    need(c.peak < F('6.11') and c.ends < 4, 'middle fillers')
    outer = F('2.127')+F('.004')
    outer += (F('5.794')+F('3.97')*F('.63')+2*F('1.36')+F('1.07')*F('.501'))/42
    middle = (F('4.01')*F('6.11')+3*4+F('3.13')*F('.501'))/42
    need(outer < F('2.408') and middle < F('.907'), 'wall budget')
    total = F('.002')+2*F('2.408')+2*F('.029')+F('.002')+F('1.155')+F('.907')
    need(total == F('6.94') and F('2.82843')**2 > 8, 'combined')
    bounds = [4*(F('2.82843')/r+total*r**3) for r in (F('.61'),F('.641'))]
    need(max(bounds) < F('24.962'), 'tail coefficient')
    return dict(walls={k:w.info for k,w in walls.items()}, dimensions=dims,
                outer=display(outer), middle=display(middle), budget=display(total),
                coefficient_upper=display(max(bounds)))


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
