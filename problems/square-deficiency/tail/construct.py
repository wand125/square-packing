#!/usr/bin/env python3
"""Parameters for Theorem 1 above 2**92. Optionally count a specific packing.

Without --count this just applies (25) with exact integer roots. With --count
the end geometry is recomputed, following the prescription in Sections 3-4
and 8. The large-K proof does not rely on the test instances.
"""
import argparse
import json
import sys
from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from finite.check import END, chain, floor_sum, need, trig


def params(k):
    need(k > END, 'use finite/generate.py up to 2^92')
    n = 1+isqrt(isqrt(isqrt(isqrt((61**8*k-1)//100**8))))
    h = n*n
    b = 1+isqrt((h*h*k-1)//2)
    need((n-1)**16*100**8 < 61**8*k <= n**16*100**8, 'sixteenth root')
    need(2*(b-1)**2 < h*h*k <= 2*b*b, 'band width')
    c = isqrt(isqrt(isqrt((24962**8*k**3-1)//1000**8)))
    need((1000*c)**8 < 24962**8*k**3 <= (1000*(c+1))**8, 'rounding')
    g, u = trig(F(b*b+1, b**3))
    side = k-b+b*g+u
    need(k-1 < side < k and 0 < c < 2*k-1, 'side')
    return dict(K=k, n=n, h=h, b=b, side=str(side), C_max=c, N_min=k*k-c)


class Angle:
    def __init__(self, t, z):
        self.a, self.u = trig(t)
        self.T = self.u/self.a
        self.q = 1-self.a
        self.lam = 1/self.a
        self.d = 1+z*self.T
        self.g = 1-self.q*self.d
        self.w = self.u-z*self.a
        self.Z = self.a*self.q*self.d/z
        self.tau = self.T-(self.lam-1)*self.Z
        self.c = self.T+self.lam-1
        need(0 < z <= self.T < 1 and 0 < self.tau < self.T and self.g > 0, 'angle')

    def rho(self, M):
        return M*self.a*self.d+self.w

    def next_angle(self, Q, z):
        x, y = self.tau.numerator, self.tau.denominator
        p = (isqrt(Q*Q*(x*x+y*y))-Q*y)//x
        need(0 < p < Q and 2*(p+1)*Q*y > (Q*Q-(p+1)**2)*x, 'angle grid')
        nxt = Angle(F(p, Q), z)
        need(nxt.T <= self.tau, 'slope separation')
        return nxt


def rows(chi, z, L, scale, alpha):
    need(chi > 0 and z > 0 and L >= 0, 'trapezoid')
    if L == 0:
        return 0
    plain = floor_sum(floor(L), z, chi)
    a = Angle(alpha/scale, z)
    Q = scale**10
    M = ceil((chi-a.w)/a.g)
    if F(ceil(Q*(a.rho(M)-chi)/z), Q) >= L:
        return plain
    return max(plain, chain(chi, z, L, scale, alpha, False)[0])


def start(chi, z, s, T, n):
    base = s-T*chi
    need(base >= 0, 'left triangle')
    step = T+1/z
    triangle = floor_sum(floor(base/step), -step, base-step)
    return rows(base, T, chi, n, F('1.3'))+triangle


def bend(chi, z, L, s, M, a, P, D, n):
    need(s >= M*a.T and chi+z*s >= a.rho(M), 'contact')
    e = s+P+(a.c if P else 0)
    V = e+P*(a.lam-1)
    J, Y = P/a.Z, (chi+z*V)/a.d
    need(0 <= J <= M and J <= Y and a.T*Y <= V and e+D <= L, 'bend')
    need(e-a.tau*J == V-a.T*J, 'join')
    low = rows(L-e, a.tau, J, n, F('1.3'))
    high = rows(L-e+a.tau*J, a.T, Y-J, n, F('1.3'))
    triangle = floor_sum(floor(chi+z*L-Y), -1/z, L-(Y+1-chi)/z)
    return M*P+low+high+triangle


def outside(chi, z, L, h, n):
    Q = h**10
    D = F(n**5, 2)
    a = Angle(F(3,2*h), z)
    M = ceil((chi+z*D-a.w)/a.g)
    s = F(ceil(Q*(a.rho(M)-chi)/z), Q)
    need(M >= chi and D+M*a.T <= s < L-D, 'outside start')
    count = start(chi, z, s, a.T, n)
    while True:
        need(M >= 1 and M*a.T <= s and 0 <= chi+z*s-a.rho(M) < z, 'wall block')
        u = a.next_angle(Q, z)
        m2 = floor((M*u.d-u.w)/(u.a*u.d)+F(1,2))
        c = F(ceil(Q*a.c), Q)
        P = ceil((u.rho(m2)-chi)/z-s-c)
        s2 = s+P+c
        need(P > 0 and m2 >= M and c >= a.c, 'new cut')
        if s2 > L-D:
            break
        count += M*P
        a, M, s = u, m2, s2
    P = max(0, min(floor(L-D-s-a.c), floor(M*a.Z)))
    return count+bend(chi,z,L,s,M,a,P,D,n)


def count(k):
    ans = params(k)
    n,h,b = (ans[s] for s in ('n','h','b'))
    gamma, sigma = trig(F(b*b+1,b**3))
    W, z = b*gamma+sigma, sigma/gamma
    a = Angle(F(1,h**2),z)
    D = F(5*h**3,8)
    G = F(h**3,100)
    den = a.a+a.u*a.tau
    zd = a.a*a.d
    zeta, S_m = a.a*(a.T-a.tau)/den, a.w/zd
    sig = 1/den-zeta*z/zd
    pad = F(3*n**5,2)
    mid = Angle(F(23,20*h), zeta)

    def end(S, length):
        D0 = ((S-1)/gamma+b*sigma+gamma-length)/2+sigma*z
        m = ceil((D0+a.w-z*D)/(1/gamma-a.g))
        chi = m/gamma-D0
        s = D+m*a.T
        need(0 < chi < m and 2*m < S and chi+z*s >= a.rho(m), 'first level')
        s20 = s+zd/z
        I = floor(s20-s-a.c-2*h**3)
        e = s+I+a.c
        chi0 = (s20-e)/den-zeta*((chi+z*s20)/zd-G)
        M = ceil((chi0+zeta*pad-mid.w)/mid.g)
        delta = (M*mid.g+mid.w-zeta*pad-chi0)/sig
        s2 = s20+delta
        need(sig > F(1,2) and 0 <= delta < 2, 'contact displacement')
        J = floor(W-D-s2-a.c)
        e2 = s2+J+a.c
        need(I > 0 and J > 0 and e < s2 and e2 <= W, 'band widths')
        need(s2 >= (m+1)*a.T and chi+z*s2 >= a.rho(m+1), 'second level')
        Lr = (chi+z*e2)/(1+z*a.tau)
        need(e2 >= a.tau*Lr, 'outer cut')
        left = outside(s-a.T*chi, a.T, chi, h, n)
        right = outside(W-e2, a.tau, Lr, h, n)

        wm, H = (s2-e)/den, (chi+z*s2)/zd
        Xb, Xt = wm-zeta*G, wm-zeta*(H+S_m*wm)
        need(0 < Xb and 0 < Xt and 0 < S_m < a.T and a.T*Xb <= G < H/2, 'caps')
        lower = rows(G-a.T*Xb, a.T, Xb, h, F('2.5'))
        upper = rows(G, S_m, Xt, h, F('2.5'))
        width = wm-zeta*(H-G)
        L = H-2*G
        cut = pad+M*mid.T
        P = floor(L-pad-cut-mid.c)
        need(M >= width and P > 0 and width+zeta*cut == mid.rho(M), 'exact contact')
        middle = start(width, zeta, cut, mid.T, n)
        middle += bend(width, zeta, L, cut, M, mid, P, pad, n)
        loss = m*b-m*I-(m+1)*J-left-right-lower-upper-middle
        return dict(m=m, I=I, J=J, left=left, right=right, bottom=lower, top=upper,
                    bridge=middle, M=M, P=P, loss=loss)

    a1 = end(k,k-b+W)
    a2 = end(k-b,F(k-b))
    C = 2*(a1['loss']+a2['loss'])
    need(0 < C <= ans['C_max'], 'count against (25)')
    ans.update(vertical=a1, horizontal=a2, C=C, N=k*k-C)
    return ans


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('K', type=int)
    parser.add_argument('--count', action='store_true', help='walk the wall chains at this K')
    opt = parser.parse_args()
    print(json.dumps((count if opt.count else params)(opt.K), sort_keys=True))
