"""Geometric regression tests of the formulas, using reduced split cases.

These tests build actual rectangle families instead of counting via floor
sums. The integer separating-axis checker from small/ has no block logic.
The reduced split cases test geometry only. They are not cover entries.
"""
import csv
import json
import sys
from fractions import Fraction as F
from math import isqrt, ceil, floor, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from finite.check import HERE, UNIT, need, trig, chain, row, check_row
from small.check import verify
from tail.construct import Angle


def box(x,y,w,h,a=1,u=0,n=1,dx=0,dy=0):
    need(min(w,h,n) > 0, 'positive rectangle')
    return (x,y,a,u,w,h,n,dx,dy)


def transform(rs,X,Y,A,B,C,D):
    """Apply (x,y) -> (X+A*x+C*y, Y+B*x+D*y), including reflections."""
    det = A*D-B*C
    need(abs(det) == 1 and A*A+B*B == C*C+D*D == 1, 'orthogonal map')
    for x,y,a,u,w,h,n,dx,dy in rs:
        x,y = X+A*x+C*y, Y+B*x+D*y
        a,u = A*a+C*u, B*a+D*u
        if det < 0:
            x,y = x+h*u,y-h*a
        yield box(x,y,w,h,a,u,n,A*dx+C*dy,B*dx+D*dy)


def total(rs):
    return sum(w*h*n for _,_,_,_,w,h,n,_,_ in rs)


def columns(chi,z,L):
    for i in range(floor(L)):
        h = floor(chi+z*i)
        if h:
            yield box(i,0,1,h)


def block(chi,z,s,M,angle,P,L=None):
    T, Z, lam = angle.T, angle.Z, angle.lam
    tilted = min(P,ceil(M*Z))
    for i in range(tilted):
        j = floor(i/Z)
        yield box(s+i*lam-j*T,j,1,M-j,angle.a,angle.u)
    H = M if L is None else floor((chi+z*(s+lam*P))/(1+z*T))
    for j in range(H):
        p = min(P,ceil((j+1)*Z))
        end = P if L is None else floor(L-s+j*T-(lam-1)*min(P,(j+1)*Z+1))
        need(end >= p, 'row')
        if end > p:
            yield box(s+p*lam-j*T,j,end-p,1)
    if L is not None:
        j = H
        while True:
            x = T+(j+1-chi)/z
            if L-x < 1:
                return
            yield box(x,j,floor(L-x),1)
            j += 1


def start(chi,s,T):
    for j in range(floor(chi)):
        w = floor(s-(j+1)*T)
        if w > 0:
            yield box(0,j,w,1)


def close(chi,z,L,s,M,a):
    P = min(floor((L-s)*a.a),floor(M*a.Z))
    return list(block(chi,z,s,M,a,P,L))


def wall(chi,z,L,h,alpha,bias,optional=False):
    plain = list(columns(chi,z,L)) if optional else None
    try:
        want, steps = chain(chi,z,L,h,alpha,bias)
    except ValueError:
        if optional:
            return plain
        raise
    if optional and want <= total(plain):
        return plain
    Q = h**10
    delta = F(4*isqrt(floor(z*Q*Q)),Q) if bias else F(0)
    a = Angle(alpha/h,z)
    M = ceil((chi-a.w)/a.g)
    s = F(ceil(Q*(a.rho(M)-chi)/z),Q)
    out = list(start(chi,s,a.T))
    taken = 0
    while True:
        u = a.next_angle(Q,z)
        h2 = floor((M*u.d-u.w)/(u.a*u.d)+F(1,2)+delta)
        c = F(ceil(Q*a.c),Q)
        P = ceil((u.rho(h2)-chi)/z-s-c)
        if s+P+c > L:
            break
        out.extend(block(chi,z,s,M,a,P))
        taken += 1
        s, M, a = s+P+c, h2, u
    out.extend(close(chi,z,L,s,M,a))
    need(taken == steps and total(out) == want, 'wall count')
    return out


def end(hi, spec, vertical, moved=0):
    profile, h, b = spec[3:6]
    v,A,alpha,B,beta,gap,phi,cap,omega = (F(i,UNIT) for i in spec[6:15])
    g,sg = trig(F(b*b+1,b**3))
    z,W = sg/g,b*g+sg
    S,L = (hi,hi-b+W) if vertical else (hi-b,F(hi-b))
    k = 15 if vertical else 24
    m,I,J = spec[k:k+3]
    y0 = (L-(S-2*m-1)/g-b*sg-g)/2
    chi = y0-sg*z
    if profile == -2:
        return list(columns(chi,z,W))
    a = Angle(1/v,z)
    if profile == -1:
        s0 = (a.rho(m+1)-chi)/z
        s = ceil(s0+a.c+b-W)-(a.c+b-W)
        return list(start(chi,s,a.T))+close(chi,z,W,s,m+1,a)
    bias = profile < 14
    s = (a.rho(m)-chi)/z if bias else A*h**3+m*a.T
    e = s+I+a.c
    s2 = s+a.a*a.d/z
    e2 = s2+J+a.c
    need(I == floor(s2-s-a.c-gap*h**3) and J == floor(W-s2-a.c-B*h**3), 'widths')
    out = list(block(chi,z,s,m,a,I))+list(block(chi,z,s2,m+1,a,J))
    left = wall(s-a.T*chi,a.T,chi,h,alpha,bias)
    right = wall(W-e2,a.tau,(chi+z*e2)/(1+z*a.tau),h,beta,bias)
    # Test a deliberately wrong shift with moved > 0. The original chi is
    # the one used by both true endpoints of the interval.
    out.extend(transform(left,0,chi+moved,0,-1,1,0))
    out.extend(transform(right,W,0,0,1,-1,0))

    den = a.a+a.u*a.tau
    wm, zeta = (s2-e)/den, (a.u-a.a*a.tau)/den
    H, S = (chi+z*s2)/(a.a+z*a.u), a.w/(a.a+z*a.u)
    G = cap*h*h
    U,X,Y = H-G,wm-zeta*G,wm-zeta*(H+S*wm)
    bottom = wall(G-X*a.T,a.T,X,h,omega,bias,True)
    top = wall(G,S,Y,h,omega,bias,True)
    middle = wall(wm-zeta*U,zeta,U-G,h,phi,bias,True)
    fill = list(transform(bottom,X,G,-1,0,0,-1))
    fill.extend(transform(top,0,U,1,0,0,1))
    fill.extend(transform(middle,0,U,0,-1,1,0))
    out.extend(transform(fill,s2,0,-a.a,-a.u,-a.u,a.a))
    need(tuple(map(total,(left,right,bottom,top,middle))) == spec[k+3:k+8], 'end counts')
    return out


def build(spec,K,mutate=False):
    lo,hi,C,profile,h,b = spec[:6]
    need(lo <= K <= hi, 'shortening')
    g,sg = trig(F(b*b+1,b**3))
    W = b*g+sg
    side = K-b+W
    pieces = [box(0,0,K-b,K-b)]
    for vertical in [True,False]:
        S,L = (K,side) if vertical else (K-b,F(K-b))
        m = spec[15 if vertical else 24]
        R = S-2*m
        y0 = (L-(R-1)/g-b*sg-g)/2
        local = [box(sg,y0,b,1,g,sg,R,0,1/g)]
        moved = (hi-K)*(1/g-1)/2 if mutate else 0
        rs = end(hi,spec,vertical,moved)
        local.extend(rs)
        local.extend(transform(rs,W,L,-1,0,0,-1))
        if vertical:
            pieces.extend(transform(local,K-b,0,1,0,0,1))
        else:
            pieces.extend(transform(local,0,side,0,-1,1,0))
    Q = lcm(side.denominator,*(v.denominator for p in pieces for v in p))
    def scaled(i,v):
        if i in (4,5,6):
            return v
        need(Q%v.denominator == 0, 'common denominator')
        return v.numerator*(Q//v.denominator)
    runs = [[scaled(i,v) for i,v in enumerate(p)] for p in pieces]
    return dict(K=K,N=K*K-C,Q=Q,S=int(Q*side),runs=runs)


def samples():
    with (HERE/'intervals.csv').open() as f:
        r = csv.reader(f)
        next(r)
        found = set()
        for line in r:
            spec = tuple(map(int,line))
            if spec[3] in (-2,-1) and spec[3] not in found:
                found.add(spec[3])
                check_row(spec)
                yield spec
    # Two sets of inputs for each choice of rounding. These exercise
    # transfer and all five subregions without a very large geometry.
    for k,i,params in [
        (580,14,(4,66,100000,1800,11000,1000,11000,2200,6000,2000,6000)),
        (700,14,(4,80,110000,1500,9000,1700,9000,2600,4000,6000,4500)),
        (430,0,(4,45,60000,1000,10500,1300,10500,1000,3000,4000,7000)),
        (520,0,(4,66,100000,1800,11000,1000,11000,2200,6000,2000,6000))]:
        yield row(k-30,k,i,params)


def test():
    cases = []
    rejected = 0
    for spec in samples():
        lo,hi,C,i = spec[:4]
        for k in (lo,hi):
            obj = build(spec,k)
            count = verify(obj,k)
            cases.append(dict(lo=lo,hi=hi,K=k,C=C,profile=i,runs=len(obj['runs']),N=count))
        if i >= 0:
            wrong = build(spec,lo,True)
            try:
                verify(wrong,lo)
            except ValueError as err:
                need('overlap' in str(err), 'expected a separation failure')
                rejected += 1
    need(len(cases) == 12 and rejected == 4, 'geometry tests')
    return dict(cases=cases,shift_rejections=rejected)


if __name__ == '__main__':
    print(json.dumps(test(),indent=2))
