"""Exact rational enclosures for the primary dimensions in Sections 8 and 9.

Put t=1/h. Bounds use the whole closed interval 0 <= t <= 1/1764,
including the limiting value. Cancel common powers of t before evaluation.
The unit of every quantity is stated in the comments or in RANGES.md.
"""
from fractions import Fraction as F
from math import floor, ceil
import json


def need(ok, description):
    if not ok:
        raise ValueError(description)


class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(lo if hi is None else hi)
        need(self.lo <= self.hi, 'ordered interval')

    @staticmethod
    def wrap(value):
        return value if isinstance(value, I) else I(value)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        b = self.wrap(other)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-self.wrap(other))

    def __rsub__(self, other):
        return self.wrap(other) + (-self)

    def __mul__(self, other):
        b = self.wrap(other)
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return I(min(p), max(p))

    __rmul__ = __mul__

    def inverse(self):
        need(self.lo*self.hi > 0, 'denominator excludes zero')
        return I(1/self.hi, 1/self.lo)

    def __truediv__(self, other):
        return self * self.wrap(other).inverse()

    def __rtruediv__(self, other):
        return self.wrap(other) * self.inverse()

    def __pow__(self, n):
        need(isinstance(n, int) and n >= 0, 'natural exponent')
        r = I(1)
        for _ in range(n):
            r = r*self
        return r

    def within(self, lo, hi, name):
        need(F(lo) < self.lo <= self.hi < F(hi), name)

    def report(self):
        # Only used for output. The comparisons above use exact rationals.
        def display(x):
            u, v = divmod(abs(x), 10**8)
            return ('-' if x < 0 else '') + f'{u}.{v:08d}'
        return [display(floor(self.lo*10**8)), display(ceil(self.hi*10**8))]


def check():
    t = I(0, F(1, 1764))
    beta = I('4.18', '5.11')
    r = I(0, 1)                        # independent floor or ceiling remainder
    A, Fgap = I('.625'), 2
    j = t**5/beta                      # 1/b
    p = j*(1+j*j)                      # t_b
    # sigma=j*sigma0, z=j*Z0, 1/gamma-1=j^2*dg.
    sigma0 = 2*(1+j*j)/(1+p*p)
    Z0 = 2*(1+j*j)/(1-p*p)
    dg = 2*(1+j*j)**2/(1-p*p)
    ds = 2*(2+j*j)/(1+p*p)            # (2-sigma0)/j^4
    dz = 2*(1+(1+j*j)**2)/(1-p*p)     # (Z0-2)/j^2
    dd = 2*(3+3*j*j+j**4)/(1-p*p)     # (dg-2)/j^2
    eps = j**3*sigma0                  # b-W
    need(0 < sigma0.lo and sigma0.hi < 3 and ds.hi < 6, 'band sine')
    need(0 < dz.lo and dz.hi < 8 and 0 < dd.lo and dd.hi < 10, 'band angle')
    # S>=K-b, K>2(b-1)^2/h^2 and K<=2b^2/h^2.
    need((2*(1-j)**2-t**3/beta).lo > F('1.9'), 'range of S')
    U = I('1.9', 2)                    # S h^2/b^2
    # D0=1+d0*t^2. 0<=S-ell<=eps.
    d0 = (U*dg+r*t**13*sigma0/beta**3-t**18*ds/beta**4+
          sigma0*Z0*t**8/beta**2)/2
    need(d0.lo > 0 and (t*t*dd+sigma0*(j+Z0)/2).hi < 12, 'D0')

    # q=Q*t^4, u=Q*t^2, T=theta*t^2, z=Z*t^5.
    Z = Z0/beta
    Q = 2/(1+t**4)
    a = 1-Q*t**4
    theta = 2/(1-t**4)
    w = Q-t**3*Z*a                     # (u-za)/t^2
    d = 1+t**7*Z*theta
    c = theta*t**2+t**4*Q/a
    need(a.lo > 0 and (theta-t**3*Z).lo > 0 and (theta*t*t).hi < 1, 'angle')
    D = dg/beta**2+t*Z*Q*theta         # denominator of (6) is q+t^10*D
    den = Q+t**6*D
    need(D.lo > 0 and (D*beta**2).hi < 4, 'height denominator')
    num = d0+w-Z*A
    num.within(-11, 4, 'height numerator')
    # M=m*t^4. err=(M-1/2)/t^2, retaining cancellation at t=0.
    err = (Q*t**2/2+num-t**4*D/2)/den + r*t**2
    err.within(-10, 10, 'height rounding')
    M = F(1, 2)+t**2*err
    delta = d0-M*t**4*dg/beta**2       # (m-chi-1)/t^2
    delta.within(0, 3, 'main offset')
    chi = M-t**4*(1+delta*t**2)        # chi*t^4
    need((2*err+Q*t*t).hi < 6, 'height times q')
    need((den+2*Z*t).hi < 3, 'both contact errors')
    need((U*beta**2-2*M*t**4-10*t**8).lo > 0, 'central rows')
    need(chi.lo > 0 and (U*beta**2-eps*t**8-chi*t**4).lo > 0, 'end height')
    need((t*t*theta*chi).hi < 1 and (theta*chi).hi < 2, 'left cut')
    kappa = Q**2*d/Z                   # kappa/t^3
    kappa.within(0, 14, 'bend')
    tau = theta-t*kappa                # (T-kappa)/t^2
    tau.within('1.99', '2.001', 'right slope')
    theta.within('1.99', '2.001', 'left slope')
    s = t*t*A+M*t**3*theta             # s*t^5
    span = a/Z+t**7*Q                  # (a/z+u)*t^5
    span_error = -Q/Z-dz*t**6/(2*beta*Z0)+t**3*Q
    span_error.within(-8, 8, 'offset from b/2 in units of h')
    s2 = s+span+2*r*t**5
    e = s+span-t*t*Fgap-r*t**5
    e2 = beta-t**5*(eps+r)-A*t*t
    need((s2-(M+t**4)*t**3*theta).lo > 0, 'second start')
    need((e-s-c*t**5).lo > 0 and (e2-s2-c*t**5).lo > 0, 'positive widths')
    need((e2-beta/2).lo > 0, 'second cut past midpoint')
    Lr = (chi+t**4*Z*e2)/(1+t**7*Z*tau)
    need((e2-t**3*tau*Lr).lo > 0, 'outer right wall')
    chi.within('.499', '.501', 'outer left length')
    Lr.within('.499', '.501', 'outer right length')
    need((A+t**5*theta*(1+t*t*delta)).hi < F('.626') and
         (A+t**3).hi < F('.626'), 'outer intercepts')

    # In the rotated gap, a+u*tau_actual = 1+t^4*Dgap.
    Dgap = Q*(tau-1)
    Dgap.within(0, 3, 'rotation')
    rot = 1+t**4*Dgap
    zeta = a*kappa/rot                 # zeta/t^3
    zeta.within('8.34', '10.24', 'slope in gap')
    zeta_error = (-Q*(Q**2+Q+2) + t**3*a*Q**2*Z*theta
                  - 2*Z0*Dgap - 2*dz*t**6/beta**2)/(Z*rot)
    zeta_error.within(-100, 100, 'error from twice beta in units of 1/h^4')
    ad = a+t**7*Z*Q
    slope = w/ad
    slope.within('1.99', '2.001', 'top slope')
    H = (chi+Z*s2*t**4)/ad
    H.within('.499', '.501', 'middle length')
    W = (Fgap+3*r*t**3)/rot       # W_m*t^3
    G = I('.01')
    bottom = W-zeta*G*t**3
    top = W-zeta*t**2*(H+slope*t**3*W)
    middle = W-zeta*t**2*(H-G*t)
    for value in (W, bottom, top, middle):
        value.within('1.999', '2.001', 'width in gap')
    need((G-theta*t*t*bottom).lo > F('.00999') and (H-2*G*t).lo > 0, 'caps')
    need((1/rot-t**8*zeta*Z/ad).lo > F('0.5'), 'second contact')

    # Errors in (13), divided by t^2. Use cancellations before substitution.
    error1 = -delta+Z*(A-Fgap-r*t**3+M*t*t*kappa)-Q*t*t+t**5*Z*Q
    error2 = -delta+dz*t**8/beta**2-Z*((eps+r)*t**3+A+(M+t**4)*t*tau)
    error1.within(-22, 22, 'first cut slack')
    error2.within('-20.625', '20.625', 'second cut slack')
    need((12*j+(M*t**11+2*t**15)*sigma0/beta**3).hi < F(1, 2), 'end area error')
    need((15+18*t*t).hi < 60, 'mixed loss error')
    need((Z*(A+1)**2).hi < (1+A).lo**2, 'unused triangles')
    values = dict(height_error=err, offset=delta, kappa=kappa, length_left=chi,
                  length_right=Lr, slope=zeta, slope_error=zeta_error, length_gap=H,
                  width_gap=middle, first_slack=error1, second_slack=error2)
    return {k: v.report() for k, v in values.items()}


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
