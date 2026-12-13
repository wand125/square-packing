"""Exact checks on the constructions and selected estimates in the proofs.
Run with python3 -IB check.py. Only the standard library is needed.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from typing import NamedTuple


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Root3(NamedTuple):
    """a + b sqrt(3), stored as two rational numbers."""

    a: F
    b: F

    def __add__(self, other):
        if not isinstance(other, Root3):
            other = Root3(F(other), F(0))
        return Root3(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Root3(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Root3):
            return Root3(self.a * other, self.b * other)
        return Root3(self.a * other.a + 3 * self.b * other.b,
                     self.b * other.a + self.a * other.b)

    __rmul__ = __mul__

    def nonnegative(self):
        if self.a >= 0:
            return self.b >= 0 or self.a**2 >= 3 * self.b**2
        return self.b >= 0 and 3 * self.b**2 >= self.a**2


q = Root3(F(0), F(1, 2))
half = F(1, 2)


def square(x, y):
    return ((x, y), (x+1, y), (x+1, y+1), (x, y+1))


def rotate(vertex, centre):
    x, y = difference(vertex, centre)
    return (centre[0] - half*x - q*y, centre[1] + q*x - half*y)


def difference(p, r):
    return p[0]-r[0], p[1]-r[1]


def dot(p, r):
    return p[0]*r[0] + p[1]*r[1]


def verify(n, side, packing):
    require(len(packing) == n, "number of squares")
    axes = []
    for vertices in packing:
        a, b, c, d = vertices
        u, v = difference(b, a), difference(d, a)
        require(difference(c, d) == u, "parallelogram")
        require(dot(u, u) == dot(v, v) == (1, 0) and dot(u, v) == (0, 0),
                "orthogonal unit edges")
        axes.append((u, v))
        for x, y in vertices:
            require(all(z.nonnegative() for z in
                        (y, q*x-half*y, q*(side-x)-half*y)), "outside triangle")
    for i, j in combinations(range(n), 2):
        diffs = [difference(v, w) for v in packing[i] for w in packing[j]]
        require(any(all((sign*dot(a, d)).nonnegative() for d in diffs)
                    for a in axes[i]+axes[j] for sign in (1, -1)), (i, j))
    print("Checked", n, "squares,", 4*n, "vertices,", comb(n, 2), "pairs")


def constructions():
    start = F(2, 3)*q  # 1/sqrt(3)
    for length in (2, 3):
        side = length + 4*start
        centre = (half*side, F(1, 3)*q*side)
        packing = []
        row = [square(start+j, Root3(F(0), F(0))) for j in range(length)]
        for _ in range(3):
            packing.extend(row)
            row = [tuple(rotate(p, centre) for p in sq) for sq in row]
        verify(3*length, side, packing)
        if length == 2:
            # TEN.md. Add four below this six-square triangle.
            top = [tuple((x+start, y+1) for x, y in box) for box in packing]
            bottom = [square(3*start-1+i, Root3(F(0), F(0))) for i in range(4)]
            verify(10, side+2*start, bottom+top)
    side = 2 + 4*start
    verify(5, side, [square(half*(side-length)+i, Root3(F(j), F(0)))
                     for j, length in enumerate((3, 2)) for i in range(length)])


def shift(coeff, x):
    """Coefficients of p(h+x) in rising powers of h, by the binomial theorem."""
    return [sum(c*comb(i, k)*x**(i-k) for i, c in enumerate(coeff) if i >= k)
            for k in range(len(coeff))]


def polynomials():
    # FIVE-ANGLES, section 4. Use q^2 = 3/4 to check every sign.
    coeff = (24*q-20, 40*q-31, 9-8*q, 14-16*q)
    require(all(c.nonnegative() and c != (0, 0) for c in coeff), "cubic signs")
    require((2283*q-1961).nonnegative(), "arc endpoint")
    require(F(32, 37)**2 < F(3, 4) < F(7, 8)**2, "bounds on q")
    # ANGLES, final two polynomials. For 1/2 <= r <= 1 write h = r-x.
    m, j, a = map(F, (".5358", ".067", ".123"))
    p = [2*(1+m)*j, m*m/4-(3+2*m)*j, -m*m, m*m]
    require(shift(p, F(".92")) == list(map(F, (
        ".00141368119232", "-.000299307312", ".5052636864", ".28708164"))),
        "first polynomial")
    # f(r) = (m + 2r(1-r)/5)(r-1/2)^2.
    f = [m/4, F(1, 10)-m, m-half, F(4, 5), -F(2, 5)]
    p = [x-y for x, y in zip([0]+[2*c for c in f], f+[0])]
    p[0] += 3*j+(1+m)*a
    p[1] -= 4*j+2*a
    require(shift(p, F(".9")) == list(map(F, (
        ".0004938", "-.006032", "1.01392", "-.0084", "-1.6", "-.8"))),
        "second polynomial")
    require(F(".5052636864")-F(".28708164")/2 > F(".35") and
            F("1.01392")-F(".0084")/5-F("1.6")/25-F(".8")/125 > F(".94"),
            "quadratic lower estimates")
    require(F(".0003")**2 < 4*F(".35")*F(".0014") and
            F(".0061")**2 < 4*F(".94")*F(".00049"), "discriminants")
    print("Checked five-square signs and both nine-square polynomials")


if __name__ == "__main__":
    constructions()
    polynomials()
