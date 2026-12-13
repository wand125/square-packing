"""Exact arithmetic for the two right-isosceles constructions and selected lemmas.
Run with python3 -IB check.py. Only the standard library is needed.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import json


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def verify(n, lower_left, inside):
    require(len(lower_left) == n, "square count")
    for x, y in lower_left:
        for i, j in product((0, 1), repeat=2):
            require(inside(x+i, y+j), (x+i, y+j))
    for (x, y), (u, v) in combinations(lower_left, 2):
        require(max(abs(x-u), abs(y-v)) >= 1, "interior overlap")
    print("Checked", n, "squares,", 4*n, "vertices,", comb(n, 2), "pairs")


def points():
    # Coordinates are in quarters, weights in halves.
    marks = [(2, 6, 1), (6, 2, 1), (3, 4, 1), (4, 3, 1),
             (3, 8, 2), (8, 3, 2), (6, 6, 2)]
    source = Path(__file__).resolve().parents[1] / "n6/n6_cert.json"
    data = json.loads(source.read_bytes())
    require(F(data["L"]) == 4, "old certificate leg")
    require(marks == [(4*F(z["x"]), 4*F(z["y"]), 2*F(z["w"]))
                      for z in data["points"]], "marks")
    require(sum(w for _, _, w in marks) == 10, "weight")
    require(all((x-6)**2+(y-6)**2 <= 16 for x, y, _ in marks), "radius")
    for i, j in [(0, 3), (1, 2)]:
        for k in (0, 1):
            require(marks[i][k]+4*marks[j][k] == 18, "crossing")
    print("Checked seven points, weights, distances and crossing")


class Poly:
    """Integer coefficients in increasing degree."""
    def __init__(self, *coefficients):
        self.coeffs = coefficients

    def __add__(self, other):
        a, b = self.coeffs, other.coeffs
        n = max(len(a), len(b))
        return Poly(*(x+y for x, y in zip(a+(0,)*(n-len(a)), b+(0,)*(n-len(b)))))

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly(*(other*x for x in self.coeffs))
        a, b = self.coeffs, other.coeffs
        coeffs = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coeffs[i+j] += x*y
        return Poly(*coeffs)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)


def equal(lhs, rhs, label):
    require(not any((lhs-rhs).coeffs), label)


def five_identities():
    # c=C/D, s=S/D in the tangent half-angle parameter. Clear denominators.
    D, C, S = Poly(1, 0, 1), Poly(1, 0, -1), Poly(0, 2)
    equal(C*C+S*S, D*D, "unit circle")
    for U, V in ((C, S), (S, C)):
        equal(D*(4*D*D-4*U*(2*D-U-V)-3*V*D),
              4*(D-U)*(D-U)*(D-V)+(2*U-D)*(2*U-D)*V, "equation 3")
    equal((2*(C+S)-5*D+4*C)*D-(C-S)*(2*C+3*S-2*D),
          D*D-C*S+(D-C)*(5*C-3*D), "hypotenuse endpoint")
    equal((4*D-2*C-S)*C+S*(D-S),
          2*C*D+(C+S-D)*(D-C), "switch w=ku")
    equal(((2*D-2*C-S)*S+C*(D-C))*(D+C),
          S*S*(2*S-D), "switch u=kw")
    omega = (D-C)*(D-S)
    equal(2*omega, (C+S-D)*(C+S-D), "omega")
    equal(4*omega*S+(4*C-3*D)*C*C, (C*C-4*omega)*D, "slope -c/r")
    print("Checked the five-square polynomial identities")


def nine_bounds():
    # t = 1/sqrt(2). The strict rational comparisons follow by squaring.
    require(F(65, 92)**2 < F(1, 2) < F(43, 60)**2, "bounds on t")
    require(F(65, 92) > F(31, 44), "distance from E to Z")
    require((62-2*F(2, 3))/45 <= F(27, 20) <= F(7, 2)-3*F(43, 60),
            "quadratic estimate")
    # f - 3*d^2/4 = (92*t - 65)/16. Compare 1 and t coefficients.
    require((F(-7, 2)-F(3, 4)*F(3, 4), 5+F(3, 4)) ==
            (F(-65, 16), F(92, 16)), "positive remainder")
    print("Checked the nine-square rational estimates")


if __name__ == "__main__":
    verify(5, [(x, y) for y in range(2) for x in range(3-y)],
           lambda x, y: x >= 0 and y >= 0 and x+y <= 4)
    verify(9, [(x, y) for y in range(3) for x in range(y+1, 6-y)],
           lambda x, y: 0 <= y <= x and x+y <= 7)
    points()
    five_identities()
    nine_bounds()
