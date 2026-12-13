"""Rational checks for the estimates in TEN.md. Python 3.10+, no packages."""

from fractions import Fraction as Q
from itertools import product


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def interval(b, c, lo, hi, name):
    """Certify lo < b + c/sqrt(3) < hi by squaring positive numbers."""
    bounds = f"{name} in ({lo}, {hi})"
    lo, hi = Q(lo), Q(hi)
    check(b < lo < hi and c > 0, name + " signs")
    check(3 * (lo - b) ** 2 < c**2 < 3 * (hi - b) ** 2, name)
    print(bounds)


def main():
    # Section 1. The coefficients of squared norms are stored as pairs
    # (r, s) representing r + s*q, with q^2 = 3/4.
    q0, q1, q2 = Q(".866025"), Q(".866026"), Q(3, 4)
    F, B, Y = Q(".14"), Q(".87"), Q(".939")
    check(0 < q0 < q1 and q0**2 < q2 < q1**2, "q bounds")
    check(q1 < B and 2 + B - F < 1 + 2 * q0, "altitude and seven squares")
    check(0 < F < B < Y < 1 and 2 + B == Q("2.87"), "five squares and cut")
    for s, t in product((-1, 1), repeat=2):
        x, u = Q(3 - t, 4), Q(1 + s, 2)
        y, v = Q(3 - s, 4), Q(1 + t, 2)
        norm = (x*x + y*y + q2*(u*u + v*v), 2*(x*u + y*v))
        check(norm == (2, 2) or norm == (2, 0), "support norm")
    check(2 + 2*q1 < Q(39, 20)**2, "sum of half-widths")
    check(2 + 3*q0 - Q(39, 20) > 3*B, "at most two designations")

    # Section 2. Compare coefficients, in increasing order of degree in a.
    N = Q("1.414214")
    h, k, r = Q(".9497"), Q(".1213"), Q(".8284")
    A, D = Q("1.1937"), Q(".2433")
    C, E = Q("1.21688"), Q(".2677")
    e, j = 2*(1 - Y), 2*(Y - B)
    check(0 < N and N*N > 2 and h - k == r, "square root of two and slope")
    check(k*(1 + N)*2*N < r and r*(1 + N) < 2, "high edge")
    check(e == Q(".122") and (A, D) == (h + 2*e, k + e), "first line")
    check(Q("2.19")**2 < 4*Q("1.2"), "second line discriminant")
    check((C, E) == (h + Q("2.19")*e, k + Q("1.2")*e), "second line")
    f = A - D
    check(f == Q(".9504") < 1 and 0 < D and 0 < E and A < C < 2*(Y - F), "one F")
    check(0 < j == Q(".138") < 1, "one J")
    check(A - D*Q(".15") > 1 and j/Q(".15") == Q(".92") < f, "J high edge")

    # Section 3. Compare coefficients in the order a^2, a*b, b^2.
    S, T = Q("1.733"), Q(".867")
    check(2*q1 < S and q1 < T, "angle bounds")
    FF, FJ, JJ = Q("1.9669"), Q("1.1426"), Q(".3183")
    check(2 > FF and 2*C - E*S > FF, "FF pure terms")
    w, z = Q(".12165"), Q(".0165")
    check(2*w == D and f + 1 + z == FF, "FF mixed estimate")
    alpha = (w - z) / q2
    P, U, V = Q(".01855"), Q(".1402"), Q(".2652")
    check((alpha - w, alpha, alpha + Q(1, 8)) == (P, U, V), "FF quadratic form")
    check(P > 0 and U*U < 4*P*V, "FF both signs")

    R, W = Q(".3339"), Q(".202")
    M, Z = Q(".3186"), Q(".184")
    check(2*j == Q(".276") < 1 and 0 < M < R < 1, "J at its cap")
    check(R*R < 4*j*W and M*M < 4*j*Z, "J linear estimates")
    p = 2*j
    check(p/4 == j/2 and 1 + 2*j - j*T - p*p/8 > FJ, "FJ quadratic")
    K = E*E + E*W + W*W
    left = (4*K - 3*E*E, -4*K - 6*E*W, 4*K - 3*W*W)
    right = ((E + 2*W)**2, -2*(E + 2*W)*(2*E + W), (2*E + W)**2)
    check(left == right, "weighted angular estimate")
    check(K < Q(".4081")**2 and C + R - Q(".4081") == Q("1.14268") > FJ, "FJ linear")
    check(2*M - Z*S > JJ, "two J")

    # Section 4. These are all integer pairs with 0 <= Fi <= Bi <= 2.
    table = {
        (0, 0): (0, "-.0661"),
        (0, 1): (j, ".1261"),
        (1, 1): (f, ".9504"),
        (0, 2): (JJ, ".3183"),
        (1, 2): (FJ, "1.1426"),
        (2, 2): (FF, "1.9669"),
    }
    for b in range(3):
        for a in range(b + 1):
            bound, stated = table[a, b]
            check(Q(8243*a + 1922*b - 661, 10000) == Q(stated) <= bound, "price table")
    total = Q(8243*3*4 + 1922*3*6 - 661*10, 10000)
    check(6 + 3*(2 + B - Y)/q0 < Q("12.690") < total == Q("12.6902"), "contradiction")

    # Section 5. Write every length as b + c/sqrt(3).
    old, new, upper = Q(4), 2*(2 + B), Q(6)
    check(upper - 2 == old and 2 + 2/q1 > 4, "space for four and six")
    check(new == Q("5.74") and new - old == Q("1.74"), "lower bound")
    check(upper - new == Q(".26"), "gap")
    interval(3, old, "5.30940107675850", "5.30940107675851", "nine")
    interval(2, new, "5.31399054514845", "5.31399054514846", "ten lower")
    interval(2, upper, "5.46410161513775", "5.46410161513776", "ten upper")
    interval(-1, new - old, ".00458946838994", ".00458946838995", "increase")
    interval(0, upper - new, ".15011106998930", ".15011106998931", "remaining gap")
    print("All rational estimates in the ten-square argument passed.")


if __name__ == "__main__":
    main()
