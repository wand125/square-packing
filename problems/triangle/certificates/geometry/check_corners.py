"""Check the rational constants in TEN-CORNERS.md. Python 3.10+."""

from fractions import Fraction as Q


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def interval(label, base, numerator, left, right):
    """Certify a two-sided estimate of base + numerator / sqrt(3)."""
    lo, hi = Q(left) - base, Q(right) - base
    check(0 < lo < hi and numerator > 0, label + " signs")
    check(3*lo**2 < numerator**2 < 3*hi**2, label)
    print(f"{label} in ({left}, {right})")


def main():
    # Section 1. q is between lo and hi, with square exactly 3/4.
    lo, hi, q2 = Q(".866025"), Q(".866026"), Q(3, 4)
    check(0 < lo < hi and lo**2 < q2 < hi**2, "q")
    F, B, Y = Q(".14"), Q(".872"), Q(".939")
    check(0 < F < B < Y < 1 and hi < B, "altitude and five squares")
    check(2+B-F < 1+2*lo, "seven squares")
    check(2+3*lo-Q(39, 20) > 3*B, "no triple mark")
    cap = 1+hi+B
    step = lo-F
    check(4*step > cap, "at most four F per wall")
    check(F+cap-3*step < lo and 2*F < lo, "shared corner")

    # Section 2. The slopes, slopes' signs and lengths are rational.
    FF, FJ, JJ = Q("1.96705"), Q("1.14623"), Q(".30945")
    h0, d0, h1, d1 = Q("1.1937"), Q(".2433"), Q("1.21688"), Q(".2677")
    f, j = h0-d0, 2*(Y-B)
    check(f == Q(".9504") < 1 and j == Q(".134"), "one mark")
    check(Q(9, 8) < 2*(Y-F), "F lower edge")
    check(2*hi < Q("1.733") and 2*h1-d1*Q("1.733") > FF and 2 > FF,
          "FF equal types")
    center = Q(".96")
    coeff = (h0+1-FF-d0*center/2) / q2
    u, v = coeff-d0/(2*center), coeff+Q(1, 8)
    check(center/2 == Q(".48") and 2*center == Q("1.92"), "FF tangent")
    check((u, coeff, v) == (Q(".01976925"), Q(".146488"), Q(".271488")),
          "FF mixed coefficients")
    check(u > 0 and coeff**2 < 4*u*v, "FF mixed signs")
    check(4*j == Q(".536") and 0 < JJ < 1 and (4*j)**2 > 3*JJ**2,
          "JJ reciprocal bound")

    intercept, slope, curve = Q(".285106"), Q(".151652"), Q(".433")
    check(0 < intercept < 1 and intercept**2 < 4*j*slope, "J supporting line")
    check(lo/2 > curve > 0, "phase relation")
    a, b = Q(1, 8)+curve*slope, slope/2
    c = 1+intercept-slope*hi-FJ
    check((a, b) == (Q(".190665316"), Q(".075826")), "FJ coefficients")
    check(a > 0 and b**2 < 4*a*c, "FJ quadratic")
    old = Q(".138")
    check(j/old == Q(67, 69) < 1 and Q("1.1426")-f == Q(".1922"),
          "former FJ bound")
    x, a0, b0 = Q(".0047"), Q(".76"), Q(".65")
    check(f+j/old*Q(".1922")+2*x > FJ, "clearance")
    check(h1-d1*a0+j > FJ and f+j/b0 > FJ and 0 < j < b0, "phase cutoffs")

    # Section 3. Check each sign of the second projection coefficient.
    k = 2-2*hi
    neg, left, right = Q(".009"), Q(".21"), Q(".79")
    check(0 < F < lo and (lo-F)*neg > B-lo, "negative coefficient")
    check(lo+(k-neg)/5 > B+F*neg, "negative coefficient contradiction")
    check(B+x == Q(".8767") and 0 < left < right < 1, "normalization")
    check(lo+(k-left)/5 > B+x and lo+(right-1+k)/5 > B+x,
          "ratio cutoffs")
    check(B*right+x < lo, "first coefficient dominates")
    unit, bound = Q(".948"), Q(".8341")
    check(1-left+left**2 == bound == 1-right+right**2, "endpoint norms")
    check(unit > 0 and unit**2*bound < q2, "first component")
    check(a0**2 > Q(1, 2) and b0 > Q(1, 2), "orientation")
    cosine = Q(".91")
    check(Q(1, 2) < cosine**2 < 1 and 4*cosine**2*(1-cosine**2) < a0**2,
          "cosine cutoff")
    check(left*(unit-cosine-x) > B-lo > 0, "endpoint contradiction")

    # Section 4. The remaining square has exactly 0, 1 or 2 J marks.
    check(FJ > f, "FJ gain")
    totals = [3*FF+(6-w)*FJ+w*f+e for w,e in enumerate((0, j, JJ))]
    check(totals == [Q("12.77853"), Q("12.71670"), Q("12.69632")], "three totals")
    check(min(totals) == totals[2], "least total length")
    check(2+B-Y == Q("1.933"), "cut offset")
    check(6+3*(2+B-Y)/lo < Q("12.696112") < min(totals), "capacity")
    check(2*(2+B) == Q("5.744"), "side length")
    interval("lower", 2, Q("5.744"), "5.31629994622521", "5.31629994622522")
    interval("gain over previous ten", 0, Q("5.744")-Q("5.74"),
             ".00230940107675", ".00230940107676")
    interval("gap to construction", 0, 6-Q("5.744"),
             ".14780166891254", ".14780166891255")
    print("All rational comparisons in the corner argument passed.")


if __name__ == "__main__":
    main()
