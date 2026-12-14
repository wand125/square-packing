"""Reproduce the pointwise comparisons with Evan Daniel's published formulas."""
import csv
import sys
from math import isqrt
from check import row, check_row, need
from rules import candidates, recipe


def deficit(k):
    """Admissible C from the two upper bounds on c*(k)."""
    need(k >= 7, 'reference range')
    hi = 4*(1+isqrt(2*k-8))
    if k < 300_000:
        return hi

    def fits(c):
        # For x = k^(1/5), compare 189 x^2 + 357 x + 1220 with 10 c.
        # This is x <= (sqrt(p) - a)/378. Raise to the fifth power,
        # collect the coefficient of sqrt(p), then square once.
        if c < 122:
            return False
        a = 357
        p = a*a + 756*(10*c-1220)
        left = p*p + 10*a*a*p + 5*a**4
        right = 378**5*k + 5*a*p*p + 10*a**3*p + a**5
        return p*left**2 >= right**2

    if not fits(hi):
        return hi
    lo = 0
    while lo+1 < hi:
        mid = (hi+lo)//2
        if fits(mid):
            hi = mid
        else:
            lo = mid
    return hi


def point(k):
    # Use the input K itself. This choice may beat the constant C of the
    # covering interval. It has no role in verifying the complete cover.
    options = []
    for i in candidates((k-1).bit_length()):
        try:
            r = row(k, k, i, recipe(k, i))
        except ValueError:
            continue
        options.append(r)
    r = min(options, key=lambda u: u[2])
    check_row(r)
    d, c = deficit(k), r[2]
    return k, r[3], c, k*k-c, d, d-c


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('K','profile','C','N','C_D','gain_over_formula'))
    for power in (11,12,14,16,20,24):
        writer.writerow(point(10**power))
