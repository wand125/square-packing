"""Check the comparisons in CORNER-AREA.md by squaring positive numbers."""
from fractions import Fraction as F
from pathlib import Path


def greater(a, b):
    """Test a > b/sqrt(3) for nonnegative rationals a and b."""
    if a < 0 or b < 0:
        raise ValueError("expected nonnegative arguments")
    return 3 * a * a > b * b


def compare(m, tips):
    # squared lattice bound minus squared area bound, with or without tips
    n = m * (m - 1) // 2 + 1
    a = m*m + F(4, 3) - int(tips)
    b = 4*(n-m)
    if 3*a*a == b*b:
        raise ValueError("unexpected tie")
    return greater(a, b)


def check_decimals(m, n, cells):
    # the three squared lengths have the form a + b/sqrt(3)
    squared = [(m*m + F(4, 3), 4*m), (0, 4*n), (1, 4*n)]
    half_unit = F(1, 2_000_000)
    for cell, (a, b) in zip(cells, squared):
        v = F(cell)
        low, high = (v-half_unit)**2-a, (v+half_unit)**2-a
        if not (3*low*low < b*b < 3*high*high and low > 0):
            raise ValueError("incorrect rounding: " + cell)


def main():
    table = (Path(__file__).resolve().parent.parent / "CORNER-AREA.md").read_text()
    for m in range(11, 24):
        if compare(m, False) != (m <= 22) or compare(m, True) != (m <= 21):
            raise ValueError("comparison failed at m=" + str(m))
        if m >= 22:
            n = m * (m-1) // 2 + 1
            row, = (r for r in table.splitlines() if r.startswith(f"| {m} | {n} |"))
            cells = [c.strip() for c in row.strip("|").split("|")]
            if len(cells) != 5:
                raise ValueError("unexpected column count")
            check_decimals(m, n, cells[2:])
    print("OK: m = 11 to 23, all area comparisons and the two rounded rows")


if __name__ == "__main__":
    main()
