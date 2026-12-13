# Geometric proofs for squares in a right isosceles triangle

Use the length of a leg, one of the two equal sides. The squares are
closed, individually translatable and rotatable, with disjoint interiors.
Boundary contact is allowed. Scale the following values by the common
side length if it differs from 1.

| Number | Minimum leg | Construction | Proof |
|---:|---|---|---|
| 5 | $4$ | Rows of 3 and 2 along a leg | [Seven points and a separating line](FIVE.md) |
| 9 | $7/\sqrt2$ | Rows of 5, 3 and 1 along the hypotenuse | [Eight points](NINE.md) |

The five-square proof derives the covering property for the points of
the earlier six-square certificate. The nine-square proof is independent
of that argument. Both cover all positions and orientations. See the
[illustrated supplement](https://wand125.github.io/square-packing/lean-proofs.html#sqt9)
in English and Japanese. The constructions appear in
[Erich Friedman's table](https://erich-friedman.github.io/packing/squintan/),
which credits him with both arrangements in March 2005.

The [reference note on 7, 8, 12 and 16](RIGHT-TRIANGLE-TRANSFERS.md)
derives consequences of existing square and triangle bounds. It
distinguishes the numerical inputs by their verification status.
It gives no claim of optimality for those four cases.

## Checking the arithmetic

From this directory with Python 3.10 or later, run

~~~sh
python3 -IB check.py
~~~

The [script](check.py) uses only the standard library. It verifies
the two constructions, including all 56 vertices and 46 pairs, and
compares the seven points with the [six-square data](../n6/n6_cert.json).
It also checks selected polynomial identities and rational estimates.
The arguments for all positions and angles are in the two proofs.
The script does not run Lean or replay the earlier certificates.
