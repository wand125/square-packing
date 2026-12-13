# Geometric proofs for squares in an equilateral triangle

Each square may move and rotate independently. Closed squares must lie
inside the closed triangle and their interiors must be pairwise disjoint.
The lengths below are for unit squares. For a common positive side length
multiply every bound by that length.

| Number | Result for the side of the triangle | Proof |
|---:|---|---|
| 5 | minimum $2+4/\sqrt3$ | [Five squares](FIVE.md) |
| 6 | minimum $2+4/\sqrt3$ | [Consequence of five](FIVE.md) and [earlier record](../n6/PROOF.md) |
| 9 | minimum $3+4/\sqrt3$ | [Nine squares](NINE.md) |
| 10 | lower bound $2+5.744/\sqrt3$, upper bound $2+2\sqrt3$ | [Three cuts](TEN.md) and [the corners](TEN-CORNERS.md) |

For diagrams and a shorter account, see the
[English and Japanese supplement](https://wand125.github.io/square-packing/lean-proofs.html#tn5).

## Reading order

1. The [hexagon lemma](HEX.md) gives separation inequalities for two
   squares in terms of their distances from two walls.
2. The [five-square proof](FIVE.md) counts the squares near the corners.
   The [corner estimates](FIVE-ANGLES.md) cover each angular range.
   Taking any five of six gives the same lower bound for six.
3. [Nine squares](NINE.md) uses the five-square bound at each side.
   The [projection estimates](ANGLES.md) give the two local inequalities
   used in its last step.
4. [Three cuts for ten squares](TEN.md) uses the bounds for five and seven.
   The [geometric proof for every lattice size](../series11-23/lean/README.md)
   gives the seven-square bound at $m=4$. Nine squares provide a comparison only.
5. [The three corners](TEN-CORNERS.md) uses the same cuts and the separation
   inequalities to raise $2+5.74/\sqrt3$ to $2+5.744/\sqrt3$. The optimum
   at ten remains undetermined by these arguments.

The proofs use exact inequalities on whole angle ranges. They do not
require a search over positions or orientations or the older five-square
table of 22,528 cases. The constructions and their sources are described
in the proofs. No priority or uniqueness claim is intended.

## Checking the arithmetic

From this directory with Python 3.10 or later, run

~~~sh
python3 -IB check.py
python3 -IB check_ten.py
python3 -IB check_corners.py
~~~

All three scripts use only the standard library. The [first](check.py)
checks the explicit two-row packing for five and the windmills for six
and nine using arithmetic in $\mathbb Q(\sqrt3)$. It checks all 80
vertices and all 61 pairs, selected signs in the corner estimates
and the two final polynomial expansions in the projection estimates.
For ten squares it also checks the four-plus-six construction separately
(40 vertices, 45 pairs).
The [second](check_ten.py) checks the original three-cut estimates.
The [third](check_corners.py) checks the additional constants in the corner proof.
The arguments for arbitrary configurations are in the linked proofs.
These checks do not run Lean.
