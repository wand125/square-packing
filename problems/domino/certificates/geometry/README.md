# Nine squares in a domino and exact widths in rectangles

[Interactive packing and proof](https://wand125.github.io/square-packing/domino.html#dn9) · [All-count formula](https://wand125.github.io/square-packing/domino.html#width) · [Equality](https://wand125.github.io/square-packing/domino.html#equality) · [Related values](https://wand125.github.io/square-packing/domino.html#related) · [Lean verification](../../lean/README.md)

A domino is a $2L\times L$ rectangle. Write $D(n)$ for the least $L$ that
holds $n$ unit squares. Each closed square may move and rotate freely.
Boundary contacts are allowed and interiors must be pairwise disjoint.

## Nine squares

**$D(9)=2+\sqrt2/3\approx2.47140452$.** Put four squares along the floor
and four along the ceiling, leaving a gap of width $2\sqrt2/3$ between
two blocks of columns. Turn the ninth square by $45^\circ$ and place it
halfway between the two walls at the centre of the gap. This attains
the [known upper bound](REFERENCES.md) due to Evert Stenlund.

For the matching lower bound, follow Sections 1, 2 and 4 of the
[geometric proof](PROOF.md) with $m=4$ and $H=2+\sqrt2/3$. The lengths
of chords on two lines force four squares by each wall and a single
square between those rows. Add inequalities on separating lines from
both ends of a row. The corrections for the intermediate lines cancel.
The width must be at least $6+\sqrt2-H=2H$. A smaller domino would still
be too narrow after raising its ceiling to $H$.

## Any number of squares at fixed height

For $2\le H\le4-\sqrt2$, the [same proof](PROOF.md) gives the least width
of a rectangle of height $H$. Either dimension may be the longer one.

| Count | Minimum width |
|---|---|
| $1$ | $1$ |
| $3$ | $2$ |
| $2m,\ m\ge1$ | $m$ |
| $2m+1,\ m\ge2$ | $\min(m+1,m+2+\sqrt2-H)$ |

For $2m+1$ squares with $m\ge2$ and $1+\sqrt2<H\le4-\sqrt2$,
Section 5 describes **all** optimal packings up to relabelling. Choose
the gap after column $k$, with $1\le k<m$. Set $g=2+\sqrt2-H$.
The tilted square is centred at $(k+g/2,H/2)$ and the $m$ upright
columns fill the rest of the width. The two columns next to the gap
meet both horizontal walls. In each other column the offsets $a,b$
from the floor and ceiling may be chosen independently of the other
columns, subject to $a,b\ge0$ and $a+b\le H-2$. These conditions suffice.

For nine squares in a minimal domino, $k=1,2,3$. Up to reflection there
are two gap positions. In each case two columns allow vertical motion.
The [formal classification](../../lean/equality/EqClass.lean) includes
this case and extends to $5\sqrt2/2-1$. The [formal minimum-width
theorem](../../lean/width/DomAll.lean) extends to $4-\sqrt2$.

The [staggered-row proof](STAGGER.md) gives a second rectangle bound.
For integers $m\ge2$ and $k\ge1$, if $W<m$ and
$H\le 2\sqrt2-1+(k-1)\sqrt3/2$, at most $km-\lceil k/2\rceil$
squares fit. The special case $k=2$ extends the even-count formula up
to $2\sqrt2-1+\sqrt3/2$. The [earlier rectangle archive](../../../rectangles/)
contains constructions with their own certificates.

## The 27 short sides

| $n$ | $D(n)$ | $n$ | $D(n)$ |
|---|---|---|---|
| 1, 2 | 1 | 16–18 | 3 |
| 3 | $3/2$ | 20, 21 | $7/2$ |
| 4 | $v$ | 31, 32 | 4 |
| 5–8 | 2 | 48–50 | 5 |
| 9 | $2+\sqrt2/3$ | 70–72 | 6 |
| 10 | $5/2$ | 95–98 | 7 |

Here $v\approx1.930283306714$ is the largest real root of
$5v^3+8v^2-32v-4=0$. See the [seven-point certificate](../n4/PROOF.md)
and [another proof for four](FOUR.md), which uses Evan Daniel's
rectangle theorem. The [staggered-row package](STAGGER.md) covers the
25 counts besides four and nine, including the elementary cases.
There are two proofs for ten squares. The [comparisons](REFERENCES.md)
identify earlier results and the parts of the argument they supply.
This list makes no claim of priority or completeness.

## Reproduce the formal results

See the [toolchain, dependencies and check procedure](../../lean/README.md).
With these installed, run the following from the repository root.

~~~sh
cd problems/domino/lean
lake exe cache get
python3 -IB verify.py
~~~

The four builds run separately. Each checks the source digests,
declarations, expected statements, axioms and proof replay. Individual
commands can also select a single package.

| Package | Principal statements |
|---|---|
| [width](../../lean/width/expected/statement.txt) | All counts at fixed height, nine and ten in a domino |
| [equality](../../lean/equality/expected/statement.txt) | Complete classification on $1+\sqrt2<H\le5\sqrt2/2-1$, including nine |
| [four](../../lean/four/expected/statement.txt) | Root, lower bound and construction for four |
| [stagger](../../lean/stagger/expected/statement.txt) | Staggered grid, sharp widths and 25 domino cases |

The [index](../../../../INDEX.json) retains the original four-square
entry. The other 26 short sides have one entry each. The general
[width](../../../rectangles/width.ASSET.json),
[equality](../../../rectangles/equality.ASSET.json) and
[staggered-grid](../../../rectangles/stagger.ASSET.json) records are
under rectangles.
