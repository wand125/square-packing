# A six-point test for the lattice lower bounds

Let $s_\triangle(n)$ denote the smallest side of an equilateral triangle
containing $n$ closed unit squares. Each square can rotate and translate
independently. Boundaries may touch and interiors must be pairwise disjoint.

For integers $m\ge4$, put $n_m=m(m-1)/2+1$ and $V_m=m+2/\sqrt3$.
Then $s_\triangle(n_m)\ge V_m$. A single test with six points suffices
for every such $m$. The exact coordinates in [n56.json](n56.json)
give the matching upper bound for $m=11$, so

$$
s_\triangle(56)=11+2/\sqrt3.
$$

The [earlier series note](../../SERIES.md) describes the lattice and the
smaller cases. The separate [four-square result](../n4/PROOF.md)
covers $m=3$. The proof below makes no claim that the bound is attained
for $m\ge12$.

An [independent geometric argument and Lean project](lean/README.md)
establish the lower bound for all integers $m\ge 2$ without using any
subdivision check. At 56, [the Lean proof](lean/ExactWitness.lean) also checks
the construction and gives the exact minimum for every common square side
$a>0$. The [six main statements](lean/expected/statement.txt) include
both directions of the packing criterion and the least attainable side.
The short Python verification below is a separate route.

## Short replay

From `problems/triangle/` in the repository, with Python 3.10 or later,
run

```sh
python3 -IB certificates/series11-23/verify_lattice.py --seed
```

This uses the standard library and the existing [subdivision checker](../../checker/README.md).
No data downloads are needed. The script does the following.

1. Regenerate the 13 lattice inputs for $11\le m\le23$, compare their
   SHA-256 hashes with [receipts.json](receipts.json), and check that each
   translated six-point set used below is a subset of the larger lattice.
2. Check the 56 unit squares with exact arithmetic in $\mathbb Q(\sqrt3)$.
   This includes all 224 vertices and all 1,540 pairs.
3. With `--seed`, regenerate the six-point input at $m=4$, check its
   SHA-256 hash against the [earlier record](../n7/check_record.json)
   and run `checker/check.py` on it. The final line should report a
   successful six-point check and zero uncertified regions.

Omitting `--seed` skips step 3 except for checking the input hash.
The geometric reduction below is a written proof. The script checks
its six-point premise and the finite data listed above. It does not
rerun the 13 original subdivision jobs or the two angular sweeps.

## From six points to the general lower bound

Write $q=\sqrt3/2$ and $d=(1+\sqrt3)/3$. Let $T_m$ have vertices
$(0,0),(V_m,0),(V_m/2,1+mq)$. For a point $(x,y)$ write

$$
D_1=y,\qquad D_2=qx-y/2,\qquad D_3=q(V_m-x)-y/2.
$$

These are the signed distances from the three side lines, positive
in the interior. Their sum is the altitude $1+mq$. The triangle is
given by $D_i\ge0$. The set $\Lambda_m$ consists of points with

$$
(D_1,D_2,D_3)=(d+qr,d+qu,d+qv),\qquad r,u,v\in\mathbb Z_{\ge0},\quad
r+u+v=m-2 .
$$

The relation $3d=1+2q$ makes these three distances consistent.
Each triple gives exactly one point, with coordinates

$$
x=1+1/\sqrt3+r/2+u,\qquad y=d+qr .
$$

There are $m(m-1)/2$ such triples.

**Six-point lemma.** Every closed unit square contained in $T_4$
contains a point of $\Lambda_4$.

This is exactly the capture statement in the
[seven-square proof](../n7/PROOF.md). The three rows have 3, 2 and 1
points, all of weight 1. The checker includes all positions and angles.
Its input has SHA-256
`a43d8161b81a7150235910a4d4b97d3ff81fa0adc3871222cce4bf21c0a03ca0`.
There are no exclusions or other objects carrying weight.
The corresponding Lean data are in
[M4/Base.lean](../../../../lean/triangle/Sqtri/Data/M4/Base.lean).
See [M4/All.lean](../../../../lean/triangle/Sqtri/Data/M4/All.lean)
and `unavoidable_of_checks` in [Geom.lean](../../../../lean/triangle/Sqtri/Geom.lean)
for the checked trees and their implication for a closed square.
The seven-square minimum by itself would not imply the capture statement.

**Reduction.** Take a closed unit square $Q$ in $T_m$ and put
$a_i=\min_{P\in Q}D_i(P)$. These three minima need not occur at the
same point. Each is the centre distance minus the half-width along
the corresponding unit normal. The diagonal of the square is $\sqrt2$,
so each half-width is at most $\sqrt2/2$. Hence

$$
\sum_i a_i\ \ge\ 1+mq-3\sqrt2/2\ >\ (m-2)q .
$$

Here $1+2q>3\sqrt2/2$. In particular, using
$\lfloor t\rfloor>t-1$ and integrality,

$$
\sum_i \lfloor a_i/q\rfloor>m-5,\qquad
\sum_i \lfloor a_i/q\rfloor\ge m-4.
$$

Choose integers $0\le k_i\le\lfloor a_i/q\rfloor$ with sum $m-4$.
One can take as much as needed up to each capacity in turn. The
intersection of the half-planes $D_i\ge qk_i$ contains $Q$.
Relative to these new lines the signed distances are $D_i-qk_i$.
Their sum is $1+4q$, so the intersection is a translate of $T_4$.
Explicitly the translation vector from $T_4$ is
$(k_2+k_1/2,qk_1)$.

By the six-point lemma, $Q$ contains one of the six local points.
In the original coordinates its distance indices are
$(r+k_1,u+k_2,v+k_3)$ with $r+u+v=2$.
They sum to $m-2$, so this point belongs to $\Lambda_m$.

**Counting with contact allowed.** Suppose $n_m$ squares fit in a
triangle of side $L<V_m$. Scale the entire packing to $T_m$ by
$V_m/L>1$. The enlarged squares have disjoint interiors. In each
enlarged square take the concentric closed unit square of the same
orientation. It lies strictly inside its enlarged square. The new
closed squares are therefore disjoint even at their boundaries.
Each contains a lattice point, which would require $n_m$ distinct
points in a set of size $n_m-1$. This proves the lower bound.

## The 56-square construction

The certificate uses the repository's
[packing format](../../../../tools/packing_check/README.md).
A coordinate `[a,b]` denotes $a+b\sqrt3$ for rational $a,b$.
The base row contains eleven axis-parallel squares with left endpoints
at $1/\sqrt3+j$ for $j=0,\ldots,10$. The remaining squares are specified
by their vertices. The coordinates provide an attainment witness.
We make no claim of priority for the arrangement or uniqueness of an
optimal packing.

The checker tests unit lengths and orthogonality of adjacent edges,
opposite edge vectors summing to zero, containment in all three
half-planes, and a weakly separating edge line for each pair.
The following two independent repository programs also accept the
file. The second uses exact polygon clipping and requires SymPy and
mpmath. Run from `problems/triangle/`.

```sh
python3 -B ../../tools/packing_check/check_packing.py certificates/series11-23/n56.json
python3 -B ../../tools/packing_check/check_packing2.py certificates/series11-23/n56.json
```

## Direct checks made in October 2026

The retained direct computations covered these values.

| $m$ | $n_m$ | Subdivision | Independent angular sweep |
|---:|---:|:---:|:---:|
| 11 | 56 | verified | verified |
| 12 | 67 | verified | verified |
| 13 | 79 | verified | — |
| 14 | 92 | verified | — |
| 15 | 106 | verified | — |
| 16 | 121 | verified | — |
| 17 | 137 | verified | — |
| 18 | 154 | verified | — |
| 19 | 172 | verified | — |
| 20 | 191 | verified | — |
| 21 | 211 | verified | — |
| 22 | 232 | verified | — |
| 23 | 254 | verified | — |

[receipts.json](receipts.json) records the certificate hash and selected
counts for each completed check. A hash verifies the identity of an
input. The mathematical basis for the short replay is the six-point
lemma and the reduction above. No direct verification is reported for
$m=24$.

For an optional reproduction of the original direct computations, use
[the pinned checker sources](https://github.com/wand125/square-packing/tree/7400660ddf40dda7b349b4910534015654e581ee/problems/triangle).
The six file hashes in `receipts.json` refer to paths relative to that
revision's `problems/triangle/`. The first checker has since changed.
The large direct computations can take hours. For example, in that
revision's `problems/triangle/` directory, with a fresh output path, use

```sh
m=11
n=$((m*(m-1)/2+1))
python3 -B tools/make_lattice_cert.py "$m" "cert_m$m.json"
python3 -B checker/check.py "cert_m$m.json" --n "$n" --max-depth 60 --jobs 1
```

The same commands with $m=12,\ldots,23$ cover the other subdivision
inputs. Compare the input SHA-256 and the final verdict. The independent
[angular sweep](https://github.com/wand125/square-packing/tree/7400660ddf40dda7b349b4910534015654e581ee/problems/triangle/checker2)
uses SymPy and gmpy2. For $m=11,12$ the corresponding command is

```sh
PYTHONINTMAXSTRDIGITS=100000 python3 -B checker2/sweep.py "cert_m$m.json" --n "$n" --jobs 1 --out "sweep_m$m.json"
```

The larger integer conversion limit accommodates the large exact
coefficients in the second computation. Job counts affect timings.
Only the $m=4$ capture check and the upper-bound checks are required
for the short route to the result for 56 squares.
