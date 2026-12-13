# A triangular lattice lower bound and the exact 56-square minimum

**Theorem.** Let $m\ge2$ be an integer. If an equilateral triangle of side $L$
contains more than $m(m-1)/2$ closed squares of side $a>0$ with pairwise disjoint
interiors, then

$$
L\ \ge\ a\left(m+\frac{2}{\sqrt3}\right).
$$

Each square may have its own center and orientation. Boundary contacts are allowed.
This gives $11+2/\sqrt3$ for 56 unit squares, $12+2/\sqrt3$ for 67, and a
bound for **every** $m\ge2$.

**Exact value at 56.** The [56-square witness](../n56.json) attains this
lower bound. For every $a>0$ the minimum is $a(11+2/\sqrt3)$. The
[Lean statement](ExactWitness.lean) includes both `EquiGrid.packing_iff`
and `EquiGrid.minimum`, using the same model for the lower and upper
bounds. For $m=12$ and above this argument only gives lower bounds.
The separate [Python witness check](../verify_lattice.py) is independent
of the Lean proofs.

The proof here works directly at all mesh sizes. Its Lean imports contain
no earlier finite covering certificate. The geometric argument below includes
the small cases $m=2,3$.

## Related lemmas

Erich Friedman, [*Packing Unit Squares in Squares: A Survey and New Results*](https://erich-friedman.github.io/papers/squares/squares.html#technicallemmas),
*The Electronic Journal of Combinatorics*, Dynamic Survey DS7 (2009),
§4, Lemma 3 gives the three-point assertion in §2 below. For the part of
§3 between consecutive points, Lemma 2 applies with $x=1$ and
$y=d=(1+\sqrt3)/3$, since $1+2d<2\sqrt2$. After translating the left
point to horizontal coordinate 1, the square is in the first quadrant
because its center has horizontal coordinate at least 1 and its half-width
is at most $\sqrt2/2$.

We give self-contained proofs of these cases. The endpoint argument in §3,
the $60^\circ$ corner argument in §4 and the assembly of the triangular
lattice bound are given separately here. The Lean formalization checks the
whole argument. We make no priority claim.

## Checking the proof

Use Lean 4.29.0-rc8, the Mathlib revision in `lake-manifest.json` and
Python 3.10 or later. In this directory, with the pinned dependencies already
built, run

```sh
python3 -IB verify.py
```

From an empty Lake package cache, `lake exe cache get` can fetch the
dependencies first. To use an existing build of those same dependencies,
supply `--packages /path/to/.lake/packages`. The optional `--lean` argument
takes the pinned Lean executable. The verifier itself runs offline.
The default command builds all 17 modules in a fresh temporary directory.
It checks the text of the main statements against
[expected/statement.txt](expected/statement.txt) and the text of their axiom
lists against [expected/axioms.txt](expected/axioms.txt), byte for byte.
It runs `#check` and `#print axioms` for every explicit theorem and replays
all local modules with LeanChecker. It allows only `propext`,
`Classical.choice` and `Quot.sound`. A successful run ends with `VERIFIED`.

For the general lower bound alone run

```sh
python3 -IB verify.py --lower-only
```

This checks the ten grid modules and [the three lower-bound statements](expected/lower/statement.txt)
against the corresponding [axiom lists](expected/lower/axioms.txt).
This shorter route needs neither the witness nor a generated file.
`lake build` also compiles these ten modules without the separate replay.

The full check uses the published JSON and the separate
[integer encoder](../../../tools/encode56.py) to reconstruct
`ExactEntries.lean` in temporary storage. The encoder is outside this
Lean bundle. No generated Lean source or binary is tracked in the bundle.
To substitute a separately supplied copy, pass
`--entries /path/to/ExactEntries.lean`. Either route requires a byte-for-byte
SHA-256 match with [generated.sha256](generated.sha256). The arithmetic
certificates are then proved inside Lean. No release download is required.

[GridBound.lean](GridBound.lean) contains `EquiGrid.lower_bound` and the
specializations `fifty_six` and `sixty_seven`. The triangle in
[GridSquare.lean](GridSquare.lean) has vertices $(0,0),(L,0),(L/2,\sqrt3 L/2)$.
A `Square` has a center and a unit vector $(c,s)$ along one edge. The other
direction is $(-s,c)$. The function `rotate x y θ` permits any real angle.
`Packing` requires containment of the entire closed squares and uses
`Disjoint` on their topological interiors.

## Lower bound proof

### 1. Points and scaling

Set

$$
q=\frac{\sqrt3}{2},\qquad d=\frac{1+2q}{3},\qquad n=m-2,
\qquad V=n+4qd=m+\frac{2}{\sqrt3}.
$$

In the equilateral triangle of side $V$, put points at

$$
M_{ij}=\left(2qd+i+\frac j2,\ d+qj\right),
\qquad i,j\ge0,\quad i+j\le n,\quad i,j\in\mathbb Z .
$$

Their distances to the left, bottom and right sides are respectively
$d+qi,d+qj,d+q(n-i-j)$. Thus the points form a triangular mesh of edge
length one in a triangle of side $n$. For $n=0$ this is a single point.
There are $1+2+\cdots+(n+1)=m(m-1)/2$ points.

We will show that every closed unit square in the large triangle contains
at least one mesh point. Suppose $L<aV$. Choose $r=\max(a/2,L/V)$, so
$0<r<a$. A square with unchanged center and direction but side $r$ lies
in the interior of the original square. The triangle of side $rV$ contains
all of them. After scaling by $1/r$ each smaller square contains a mesh
point. Scaling back, the original interiors must therefore contain
distinct members of the set $\{rM_{ij}\}$. This proves the theorem once
the covering assertion is established.

[GridPosition.lean](GridPosition.lean) performs the change of coordinates.
[GridBound.lean](GridBound.lean) indexes the point $(i,j)$ by its diagonal
$i+j+1$ and then by $j$, and counts these indices using the sum above.

### 2. A center inside the mesh triangle

Three points of pairwise distance at most one whose convex hull contains
the center of a unit square must include a point in the square. Indeed,
take coordinates along the square axes, with origin at its center.
For each axis the three projections span an interval of length at most one.
Choose its sign so that all three projections are at least $-1/2$.
If every point were outside the square, at each point one coordinate would
exceed $1/2$. The sum of coordinates would be strictly positive at all
three points and hence at the origin, a contradiction.

The mesh consists of unit equilateral triangles. More explicitly, write
the center as $(2qd+x+y/2,d+qy)$ and put $z=n-x-y$.
For $x,y,z\ge0$ take the integer parts of $x,y$.
If these already sum to $n$, the center itself is a mesh point.
Otherwise use the triangle below or above the unit cell diagonal,
according as the fractional parts sum to at most one or more than one.
This is the three-vertex argument also used in the right-isosceles
nine-square problem. See [GridMesh.lean](GridMesh.lean).

### 3. One side is closer than $d$

By symmetry let $y\le0$ and $x,z\ge0$. The center lies a distance
$\delta=-qy$ below the bottom row of mesh points.
Let $a_0,b_0$ be the absolute horizontal components of the two unit
square axes. The absolute vertical components are $b_0,a_0$.
We have $a_0^2+b_0^2=1$, and the vertical half-width
$h=(a_0+b_0)/2$ gives $\delta\le d-h$. In particular $\delta<1/2$.
Writing $t=a_0+b_0$ gives

$$
a_0+b_0-a_0b_0=t-\frac{t^2-1}{2}
\ \ge\ \sqrt2-\frac12\ >\ d,
\quad 1\le t\le\sqrt2 .
$$

If the vertical projection onto the row lies between consecutive points,
let $f,1-f$ be the two horizontal distances. The projection lies inside
the square. Both points cannot be outside on the same square axis.
They would have to lie beyond opposite ends of an interval of length one,
yet the points are only one unit apart. If they miss on different axes,
relabel the axes as necessary. The triangle inequality gives

$$
a_0 f+b_0\delta>\tfrac12,\qquad b_0(1-f)+a_0\delta>\tfrac12 .
$$

Multiply by $b_0,a_0$ and add. At least one multiplier is positive, so
$a_0b_0+\delta>h$, contradicting $a_0b_0+d\le 2h$.

If the projection lies beyond the left endpoint, then $x+y/2\le0$.
Since $x\ge0$, the horizontal distance to that endpoint is at most
$\delta/(2q)$. The endpoint lies within $\delta/q\le(d-1/2)/q<1/2$
of the center and hence inside the incircle. Use $z$ in place of $x$
at the right endpoint. This incircle argument requires the other two
wall distances to be at least $d$.

See [GridChord.lean](GridChord.lean) and [GridEdge.lean](GridEdge.lean).

### 4. Two sides are closer than $d$

By symmetry let $x,y\le0$. We show that the corner $M_{00}$ lies in
the square. Set $e=(1,0)$, $f=(1/2,q)$. The displacement from the
center to this corner is $-xe-yf$. Take an oriented square axis and
write $A,B$ for its projections onto $e,f$ and $C,D$ for the corresponding
projections of the other square axis. Then

$$
A^2+C^2=B^2+D^2=1,\qquad A^2-AB+B^2=q^2 .
$$

The half-widths perpendicular to the left and bottom sides are
$h_L=(|B|+|D|)/2$ and $h_B=(|A|+|C|)/2$. Containment implies
$-qx\le d-h_L$ and $-qy\le d-h_B$. Thus $0\le -x,-y<1/2$.

It suffices to prove $-Ax-By\le1/2$ for either square axis and either
choice of its sign. If $A\le0$ or $B\le0$, at most one summand is
positive and that summand is at most $1/2$. For $A,B\ge0$ it suffices
to show

$$
d(A+B)\ \le\ q/2+A h_L+B h_B. \tag{1}
$$

Put $R=A+B$. From $q|D|=|A-B/2|$ and $q|C|=|B-A/2|$ we obtain

$$
A h_L+B h_B\ge AB+q/2.
$$

The difference between the resulting right side of (1) and its left
side factors as

$$
q+AB-dR=\frac{(R-3/2)(R-2q+1/2)}3. \tag{2}
$$

When $2A\ge B$ and $2B\ge A$, the inequality
$(2A-B)(2B-A)\ge0$ yields $R\ge3/2$, so (2) is nonnegative.

Suppose instead that $2A\le B$. Then $R\le3/2$, and the absolute value
of $A-B/2$ gives the extra term $A|D|$ in the first estimate.
As $q|D|=B/2-A\le B/2$ and $B^2+D^2=1$, we have $|D|\le1/2$ and
$1-B=D^2/(1+B)\le |D|/2$. Consequently

$$
3/2-R=3(1-B)/2+q|D|\le 2|D| .
$$

Only the case $R>2q-1/2$ can make (2) negative. Here
$A\ge R-1>2q-3/2$ and
$2(R-2q+1/2)\le 2(2-2q)<3A$.
The additional $A|D|$ compensates for the entire possible deficit.
Interchange $A,B$ for $2B\le A$. This proves (1) and finishes the corner case.

See [GridApex.lean](GridApex.lean) and [GridVertex.lean](GridVertex.lean).
[GridBase.lean](GridBase.lean) and [GridCover.lean](GridCover.lean) handle
the cyclic relabeling of the three walls and combine the cases.

## Upper bound proof at 56

For a single square, write its center as $(X,Y)/N$ and its orientation
as $(c,s)/N$, where $N$ is a positive integer, $X,Y$ lie in
$\mathbb Z[\sqrt3]$, and $c,s$ are integers. All 56 squares in the
witness admit this form. [ExactRoot.lean](ExactRoot.lean) proves that
a comparison of integers, with squaring only after splitting by signs,
decides the ordering of $u+v\sqrt3$ and zero.

For an axis $(A,B)$ define

$$
F(A,B)=2(AX+BY)+|Ac+Bs|+|Bc-As|.
$$

Then $F(A,B)/(2N)$ is an upper bound on the projection of the entire
closed square onto $(A,B)$. This follows by writing a point in the
square using its two local coordinates in $[-1/2,1/2]$ and taking
absolute values in the two resulting terms. [ExactSupport.lean](ExactSupport.lean)
proves that bound. The tests in [ExactData.lean](ExactData.lean) require
$c^2+s^2=N^2$ and check the three walls by taking $(A,B)$ equal to
$(0,-1)$, $(-\sqrt3,1)$ and $(\sqrt3,1)$, respectively. The first two
upper bounds must be at most zero, the last at most $11\sqrt3+2$.

For each unordered pair $P,Q$ we verify one nonzero signed direction
$(A,B)$ satisfying

$$
N_Q F_P(A,B)+N_P F_Q(-A,-B)\le0 .
$$

This places $P$ and $Q$ on opposite sides of the same line.
A point in the interior of $P$ can be moved a sufficiently small
positive distance along $(A,B)$ while remaining in $P$. Thus an
interior point of $P$ cannot also be in $Q$, even when the comparison
is an equality. [ExactSeparation.lean](ExactSeparation.lean) proves
this and assembles a finite packing from checked rows.

In row $i$ the low to high octal digits of an integer specify signed
axes for all later entries, in order. The eight choices are the two
edge directions of either square, with both signs available.
The choice only suggests which inequality to prove. All 56 membership
and orientation tests and all 1,540 distinct pairs are checked with
`decide +kernel`. Finally [ExactScale.lean](ExactScale.lean) and
[ExactWitness.lean](ExactWitness.lean) scale the construction and combine
it with the general lower bound.
