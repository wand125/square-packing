# Five or six unit squares in an equilateral triangle

**Theorem.** Five squares of common side $a>0$ fit in an equilateral
triangle of side $L$ if and only if

$$
L\ge a(2+4/\sqrt3).
$$

The same threshold holds for six squares. Positions and orientations
are arbitrary. We require the closed squares to lie in the closed
triangle and their interiors to be pairwise disjoint.

[Hexagon lemma](HEX.md) · [The corner inequalities](FIVE-ANGLES.md) · [Nine squares](NINE.md)

## 1. Attainment and normalization

By scaling take $a=1$. Write $q=\sqrt3/2$ and $H=qL$. For a triangle
with vertices $(0,0),(L,0),(L/2,H)$ the signed distances to the bottom,
left and right sides are

$$
 D_x(u,v)=v,\quad D_y(u,v)=qu-v/2,\quad D_z(u,v)=q(L-u)-v/2 .
$$

At $L=2+4/\sqrt3$ take the rectangle

$$
 [1/\sqrt3,2+1/\sqrt3]\times[0,1]
$$

and split it into two unit squares. Rotate this row about the triangle's
centroid by $120^\circ$ and $240^\circ$ to get the other two rows.
The original row has $D_x\in[0,1]$, $D_y\ge0$ and $D_z\ge1$. Every
interior point of the row along the right side has $D_z<1$. Cyclic
permutation gives disjoint interiors for all three pairs. Remove
one square to obtain a packing of five. Alternatively, centre rows of
three and two on the symmetry axis at heights $[0,1]$ and $[1,2]$.
The widths available at their top edges are respectively $2+2/\sqrt3$
and $2$. Both arrangements are in [Erich Friedman's 1997 entries](https://github.com/erich-friedman/erich-friedman.github.io/blob/e100022da9a15d214af2315e771b94e59c8fd6af/packing/squintri/index.html#L21-L31).
A larger triangle still contains the same packing.

Suppose now that five squares fit with

$$
 H<2+2q \tag{1}
$$

We may assume $H\ge7/2$. Otherwise move the right wall outwards to
raise the height to $7/2$, keeping the other two walls fixed. This
preserves (1). All clearances below refer to the resulting triangle.

## 2. The only two possible counts

For each square $P$ write $X,Y,Z$ for the respective minima of
$D_x,D_y,D_z$. The minima need not occur at the same point. Write
$1+q+e$ for the sum of the square's half-widths in the three normal
directions. Choose a unit edge $(c,t)=(\cos\varphi,\sin\varphi)$
in the first quadrant. For direction $(u,v)$ the half-width is
$(|cu+tv|+|cv-tu|)/2$. Substitution gives

| Orientation | Sum of half-widths |
|---|---|
| $0^\circ$ to $30^\circ$ | $(1+q)c+t/2$ |
| $30^\circ$ to $60^\circ$ | $(q+1/2)(c+t)$ |
| $60^\circ$ to $90^\circ$ | $(1+q)t+c/2$ |

Each expression is positive and concave on its arc with endpoint
values $1+q$. Each coefficient vector has length $\sqrt{2+2q}<39/20$.
Thus $0\le e\le39/20-(1+q)$. The sum of the centre distances is $H$,
so

$$
 X,Y,Z\ge0,\qquad X+Y+Z+e=H-(1+q)<1+q \tag{2}
$$

For two squares with disjoint interiors the [hexagon lemma](HEX.md)
gives, for any two of the three clearances,

$$
 \max\{|\Delta X|,|\Delta Y|,|\Delta X+\Delta Y|\}\ge q . \tag{3}
$$

In particular at least one of $|\Delta X|,|\Delta Y|,|\Delta Z|$ is
at least $q$. Otherwise, two differences with opposite signs or one
zero would contradict (3). With all signs equal, summing the three
instances of (3) gives $|\Delta X+\Delta Y+\Delta Z|\ge3q/2$, impossible
by (2) and the bound on the variation of $e$.

Call a square with $X\ge1$ an outer square $O_x$. By (2) it has
$Y+Z<q$. Two such squares would violate (3) for $Y,Z$. Likewise
there is at most one $O_y$ and one $O_z$. The three classes are
disjoint by (2). Call the remaining squares inner squares, so all
their clearances are less than 1.

Put $\delta=1-q$. A clearance is small if it is less than $\delta$.
For every square $X+Y+Z\ge7/2-39/20>3/2>1+2\delta$.

1. An inner square has at most one small clearance, by this last bound.
2. Two inner squares need a difference of at least $q$ in absolute
   value, so one of them has a small clearance. They cannot both have
   a small clearance from the same wall. Indeed, the two other
   clearances would then lie in $[\delta,1)$ for both squares, making
   all differences smaller than $q$ in absolute value.
3. If there are at least three inner squares, each has a small
   clearance. Otherwise take one without any and compare it with two
   others. Those two must have small clearances from different walls.
   The square without a small clearance must have clearance at least
   $q$ from both these walls. Its remaining clearance is less than
   $1+q-2q=\delta$, a contradiction.

Thus either three outer and two inner squares occur, or two outer and
three inner squares occur. In the latter case the three inner squares
have small clearances from three different walls.

## 3. A mark that obstructs separation

Use the wall coordinates $(u,v)=(D_y,D_x)$ at the left end of the base.
The mark $M=(1,1)$ has ordinary coordinates $(\sqrt3,1)$. Write
$S_{xy}(P)$ for the following property of the actual square $P$.

$$
 A<0,\ B\ge0\quad\Longrightarrow\quad
 \max_{(u,v)\in P}(Au+Bv)>A+B . \tag{4}
$$

It suffices that $P$ reach the region $u<1,\ v\ge1$. At $A=0,\ B\ge0$
the weak inequality always holds, since the width in direction $v$
is at least 1. Use other subscripts for other ordered pairs of walls.

If $S_{xy}(P)$ and $S_{yx}(Q)$ both hold, no direction with $A<0$
and $B\ge0$ separates $P$ from $Q$ in that order. Indeed, applying
$(-B,-A)$ to $Q$ in exchanged coordinates shows that its minimum
of $Au+Bv$ is at most $A+B$, strictly below the maximum for $P$.

**Corner lemma.** Under (1), for an inner square $P$,

* the presence of $O_y$ and $O_z$ implies $S_{xy}(P)$,
* the presence of $O_y$ implies at least one of $S_{xy}(P),S_{xz}(P)$.

Here is the geometric step. When $0^\circ\le\varphi\le60^\circ$, the
[vertex formulas](HEX.md) give an edge with endpoints

$$
 F=(Y,X+c),\qquad G=(Y+d,X+c+t),\qquad d=qc-t/2 .
$$

If $X+c\ge1$, use $F$ directly. Otherwise $t>0$ and it suffices that

$$
 (1-c-X)d<(1-Y)t \tag{5}
$$

Indeed, $X+c+t\ge1$, so the edge meets $v=1$ at
$u=Y+d(1-c-X)/t<1$. For $\varphi\ge60^\circ$ the leftmost vertex has
coordinates $(Y,X+c+t)$ and already suffices. [The corner inequalities](FIVE-ANGLES.md)
prove (5) where necessary. They use only $O_y$ for $\varphi\ge30^\circ$.
For smaller angles, reflection interchanges $y,z$ and gives a new
orientation $90^\circ-\varphi>60^\circ$. This proves the second
assertion even when $O_z$ is missing.

## 4. Three outer squares

With all three outer squares present, (4) holds for either inner square
and every ordered pair of walls. Consider any proposed separating
projection $A D_y+B D_x$, omitting an additive constant. We may reverse
the axis and interchange the two squares, and exchange the wall names,
so that $A>0$.

* If $B\le0$, reverse the axis and the squares to get the forbidden signs.
* If $B\ge A$, substitute $D_y=H-D_x-D_z$. The projection becomes
  $-A D_z+(B-A)D_x$ up to a constant, with the forbidden signs.
* If $0<B<A$, exchange $D_x,D_y$ and use the preceding case.

All directions are excluded. Disjoint interiors would give a separating
direction by the polygon argument in [the hexagon lemma](HEX.md).

## 5. Two outer squares

**Pair test.** Suppose two inner squares have $X_P<\delta$ and
$Y_Q<\delta$, and

$$
 |(X_P+Y_P)-(X_Q+Y_Q)|<q-1/2 \tag{6}
$$

Then $S_{xy}(P)$ and $S_{yx}(Q)$ cannot both hold.

To see this, take a separating projection $A D_y+B D_x$ pointing from
$P$ to $Q$. The signs $A<0\le B$ are excluded by (4). If $A\ge0>B$,
then $Y_Q-Y_P<\delta$ and $X_Q-X_P>-\delta$. The projection change
due to the clearances is strictly less than $\delta(A-B)$ and therefore
falls short of the required $q(A-B)$ from [§4 of the hexagon lemma](HEX.md).

In the same-sign cases we may reverse the axis and the square order and
exchange the wall names to obtain $A\ge B\ge0$. The following argument
uses only (6) and the inner-square conditions, both invariant under
these exchanges. In the reference positions the extrema satisfy

$$
 U_P\ge A+(2q-1)B,\qquad \ell_Q\le(q+1/2)B .
$$

For the first inequality apply (8) in [the corner inequalities](FIVE-ANGLES.md)
with $\lambda=B/A$. On $1/2\le\lambda\le1$ this uses
$q+\lambda-1-(2q-1)\lambda=(1-q)(2\lambda-1)\ge0$.
For the second, the vertex at $u=0$ has $v=c\le1$ or
$v=c+t\le q+1/2$ on the arc from $60^\circ$ to $90^\circ$.
Hence $U_P-\ell_Q\ge (A-B)+(q-1/2)B$. But the change due to
the clearances equals

$$
 (A-B)(Y_Q-Y_P)+B\{(X_Q+Y_Q)-(X_P+Y_P)\}.
$$

It is strictly smaller by $Y_Q-Y_P<1$ and (6). This proves the pair test.

**Application.** Name the walls so that $O_x,O_y$ are present and $O_z$
is missing. Let $P,Q,R$ have small clearances $X,Y,Z$ respectively.
Every inner square has $X+Z\ge q$, since otherwise it and $O_y$ would
both have $X+Z<q$, contradicting (3). Likewise $Y+Z\ge q$ by $O_x$.

Apply the pair test to $P,R$ at the $xz$ corner. Their two sums $X+Z$
are both in $[q,1+\delta)$, so their difference in absolute value is less
than $1+\delta-q<q-1/2$. The presence of $O_x,O_y$ gives $S_{zx}(R)$.
The test rules out $S_{xz}(P)$. The second assertion of the corner
lemma now forces $S_{xy}(P)$. Applying the same argument to $Q,R$ at
the $yz$ corner forces $S_{yx}(Q)$.

For $P,Q$ we have $2q-1<Z_P,Z_Q<1$, using $X_P<\delta$ and
$Y_Q<\delta$ in the bounds on $X+Z$ and $Y+Z$. By (2),

$$
 |(X_P+Y_P)-(X_Q+Y_Q)|
 <1-(2q-1)+\{39/20-(1+q)\}<q-1/2 .
$$

Thus (6) also holds for $P,Q$. The pair test gives a contradiction.
Both counts have been excluded, proving $H\ge2+2q$. The construction
in §1 attains the bound even for six squares. Scaling back proves
the theorem.
