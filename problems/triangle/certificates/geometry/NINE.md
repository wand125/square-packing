# Nine squares in an equilateral triangle

**Theorem.** Nine closed squares of side $s>0$ fit inside an equilateral
triangle of side $L$ with pairwise disjoint interiors if and only if

$$
L\ge s(3+4/\sqrt3).
$$

The centres and angles are independent. The proof allows contact along
edges and at vertices. The lower bound uses the [five-square theorem](FIVE.md),
the [two-wall separation inequalities](HEX.md) and the
[projection estimates for nine squares](ANGLES.md).

## 1. Attainment

Divide all lengths by $s$. Use the vertices $(0,0),(L,0),(L/2,H)$, where
$q=\sqrt3/2$ and $H=qL$. For a point $(X,Y)$ let its signed distances to
the bottom, left and right lines be

$$
D_x=Y,\qquad D_y=qX-Y/2,\qquad D_z=q(L-X)-Y/2.
$$

Their sum is $H$, and the triangle is given by their nonnegativity. Set
$L_*=3+4/\sqrt3$, so $qL_*=2+3q$.

Use the [1997 arrangement attributed to Erich Friedman](https://erich-friedman.github.io/packing/squintri/)
([nine-square diagram](https://erich-friedman.github.io/packing/squintri/ts9.gif)).
At side $L_*$ divide

$$
[1/\sqrt3,\ 3+1/\sqrt3]\times[0,1]
$$

into three unit squares and take the two copies of the row obtained by
rotations of $120^\circ$ and $240^\circ$ about the centroid. On the first
row $0\le D_x\le1$, $D_y\ge0$ and $D_z\ge1$, as can be checked at the
two upper corners. The rotations permute the three distances cyclically.
For each pair of rows one distance is at most 1 throughout one row and
at least 1 throughout the other. The interiors are disjoint. Increasing
$L$ with the left vertex fixed preserves containment.

## 2. What a smaller packing would force

Suppose $H<2+3q$. For each square $S$ put

$$
x(S)=\min_S D_x,\qquad y(S)=\min_S D_y,\qquad z(S)=\min_S D_z .
$$

These nonnegative numbers are called clearances. Each is the corresponding
centre distance minus a half-width. For the three half-widths $h_x,h_y,h_z$
put $e_S=h_x+h_y+h_z-(1+q)$. Section 1 of [the projection proof](ANGLES.md)
gives $e_S\ge0$, hence

$$
x(S)+y(S)+z(S)=H-1-q-e_S<1+2q-e_S.
$$

Let $A_x$ consist of the squares with $x<q$, and define $A_y,A_z$
cyclically. If five squares have clearances at least $\alpha,\beta,\gamma$
respectively, moving the three side lines inward by these amounts leaves
an equilateral triangle of altitude $H-\alpha-\beta-\gamma$ containing
all five. The [five-square lower bound](FIVE.md) gives

$$
\alpha+\beta+\gamma+2+2q\le H. \tag{1}
$$

If $A_x$ contained at most four squares, the other five would satisfy (1)
with $(\alpha,\beta,\gamma)=(q,0,0)$, a contradiction. Thus each set has
at least five members.

For the differences of any two clearances between any two squares,
[the hexagon inequality](HEX.md) gives

$$
\max\{|\Delta x|,|\Delta y|,|\Delta x+\Delta y|\}\ge q. \tag{2}
$$

In $A_x\cap A_y$ the first two differences have magnitude less than $q$.
The values $x+y$ therefore lie in $[0,2q)$ at mutual distances at least $q$.
At most two are possible. The same holds at each corner. By inclusion
and exclusion,

$$
15\le\sum_i |A_i|
=\left|\bigcup_i A_i\right|+\sum_{i<j}|A_i\cap A_j|-|A_x\cap A_y\cap A_z|
\le9+3\cdot2=15.
$$

All inequalities are equalities. Each set has five members, each pair
has two common members, and no square belongs to all three. Each side
therefore has exactly one square belonging only to its set. Denote these
three squares by $P_x,P_y,P_z$.

At the corner $xy$ write $O,Q$ for the two common members, in order of
increasing $x+y$. Both clearances increase strictly from $O$ to $Q$,
since their sum increases by at least $q$ while each increases by less
than $q$. Write $a=x(Q), b=y(Q)$. Then

$$
0<a,b<q,\qquad a+b\ge q .
$$

All the same statements hold after any permutation of the side names.
In particular we know the clearances of the two squares at the other
end of each side satisfy the same conditions.

## 3. A strict inequality at each corner

We will show

$$
\big(y(P_x)-z(P_x)\big)+\big(x(P_y)-z(P_y)\big)>0. \tag{3}
$$

The sum of this inequality and its two cyclic copies has left side
zero. For instance $y(P_x)-z(P_x)$ occurs at one end of side $x$ and
$z(P_x)-y(P_x)$ at the other. This contradiction will finish the proof.

Put

$$
\kappa=2-2q,\qquad m(t)=\min(t,q-t,1/5).
$$

For clarity, the two strengthened forms of (2) used here are as follows.
If the differences are $(i,j)$ with $i,j>0$, then
$i+j\ge q+\kappa\min(i,j,1/5)$. If the differences are $(-i,j)$ with
$0<i<q$ and $j\ge q$, then $j\ge q+\kappa m(i)$. Both are proved in
[the two-wall argument](HEX.md).

Applying the first form from $O$ to $Q$ gives

$$
a+b\ge q+\kappa\min(a,b,1/5). \tag{4}
$$

Indeed replacing the two differences by $a,b$ increases their sum by
$x(O)+y(O)$ and the minimum by at most that amount, while $\kappa<1$.

Write $(X,Y,Z)=(x,y,z)(P_x)$, so $0\le X<q$ and $Y,Z\ge q$. We claim

$$
Y-Z>2b+2\kappa m(a)-1. \tag{5}
$$

If $X<a$, (2) forces $Y-b\ge q$. In fact $Y-b>0$, $0<a-X<q$ and
$|(Y-b)-(a-X)|<q$ if $Y-b<q$. The second strengthened form now gives
$Y-b\ge q+\kappa m(a-X)$. The three functions defining $m$ all have
slope of magnitude at most one, so $m(a-X)\ge m(a)-X$. Therefore

$$
Y-Z>2Y+X-1-2q
\ge 2b+2\kappa m(a)-1+(1-2\kappa)X.
$$

Since $2\kappa<1$, this proves (5) in this case. If $X\ge a$,
[the first projection estimate](ANGLES.md) proves the stronger
$Y-Z>2b+a-1$. It uses $O,Q,P_x$ and the square with larger clearance
sum at the corner $xz$. The inequality $2\kappa m(a)\le a$ gives (5).

## 4. Combining the two sides

If $a,b\ge1/5$, it suffices by (5) and the same estimate with the
walls exchanged to show

$$
a+b+\kappa m(a)+\kappa m(b)\ge1 .
$$

When $m(a)=m(b)=1/5$ the left side is at least $q+3\kappa/5>1$ by
(4). When $m(a)=q-a$ and $m(b)=1/5$, rewrite it as
$(1-\kappa)(a+b)+\kappa(q+b+1/5)$. By (4) and $b\ge1/5$ this is
at least $q+\kappa(3-\kappa)/5>1$, since $1-q=\kappa/2$ and
$\kappa<1/2$. Exchanging $a,b$ covers the reverse case. If both
minima use $q-a,q-b$, then $a+b\ge2(q-1/5)>1$.

In the remaining case exchange the side names if necessary so that
$a<1/5$. Then $b>1/5$, $m(a)=a$, and $\rho=q-b$ satisfies
$0<\rho\le(1-\kappa)a$ by (4). Write $R=P_y$ with clearances
$v=y(R)$, $u=x(R)$, $z=z(R)$ in that order. If $v\ge b$, use the
stronger form above with the sides exchanged, giving $u-z>2a+b-1$.
Together with (5) the sum exceeds
$3b+(2+2\kappa)a-2\ge3q-2-(1-2\kappa)a>0$.

If $v<b$, [the second projection estimate](ANGLES.md) gives

$$
u+(v+e_R)/2\ge1+\rho-\kappa a . \tag{6}
$$

The clearance identity in Section 2 yields

$$
u-z=2\big(u+(v+e_R)/2\big)+1+q-H
>1-2b-2\kappa a .
$$

This cancels the lower bound in (5), with strict inequality. Thus (3)
holds in every case. Summing at all three corners gives the contradiction
described above. Consequently $L\ge(2+3q)/q=3+4/\sqrt3$, and Section 1
attains this value. Multiplication by $s$ gives the stated result.
