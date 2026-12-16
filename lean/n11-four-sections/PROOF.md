<a id="start" name="start"></a>

# Four cuts for eleven squares

[日本語](PROOF.ja.md) · [Overview](README.md) · [Replay](REPLAY.md) · [Sources](REFERENCES.md)

**Theorem 1.** Pack eleven closed unit squares in a closed square of side $L$. Positions and orientations are arbitrary. Boundaries may touch, but interiors must be disjoint. The algebraic number $L$ defined below is the smallest possible side. With the box fixed and tile labels ignored, there are exactly eight optimal packings.

Six tiles in the known optimum are parallel to the box. Five share a tilt. Could a different packing fit into a smaller box? We give each tile one of twelve marks and use the marks it must avoid to narrow the range of its center and orientation. One straight line then crosses K, J and P in succession. Four lines in all suffice to show that no tilt can vary.

**Scope.** P1 treats five assignments together. A finite integer check narrows the possibilities through [Section 5](#reduction). From [Section 7](#sections) we choose the cuts by the signs of the tilt changes of G, K and P. [Section 9](#replay) connects this argument to the machine-checked proof.

**Background.** Walter Trump found the arrangement in 1979. Manasseh Ahmed proved optimality. The Squares Project credits the uniqueness corollary of Ahmed’s proof to Joshua Levy. Here we reconstruct an argument for these known conclusions using an integer check. [Sources and the role of the revised proof](#sources)

<a id="construction" name="construction"></a>

## 1. Constructing the packing

Let $p$ be the root in $(.3657693,.3657694)$ of

$$
\begin{aligned}
f(p)&=5p^8-10p^7-2p^6+14p^5\\
&+12p^4-6p^3+2p^2+2p-1 .
\end{aligned}
$$

The signs at the endpoints are $-,+$, respectively, and $f'>4$ on $[.36,.37]$
by bounding each term separately. Set

$$
\begin{aligned}
&L=\frac{4+6p}{1+2p-p^2},\qquad (c,s)=\frac{(1-p^2,2p)}{1+p^2},\\
&w=\frac{c+s}{2},\qquad Y_0=\frac{s}{c}.
\end{aligned}
$$

The same signs at $.365769307604$ and $.365769307605$ give

$$
\begin{aligned}
&3.87708359<L<3.87708360,\\
&.76399<c<.76401,\quad .64521<s<.64523 .
\end{aligned}
$$

All terminating decimals used as bounds are rational. Bisection gives as many
digits as desired.

Take the box $[0,L]^2$, let $a=1/2$, $b=L-a$, and center the six upright tiles at

$$
\begin{array}{ll}
A=(a,b),&B=(a,a),\\
C=(b,a+Y_0),&D=(b-1,b),\\
E=(b,b),&F=(b,b-1).
\end{array}
$$

We also use each letter for its tile. The other five are parallel to the axes

$$
U(x,y)=cx+sy,\qquad V(x,y)=-sx+cy .
$$

Put $u=1.5+2s$, $v=c(L-1)-s-.5$, $z_0=2c-1.5$ and $k=(w-c(z_0-1))/s$.
Their centers are

| Tile | $(U,V)$, exact | $(x,y)$, within $.001$ per coordinate |
|---|---|---|
| $G$ | $(u,v)$ | $(1.453,2.605)$ |
| $I$ | $(u+c-s,v-1)$ | $(2.189,1.917)$ |
| $P$ | $(u-1,z_0+1)$ | $(.705,1.941)$ |
| $J$ | $(c+s+.5,z_0)$ | $(1.441,1.253)$ |
| $K$ | $(k,z_0-1)$ | $(2.341,.705)$ |

<a id="contacts" name="contacts"></a>

![Figure 1. The eleven tiles and the six comparison points O, Q, N, Z, T and M.](figures/packing.svg)

*Figure 1. The eleven tiles and the six comparison points O, Q, N, Z, T and M.*

### Eleven rectangles settle 44 wall bounds and 42 pairs

Enclose each tile in an axis-parallel rectangle. A tick $i$ in the table represents $t_i=i/1000$, with $L-3.877$ added if $i\ge1877$. The ticks increase strictly. In particular $1877,2877,3877$ give exactly $L-2,L-1,L$.

| Tile | Left | Right | Bottom | Top |
|---|---|---|---|---|
| $A$ | 0 | 1000 | 2877 | 3877 |
| $B$ | 0 | 1000 | 0 | 1000 |
| $C$ | 2877 | 3877 | 840 | 1850 |
| $D$ | 1877 | 2877 | 2877 | 3877 |
| $E$ | 2877 | 3877 | 2877 | 3877 |
| $F$ | 2877 | 3877 | 1877 | 2877 |
| $G$ | 730 | 2170 | 1880 | 3330 |
| $I$ | 1470 | 2910 | 1190 | 2630 |
| $P$ | 0 | 1420 | 1220 | 2660 |
| $J$ | 720 | 2160 | 530 | 1980 |
| $K$ | 1620 | 3060 | 0 | 1420 |

For upright tiles use half-width $.5$ and $.844<Y_0<.845$. For tilted tiles both half-extents equal $w<.705$, with $x_P=y_K=w$ by substitution. For every other face allow an error of $.001$ in the center coordinates in the preceding table. For instance the leftmost point of $G$ has abscissa at least $1.453-.001-.705=.747$, beyond tick 730. Thus all eleven tiles satisfy the four wall bounds.

If one right endpoint is at most the other left endpoint, the two interiors are disjoint. The vertical test is analogous. Comparing the ticks gives 15 upright pairs, 24 mixed pairs and three tilted pairs ($GK,PK,PI$), hence 42 in all. We list every outstanding pair below.

<a id="panels" name="panels"></a>

### The thirteen pairs requiring oblique projections

Six corners in Figure [1](#contacts) will later serve as comparison points.
Take the following points with parameter $Y$, initially $Y_0$.

$$
\begin{array}{ll}
O=(1,L-1),&Q=(L-2,L-1),\\
N=(1,1),&Z=(L-1,Y),\\
T=(L-1,Y+1),&M=(L-1,L-2).
\end{array}
$$

The following projection differences all equal $1/2$.

<a id="eq-six" name="eq-six"></a>

**(1)**

$$
\begin{array}{ll}
V(O)-V(G),&U(Q)-U(G),\\
U(J)-U(N),&U(Z)-U(K),\\
V(I)-V(T),&U(M)-U(I).
\end{array}
$$

For example, $U(Q)=2+2s$ determines $L$ and $V(T)=v-1.5$ gives $Y_0=s/c$.
On substituting, the last constraint needed to find $p$ reads

$$
U(Z)-k-\tfrac12=\frac{f(p)}{2p(1-p^2)(1+p^2)(1+2p-p^2)} .
$$

The other identities follow by substitution. In each difference the specified
corner is the extreme point of the upright tile facing the tilted one. Hence the
two interiors are separated.

In each of these five pairs the indicated coordinate increases by exactly one.

<a id="eq-pairs" name="eq-pairs"></a>

**(2)**

$$
P\xrightarrow{U}G,\quad I\xrightarrow{V}G,\quad K\xrightarrow{V}J,\quad J\xrightarrow{U}I,\quad J\xrightarrow{V}P .
$$

For the two remaining pairs $GJ,IK$, the $V$ difference in each case is $v-z_0>1$. This accounts for all 55 pairs.

**Two different counts of thirteen.** The preceding calculation handles six, five and two pairs. The lower bound will use the six corners in [(1)](#eq-six), the five pairs in [(2)](#eq-pairs) and two walls, to the left of $P$ and below $K$. The last two strictly separated pairs drop out.

This proves feasibility. To rule out every smaller box, we shall show that
every packing in $[0,L]^2$ agrees with this one up to symmetry.

<a id="opening" name="opening"></a>

## 2. Every tile contains at least one of twelve marks

Place the actual box in a concentric tray $[0,S]^2$ with $S=3.877084$, without rescaling it. Set $d=S/2$ and $R(x,y)=(S-y,x)$. Use these three marks and their images under $R^j$ for $j=0,1,2,3$.

$$
 C_0=(.999,.999),\quad W_0=(d,.810),\quad a_0=(1.70,1.70).
$$

Call $C_j,W_j$ outer marks and $a_j$ inner marks. In Sections 2 and 3, containment of a mark means containment in the tile’s interior. Contact along an edge alone does not count.

**Lemma 1.** Every tile contains at least one of the twelve marks.

**Proof.** The symmetries of the tray permute the marks. For this tile alone, put its center $(x,y)$ in $0\le y\le x\le d$. Write $A=.999$.

<a id="wall" name="wall"></a>

### Near a wall

Suppose $y\le A$. Write the side directions as $(c,s),(-s,c)$, with $c,s\ge0,\ c^2+s^2=1$ for this tile. Its horizontal and vertical half-widths are $w=(c+s)/2$. If $x\le A$, both coordinate differences from $C_0$ have magnitude at most $A-w<1-w$. Hence both projections in the tile frame have magnitude strictly less than $2w(1-w)\le1/2$, proving containment.

Otherwise translate horizontal coordinates by $-A$. Write the center as $(X,Y)$ and the marks as $C=(0,A), W=(D,b)$, with $D=d-A<.940,\ b=.810$. Then $0\le X\le D$ and $w\le Y\le A$. The displacements to $C,W$ in the tile frame are

$$
\begin{aligned}
 p&=-cX+s(A-Y),& q&=sX+c(A-Y),\\
 r&=c(D-X)+s(b-Y),&t&=-s(D-X)+c(b-Y).
\end{aligned}
$$

We have $p<.5,\ q\ge0,\ r>-.5,\ t<.5$. If neither mark is inside, then

$$
(p\le-.5\ \text{or}\ q\ge.5),\qquad
(r\ge.5\ \text{or}\ t\le-.5).
$$

Opposite failures on the same axis contradict $|C-W|<1$. Also $p\le-.5$ forces $X\ge.5$, whence $-t\le\sqrt{.44^2+.189^2}<.5$. This leaves $q,r\ge.5$. Expanding $Y+cq+sr$ gives

$$
\begin{aligned}
c+s&\le Y+(c+s)/2\\
   &\le Ac^2+Dcs+bs^2\le1+.94cs-.19s^2 .
\end{aligned}
$$

At $s=0$ this contradicts $A<1$ in the middle bound. For $s>0$ let $z=s/(1+c)\in(0,1]$. Substitution of $c=(1-z^2)/(1+z^2),\ s=2z/(1+z^2)$ gives

$$
 c+s-1-.94cs+.18s^2
 =s\frac{(6-4z)(5z-1)^2+4z^2}{100(1+z^2)}>0 ,
$$

again a contradiction. Near a wall an outer mark suffices.

### Two triangles in the remaining wedge

If $y\ge1.70$, the squared distance to $a_0$ is at most $2(d-1.70)^2<1/4$, so the incircle contains this mark strictly.

<a id="marks" name="marks"></a>

![Figure 2. The twelve marks in the concentric tray. The shaded wedge is x ≥ y, x ≤ S/2.](figures/marks.svg)

*Figure 2. The twelve marks in the concentric tray. The shaded wedge is x ≥ y, x ≤ S/2.*

For $A<y\le1.70$, cut the segments $C_0a_0,W_0a_0,W_0a_1$ at height $y$. Their horizontal coordinates $y,m,r$ satisfy

$$
y\le1.70\le m\le d\le r .
$$

Triangle $C_0W_0a_0$ covers $[y,m]$ and triangle $W_0a_0a_1$ covers $[m,r]$. This covers $y\le x\le d$ even when the first interval shrinks to a point.

All the sides have length less than one. Bounds on their squares are $.940^2+.189^2$ for $C_0W_0$, $2(.701)^2$ for $C_0a_0$, $.239^2+.890^2$ for both $W_0a_0$ and $W_0a_1$, and $.478^2$ for $a_0a_1$.

Take the triangle containing the tile center, with that center as origin and tile directions as axes. Suppose every vertex misses the open tile. Along either axis there cannot be both a coordinate at least $.5$ and one at most $-.5$, since two vertices are less than one apart. Choose signs independently so both coordinates of every vertex exceed $-.5$. Each vertex has at least one coordinate at least $.5$. The sum of its coordinates is positive, so the convex hull cannot contain the origin. This proves the lemma.

For the triangle argument see Stromquist [S](#sources), and for marks and walls see the revision [A2](#sources) made public by Ahmed. With unit tiles we use strict bounds on the side lengths. Multiplying the half-angle identity by $200(1+c)^2$ gives an identity in $c,s$ on the unit circle $c^2+s^2=1$.

<a id="rows" name="rows"></a>

## 3. One mark per tile and five possible assignments

Number $C_j,W_j,a_j$ by $j,4+j,8+j$. Each tile chooses one mark in its **interior**, in order of priority $W,C,a$. Ties inside a class may be broken arbitrarily at this stage. The eleven choices are distinct because the interiors are disjoint. Call the remaining mark $z$ the spare. If any tile contains a second mark in its interior, it must be $z$. There can be at most one such tile, and there need not be any.

**1** If the spare is of type $C$ or $W$, rotate to bring it to $C_0$ or $W_3$ respectively. For an inner spare, bring it to $a_0$ or $a_3$ on the left. If the inner spare and an adjacent inner mark both lie inside the tile assigned the latter, rotate the two marks to the left together. Some quarter-turn multiple does this for any adjacent pair.

**2** If the tile assigned $W_3$ has its center above $y=d$, reflect in the horizontal midline. This fixes $W_3$, exchanges $C_0,C_3$ and exchanges $a_0,a_3$. The left side remains the left side.

**3** If $a_0$ is spare and lies inside the tile assigned $a_3$, assign that tile $a_0$ instead. The new spare is $a_3$. The two marks have the same priority.

The tiles assigned $a_1,a_2$ always exist. They cannot contain $a_0,a_3$, respectively, in their interiors. Such a mark would have to be spare. But step 1 would then have put the adjacent pair on the left. Steps 2 and 3 preserve this conclusion. Step 3 also prevents the tile assigned $a_3$ from containing $a_0$ inside. We need no restriction on opposite inner marks sharing a tile.

Slot numbers range from 0 to 11, omitting 8. Slots 1, 2, 4, 5, 6, 9 and 10 take the tiles assigned the corresponding marks and have tag zero. A **label** is a slot–tag pair. The other four slots follow the table, with tags in slot order 0, 3, 7, 11.

| Spare | Bit | Slot 0 | Slot 3 | Slot 7 | Slot 11 | Tags |
|---|---:|---|---|---|---|---|
| $a_3$ | 1 | $C_0$ | $C_3$ | $W_3$ | $a_0$ | 0000 |
| $a_0$ | 2 | $C_0$ | $C_3$ | $W_3$ | $a_3$ | 0001 |
| $C_0$ | 4 | $a_0$ | $C_3$ | $W_3$ | $a_3$ | 1001 |
| $C_3$ | 8 | $C_0$ | $a_3$ | $W_3$ | $a_0$ | 0100 |
| $W_3$ | 16 | $C_0$ | $C_3$ | $a_0$ | $a_3$ | 0011 |

<a id="assign" name="assign"></a>

Apply the bound $y\le d$ **only** to the tile assigned $W_3$. In particular, omit it for tag 1 in slot 7. Step 3 can only move the second row to the first, changing just the tag in slot 11.

The label count is $7+4\cdot2=15$. Add the bit values of all rows where a label occurs. For tags 0 and 1 in slots 0, 3, 7 and 11, these sums are $(27,4),(23,8),(15,16),(9,22)$. Every common slot gives 31. A shared row corresponds to a shared bit.

**Invariant.** For a true packing, keep the chosen row fixed. In each slot at least one candidate must retain the true center and angle with that row’s label. Two labels need comparison only if some row admits both. We never infer that pairwise compatibility implies a joint packing.

<a id="compute" name="compute"></a>

## 4. Keeping every true center

Until we return to actual coordinates, multiply lengths by $U=10^6$. The tray side is $H=3\,877\,084$ and the tile side is $U$. Here $U$ denotes the scale factor, not an axis. **Both centers and angles remain real.** Integers store enclosing bounds.

### A chord for an angle interval

Choose a side normal at angle $\beta\in[0,\pi/2]$. If the tangent of its half-angle is in $[k/N,(k+1)/N]$, write the endpoint normals for $i=k,k+1$ as

$$
v_i=(N^2-i^2,2Ni),\quad d_i=N^2+i^2,\quad u_i=v_i/d_i .
$$

The ray in the true unit direction $n$ meets the chord from $u_k$ to $u_{k+1}$ at $rn$. Its midpoint is the closest chord point to the origin. With $m=N^2+k(k+1)$,

$$
\begin{aligned} 1\ge r^2 &\ge (1+u_k\cdot u_{k+1})/2=m^2/(m^2+N^2)\\ &\ge N^2/(N^2+1)\ge(1-1/(2N^2))^2. \end{aligned}
$$

A lower bound on the distance from any wall to the center is the smaller endpoint floor of $U(v_{ix}+v_{iy})/(2d_i)$. Interpolating on the chord and dividing by $r\le1$ gives the true half-width.

**The assigned mark.** Each tile has a single required mark $z$. It can have more than one mark in its interior. For an oriented normal $n$ the center $X$ satisfies $n\cdot(X-z)\ge-U/2$. Multiplication by $r$ preserves this lower bound. By linear interpolation at least one endpoint satisfies

$$
v_i\cdot (X-z)\ge-Ud_i/2 .
$$

Rotate the same argument for the other three normals. Choosing different marks at the two ends could invalidate the interpolation.

### Which marks can a tile exclude?

A label can forbid a mark $z$ in the tile’s interior if, in **each row admitting the label**, at least one of the following holds.

**1** Another tile is assigned $z$. This uses disjoint interiors.

**2** The mark has higher priority than the one assigned to the tile. If it were in the interior, the tile would have chosen it first.

**3** The assigned and forbidden mark numbers are $(9,8),(10,11)$ or $(11,8)$. The first two exclusions use the rotation of adjacent marks. The last uses the reassignment.

For example, tag 0 in slot 0 excludes mark 7 even when $W_3$ is spare, since it has priority over $C_0$. The tile in slot 9, assigned $a_1$, can exclude $a_0$. We do not exclude $a_3$ from this tile. In a row where $a_3$ is spare, the rules allow this diagonally opposite mark in its interior.

If $z$ is excluded from the interior, some normal satisfies $n\cdot(X-z)\ge U/2$. The right side is now positive. We must allow for the radial loss at the chord.

Let $J$ be a quarter-turn. Since $rn$ is a convex combination of the endpoints and $r\ge1-1/(2N^2)$, at least one of the eight choices of endpoint and rotation satisfies

$$
(J^q v_i)\cdot(X-z) \ge \frac{Ud_i}{2}-\left\lceil\frac{Ud_i}{4N^2}\right\rceil, \qquad 0\le q<4 .
$$

Since $U$ is even the right side is the floor of $(2N^2-1)Ud_i/(4N^2)$. This keeps boundary contact.

### Constructing a common interior point

First return to unit tiles. If no side normal weakly separates two tiles, pick the axis among their four with greatest absolute center projection difference. Put its tile at the origin with that axis horizontal, orienting it so the second center is $(x,y)$ with $x\ge0$. Choose the other tile’s perpendicular axes as $(c,s)$ and $(s,-c)$ with $c,s\ge0$. With $w=1+c+s$ we have

$$
|y|,\ |cx+sy|,\ |sx-cy|\le x<w/2 .
$$

The strict upper bound follows from failure of separation on the horizontal axis. For $x<1$ the midpoint of the centers lies inside both tiles by maximality. For $x\ge1$ we have $w>2$, hence $cs>0$. Put $u=x/w$ and $v=y-(s-c)u$. Then

$$
\begin{aligned}
 x-cx-sy&=s(u-v),\\
 x-sx+cy&=c(u+v).
\end{aligned}
$$

Both left sides are nonnegative. Thus $|v|\le u<1/2$ and

$$
(x-u,y-v)=u\big((c,s)+(s,-c)\big).
$$

Thus $(u,v)$ lies inside both tiles. The contradiction proves the existence of a separating normal, allowing ties for the maximum and parallel tiles.

<a id="shared" name="shared"></a>

### Sixteen endpoint tests

Restore side $U$. Choose the sign of the separating normal $n$ so that $n\cdot(X-Y)>0$, and let $e$ be a unit side direction of the tile that does not supply the normal. Then

$$
\begin{aligned}
&n\cdot(X-Y)\ge U/2+h_e(n),\\
&h_e(n)=U(|n\cdot e|+|n\cdot Je|)/2 .
\end{aligned}
$$

Different angle intervals have disjoint interiors. For fixed $e$ the signs inside the absolute values do not change along the open chord of normals. Thus $h_e$ is linear there. Multiplying by $r$ gives the right side $rU/2+h_e(rn)$. At some endpoint a loss of $U(1-r)/2$ suffices. Now fix that endpoint and apply the sign argument to the chord for $e$. Dividing a nonnegative value by a factor at most one gives the smaller endpoint value as a lower bound.

For the same band the two incircles give separation at least $U$ along the separating normal, with loss at most $U(1-r)$. In both cases allow $U/(2N^2)$. For band $j$ of the tile not supplying the normal and endpoint $i$ of the normal, set

$$
\begin{aligned} W_{i\ell}&=\left\lfloor U\frac{v_i\cdot v_\ell+|\det(v_i,v_\ell)|}{d_\ell}\right\rfloor,\\ H_{ij}&=\left\lfloor\frac{Ud_i+\min(W_{ij},W_{i,j+1})}{2}\right\rfloor -\left\lceil\frac{Ud_i}{2N^2}\right\rceil . \end{aligned}
$$

The dot product is nonnegative and a quarter-turn preserves the sum of the absolute projections. In the same band the smaller $W$ equals $Ud_i$. At least one of the 16 choices of tile, endpoint and quarter-turn must satisfy $w\cdot(X-Y)\ge H_{ij}$ for $w=J^qv_i$.

### Updating the bounds in four directions

Enclose the center by lower and upper bounds on $x,y,x+y,x-y$. For $w=(a,b)$ write $P=|a|,Q=|b|,c_0=\min(P,Q)$ and let $s,t$ be the signs of $a,b$, with either sign at zero. If $u,v,z$ bound $sx,ty,sx+ty$ from above on candidate $A$, nonnegative combinations give

$$
\begin{aligned}
&w\cdot X\le h_A(w)\\
&=\min\{Pu+Qv,(P-c_0)u+(Q-c_0)v+c_0z\}.
\end{aligned}
$$

With partner $B$, relax the test to $w\cdot X\ge T=H_{ij}-h_B(-w)$. Discard that direction if $h_A(w)<T$ and keep all of $A$ if $-h_A(-w)\ge T$. Moving the mark term to the right gives $T=w\cdot z-Ud_i/2$ for required marks and $T=w\cdot z+Ud_i/2-\lceil Ud_i/(4N^2)\rceil$ for excluded ones.

Use all six pairs of these directions. Orient each pair $f,g$ so that $Dw=pf+qg$ with nonnegative integers $p,q$ and absolute determinant $D=1$ or $2$. For example, for the diagonals $2w=(a+b)(1,1)+(a-b)(1,-1)$ before absorbing signs into the directions.

For clarity, these are the six decompositions before the sign changes.

| Coordinates | First coefficient | Second coefficient | $D$ |
|---|---:|---:|---:|
| $x,y$ | $a$ | $b$ | 1 |
| $x,x+y$ | $a-b$ | $b$ | 1 |
| $x,x-y$ | $a+b$ | $-b$ | 1 |
| $y,x+y$ | $b-a$ | $a$ | 1 |
| $y,x-y$ | $a+b$ | $a$ | 1 |
| $x+y,x-y$ | $a+b$ | $a-b$ | 2 |

Let $U_f,U_g$ be the original upper bounds. Reject if $pU_f+qU_g<DT$. Otherwise if $p>0$ add the floor below as a lower bound, and do the same for $g$ if $q>0$.

$$
f\cdot X\ge\frac{DT-qU_g}{p}\ge\left\lfloor\frac{DT-qU_g}{p}\right\rfloor .
$$

For a negative nonintegral quotient subtract one from the result of division towards zero. This keeps real centers. Intersect requirements by maximizing lower bounds and minimizing upper bounds. Enclose alternatives by the reverse operation. It suffices to detect emptiness when an interval has reversed endpoints.

Since $N\le232$, $d_i\le D_*=107648$. The numerators for $W$ and mark exclusion are bounded respectively by $2UD_*^2<2.32\cdot10^{16}$ and $(2N^2-1)UD_*<1.16\cdot10^{16}$. Live endpoints have magnitude at most $2H$ and $|T|\le2D_*(H+U)$. Basis coefficients are at most $2D_*$, giving a bound $4D_*(2H+U)<4\cdot10^{12}$ for the last numerator. The cross products for the terminal slope margins have magnitude at most $2(1000D_*)^2<2.32\cdot10^{16}$. These fit signed 64-bit integers.

Stage one has at most 1,102 candidates and each candidate has at most two children per refinement, so the last stage has at most 4,408. The partner count is bounded by $28242\cdot4408$. The signs in the floor calculation, the shared input bounds for all six bases and the treatment of contact are essential here.

<a id="reduction" name="reduction"></a>

## 5. Following the three stages

### Marks tested in each role

Each line identifies a slot and a tag. The full list gives the mark numbers in the order tested. Its fixed sublist is selected by a mask, with the lowest bit denoting the first position in the list, independent of the mark number. The last column gives the initial number $m$ of horizontal pieces.

| No. | Slot | Tag | Holds | Full list | Fixed | Mask | $m$ |
|---:|---:|---:|---|---|---|---:|---:|
| 0 | 0 | 0 | $C_0$ | 4,9,7 | — | 0 | 1 |
| 1 | 0 | 1 | $a_0$ | 0,4,7,9,10,11 | 0,4,7,9,11 | 47 | 1 |
| 2 | 1 | 0 | $C_1$ | 4,5,9 | 4,5 | 3 | 1 |
| 3 | 2 | 0 | $C_2$ | 5,6,10 | 5,6 | 3 | 1 |
| 4 | 3 | 0 | $C_3$ | 6,7,10 | 7 | 2 | 1 |
| 5 | 3 | 1 | $a_3$ | 6,3,7,8,9,10 | 6,3,7,8,10 | 47 | 1 |
| 6 | 4 | 0 | $W_0$ | 1,9 | — | 0 | 1 |
| 7 | 5 | 0 | $W_1$ | 1,2,9,10 | 10 | 8 | 1 |
| 8 | 6 | 0 | $W_2$ | 2,10 | — | 0 | 1 |
| 9 | 7 | 0 | $W_3$ | 9 | — | 0 | 1 |
| 10 | 7 | 1 | $a_0$ | 0,4,7,9,10,11 | 0,4,7,9,11 | 47 | 1 |
| 11 | 9 | 0 | $a_1$ | 4,1,5,8,10 | 4,1,5,8,10 | 31 | 3 |
| 12 | 10 | 0 | $a_2$ | 5,2,6,9,11 | 5,2,6,9,11 | 31 | 3 |
| 13 | 11 | 0 | $a_0$ | 0,4,7,9,10 | 0,4,7,9 | 15 | 1 |
| 14 | 11 | 1 | $a_3$ | 6,3,7,8,9,10 | 6,3,7,8,10 | 47 | 1 |

The lists have 60 entries in total, including 40 fixed ones. Testing each entry in all rows that admit its label yields 194 checks. Another tile is assigned the mark in 185 checks. Higher priority accounts for six more, the rotation of adjacent marks for two, and the final reassignment for one. These counts describe the exclusions in the table.

<a id="owners" name="owners"></a>

In one **sweep**, apply the required-mark test for each of four oriented normals. For each normal cut the same input candidate by the two endpoint half-planes separately and take an enclosure of the two possible results. Next apply the fixed list in order. For each excluded mark separately cut the current candidate by each of its eight half-planes, then enclose all the alternatives before moving to the next mark. Stop at an empty result.

### Initialization and refinement

For $N=58$, start with the whole tray in each slot, in tag order then band order $k=0,\ldots,57$. For $N=116,232$, take each surviving parent in order, retaining the label and four pairs of bounds. Process children $2k,2k+1$ in that order. Bands are closed, so the children cover the parent. Apply these steps at every stage.

**1** Intersect with the rectangle given by the four wall bounds from Section 4. Every time a rectangle $[l,r]\times[b,t]$ is imposed, intersect also with $x+y\in[l+b,r+t]$ and $x-y\in[l-t,r-b]$.

**2** The magnitude of each coordinate difference between a required mark and the center is at most $U/\sqrt2$ and hence less than $707107$. Impose a square parallel to the axes with this latter half-side, centered at the mark. Impose $y\le H/2$ only for tag 0 of slot 7.

**3** Discard empty candidates. Subdivide the remaining horizontal interval $[l,r]$ using the table at the first stage and $m=1$ later. Use consecutive closed intervals with endpoints $x_j=l+\lfloor (r-l)j/m\rfloor$, in increasing order. Keep the previous vertical range. The shared endpoints leave no gaps.

**4** Perform up to four sweeps. Stop if unchanged or empty.

**5** At the first stage only, process the full exclusion list once, including points tested in step 4. Stop if empty. Do not return to step 4. Append the survivors in order at every stage.

For $N=58$ the $15\cdot58=870$ label–angle pairs produce $58(13+2\cdot3)=1102$ horizontal intervals. Only slots 9 and 10 use three pieces. There is no branching over entire packings.

### A single trace

Each entry in the sequence selects a target slot, its candidate index and a different partner slot, all numbered from zero. Candidate indices are those at the start of the stage and stay fixed until its end. [Run0](Kit/src/Run0.lean) is the first of 33 Lean files containing the updates. The [work table](Kit/workload.tsv) identifies their ranges.

For each update, take **every live partner** sharing a possible row with the target. Cut the target for all sixteen choices for each such partner. Enclose all alternatives in the four directions, using the empty result if no partner is eligible. Apply one sweep without changing the target label or angle band.

The true partner shares the fixed row and at least one endpoint test retains the true center. No required or excluded mark removes it. The initialization and refinement cover the full domain. This proves the invariant by induction, without assuming convergence or any particular way of choosing the trace.

At each stage end remove empty candidates without disturbing order. Here are the [replay counts](Kit/ledger.json).

| $N$ | Plan | Made | Start | Updates | Pairs | No match | End |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 58 | 1,102 | 1,102 | 990 | 9,305 | 798,390 | 0 | 825 |
| 116 | 1,650 | 1,650 | 1,650 | 13,792 | 1,882,153 | 0 | 511 |
| 232 | 1,022 | 1,022 | 1,022 | 5,145 | 283,674 | 0 | 103 |

<a id="labels" name="labels"></a>

![Figure 3. Candidates entering and leaving each stage. A surviving band has two children in the next stage.](figures/bounds.svg)

*Figure 3. Candidates entering and leaving each stage. A surviving band has two children in the next stage.*

At the first stage step 4 empties 112 entries. Step 5 changes 915 of the remaining 990 and empties none. In each of slots 9 and 10 the leftmost third survives precisely for $k=0,57$, four pieces in total. The other two thirds and all unsplit labels survive. At both refinements every child of a survivor enters the new list.

At stages 1 and 2 respectively, 70,156 and 25,294 live pairs share no row and so are excluded from the pair counts. Over 28,242 updates the groups cover 2,964,217 compatible pairs. Each update changes a bound or empties its target. The final survivors all carry tag 0, forcing the row of value 1.

Checking each pair separately in sixteen directions would require 47,427,472 directional tests. The proof encloses eligible partners in 388,359 groups covering their bands and coordinate bounds. This yields 6,213,744 directional tests. [Section 9](#replay) explains why grouping works.

**Counting marks and sweeps.** A sweep also applies the required mark constraints. The initial sweeps change their input 5,978 times and those following a pair update do so 11,288 times. Count each listed exclusion before testing for emptiness and each actual application up to the first empty result. In the shorter schedule omit unchanged sweeps and keep only effective exclusions in the extra first-stage pass.

| Phase | All listed | Run | Trim list | Run | Changed | Empty |
|---|---:|---:|---:|---:|---:|---:|
| Initial | 25,598 | 25,500 | 19,682 | 19,584 | 12,239 | 98 |
| Extra | 4,080 | 4,080 | 2,794 | 2,794 | 2,794 | 0 |
| After pairs | 74,456 | 74,302 | 43,283 | 43,129 | 11,961 | 34 |
| Total | 104,134 | 103,882 | 65,759 | 65,507 | 26,994 | 132 |

The last two columns count individual mark operations, including empty results among changes. They agree in both schedules. A candidate can also disappear because of its required mark or a pair test. These counts refer to the described algorithm. Lean checks implications for the retained bounds.

<a id="exclude" name="exclude"></a>

### A half-turn back to the actual box

<a id="target" name="target"></a>

The final 103 candidates enclose individual tiles. They do not represent 103 packings. Every slot has a survivor.

The transformation now is **a half-turn**, the point symmetry $(x,y)\mapsto(S-x,S-y)$. Slot 7, previously on or below the horizontal midline, becomes $F$ on or above it. The targets below use actual coordinates and $a=1/2,\ b=L-1/2$. Both endpoints of each $\pm.05$ interval are included.

<a id="turn" name="turn"></a>

![Figure 4. A reference solution before and after the final half-turn. Numbers are slot indices. Letters are the names in Section 1.](figures/turn.svg)

*Figure 4. A reference solution before and after the final half-turn. Numbers are slot indices. Letters are the names in Section 1.*

| Slot | Tile | Center $x$ | Center $y$ | Slope |
|---:|---|---|---|---|
| 0 | E | $b\pm.05$ | $b\pm.05$ | $[-.05,.05]$ |
| 1 | A | $a\pm.05$ | $b\pm.05$ | $[-.05,.05]$ |
| 2 | B | $a\pm.05$ | $a\pm.05$ | $[-.05,.05]$ |
| 3 | C | $[3.35,3.378]$ | $[1.32,1.37]$ | $[-.05,.05]$ |
| 4 | D | $(b-1)\pm.05$ | $b\pm.05$ | $[-.05,.05]$ |
| 5 | P | $[.70,.72]$ | $[1.91,1.96]$ | $[.769,.92]$ |
| 6 | K | $[2.32,2.39]$ | $[.694,.730]$ | $[.68,.95]$ |
| 7 | F | $[3.35,3.378]$ | $[2.34,2.39]$ | $[-.05,.05]$ |
| 9 | G | $[1.439,1.47]$ | $[2.58,2.62]$ | $[.79,.93]$ |
| 10 | J | $[1.43,1.46]$ | $[1.23,1.27]$ | $[.75,.88]$ |
| 11 | I | $[2.182,2.202]$ | $[1.90,1.93]$ | $[.80,.87]$ |

At $v_i=(x,y)$ the more nearly horizontal side has slope $y/x$ if $x>y$, and $-x/y$ if $x<y$. Reject bands touching or crossing 45°. Otherwise monotonicity makes endpoint checks sufficient. A half-turn preserves slope.

With $S$ substituted for $L$ the smallest coordinate margin is $21\cdot10^{-6}$. To restore actual coordinates subtract $\delta=(S-L)/2\in[.0000002,.00000025]$. Fixed targets lose $\delta$ of margin at a lower endpoint and gain it at an upper endpoint. Targets involving $b$ move by $2\delta$ and the signs reverse.

The tightest lower bound, for the height of $E$, becomes $3.327105-\delta$. The corresponding target is $L-.55=3.327084-2\delta$, leaving at least $21.2\cdot10^{-6}$. Each margin is affine in $L$, so testing both ends of its allowed range suffices. The smallest slope margin is for $P$ at $79/232$, namely $36656/47583-769/1000=64673/47583000$. These are margins within the windows, not uncertainty in the optimum. From here on we use only the table, containment in the actual box and disjoint interiors. We make no assumptions about which tiles touch or which angles coincide.

<a id="corners" name="corners"></a>

## 6. Six corner inequalities

Write $X_i=(x_i,y_i)$ for an actual center. For any tile of slope $\tau_i$, set

$$
\begin{aligned}
&\sigma_i=\sqrt{1+\tau_i^2},\quad (c_i,s_i)=(1,\tau_i)/\sigma_i,\\
&w_i=(c_i+|s_i|)/2,\quad \eta_i=(c_i-|s_i|)/2 .
\end{aligned}
$$

Write $U_i,V_i$ for the axes obtained by replacing $c,s$ by $c_i,s_i$.
The word **upright** now means one of $A$ through $F$, which may still turn.

**Lemma 2** Put $Y=y_C-1/2$. In each of the six expressions in [(1)](#eq-six), use the
actual tilted center $X_i$ and its own axes $U_i,V_i$, keeping the comparison
points as defined with this $Y$. All six differences are at least $1/2$.
**Proof.** Each center is at least its own $w_i$ from every wall. Use the [windows](#target) obtained above.

### Two incircle points at the upper right

For tiles $A$ through $F$, we have $|s|\le.05,\ c\ge.998$ and

$$
1-c=\frac{s^2}{1+c}\le .026|s|,\qquad w\ge .5+.487|s|.
$$

From the center of $D$ go right by $.5$. From that of $F$ go up by $.5$. Both points lie on closed incircles and neither can be inside $E$. Otherwise moving slightly back toward its own center would give an interior overlap.

If a point outside the interior of a tile of axis-aligned half-width $h$ differs from its center by at most $r$ in each coordinate, some absolute projection on a tile axis is at least $.5$ and at most $2hr$. Thus

$$
(h+r)^2=(h-r)^2+4hr\ge1,\qquad h+r\ge1.
$$

Equality requires $h=r=.5$. For the point on $D$ the horizontal difference $r=x_E-x_D-.5$ is at least $.4$, the vertical difference at most $.11$ in magnitude. Hence $1\le w_E+r\le L-x_D-.5$ gives $x_D\le L-1.5$. Equality forces $w_E=.5$, hence $s_E=0$ and $x_E=L-.5$. For the point on $F$ the vertical difference $r=y_E-y_F-.5$ is at least $.43$, with horizontal difference at most $.11$. Likewise $y_F\le L-1.5$, with equality forcing $y_E=L-.5$ and $s_E=0$.

<a id="bridge" name="bridge"></a>

### Put six comparisons in one orientation

Let $i$ be a tilted tile and $j$ a nearly upright tile. Use the following comparison center $B$ for $j$, point $Z'$ and signed unit axis $n$. The letter $B$ in this table denotes a point. For tile $C$ keep its actual center height $r=y_C$.

| $ij$ | $B$ | $Z'$ | $n$ | Turns | Upper bounds |
|---|---|---|---|---:|---|
| GA | $(.5,L-.5)$ | $O=(1,L-1)$ | $V_G$ | 1 | $.798,.970$ |
| GD | $(L-1.5,L-.5)$ | $Q=(L-2,L-1)$ | $U_G$ | 0 | $.939,.798$ |
| JB | $(.5,.5)$ | $N=(1,1)$ | $-U_J$ | 2 | $.960,.770$ |
| IF | $(L-.5,L-1.5)$ | $M=(L-1,L-2)$ | $U_I$ | 0 | $1.196,.478$ |
| IC | $(L-.5,r)$ | $T=(L-1,r+.5)$ | $-V_I$ | 3 | $.610,1.196$ |
| KC | $(L-.5,r)$ | $Z=(L-1,r-.5)$ | $U_K$ | 0 | $1.058,.676$ |

Apply $(x,y)\mapsto(y,-x)$ the indicated number of times to each of $X_j-X_i$ and $B-X_i$, obtaining $v,w$ respectively. This changes the coordinate frame for displacements without changing the packing. The last column bounds both vectors componentwise by Section 5, the walls and the bounds on $D,F$. For example in row IF the bounds are $L-.5-2.182<1.196$ and $L-1.5-1.90<.478$. In every row,

$$
\begin{aligned}
&0\le v_1\le w_1,\quad 0\le v_2\le w_2,\\
&u=(w_1-v_1)+(w_2-v_2)\ge w_j-.5\ge.487|s_j|.
\end{aligned}
$$

The signs follow by comparing coordinate ranges. In GA and JB both walls contribute. In GD use the top wall, and in IF, IC and KC use the right wall, each contributing at least $w_j-.5$. For the other component use the bounds on $D,F$ or the identical height $r=y_C$ for tile $C$.

In this frame $n$ becomes $(c_i,s_i)$ and $B-Z'$ becomes $(.5,.5)$. Thus for $p=n\cdot(Z'-X_i)$,

$$
c_iw_1+s_iw_2=w_i+p.
$$

<a id="sixaxes" name="sixaxes"></a>

### Only the listed normal can separate

From $.68\le \tau_i\le.95$ we get $.56\le s_i\le c_i\le.83$, $.694\le w_i\le.708$ and $\eta_i\le.135$. This follows by monotonicity of $s_i,w_i$ upwards and $c_i,\eta_i$ downwards, squaring at the endpoints. Along any side normal of either tile the sum of projection half-widths is

$$
P=\tfrac12+c_jw_i-s_j\eta_i
 \ge\tfrac12+w_i-.16|s_j|\ge1.18 .
$$

Indeed $c_ic_j+s_is_j$ and $s_ic_j-c_is_j$ are both positive. Half their sum gives the other tile’s contribution. Also $.026\cdot.708+.135<.16$.

By Section 4 some side normal separates. In the rotated frame the opposite of $(c_i,s_i)$ gives a nonpositive projection. The orthogonal axis of $i$ has components of opposite signs, giving projection magnitude at most $.83\cdot1.2<1$. In all rows without $I$, each component of $v$ is at most $1.07$, so neither axis of $j$ can achieve more than $1.07(1+.05)<1.18$.

For the two rows with $I$, return to original coordinates. Set $x=x_j-x_I,\ y=y_j-y_I$. We have $0\le x\le1.2$, $x+w_j\le L-2.182<1.696$, and $-.61\le y\le.49$. Both signs of the second axis of $j$ and the negative first axis give at most $.61+.05\cdot1.2<1.18$. As $.80\le \tau_I\le.87$, we have $w_I\ge.702$, $.048\le \eta_I\le.079$ and $|y+\eta_I|\le.57$. Separation on the positive first axis would imply

$$
\begin{aligned}
1.200596&=.5+.998\cdot.702\le.5+c_jw_I\\
&\le c_jx+s_j(y+\eta_I)\\
&\le1.196+(.57-.487)|s_j|\le1.20015 ,
\end{aligned}
$$

a contradiction. It follows that $c_iv_1+s_iv_2\ge P$ on the listed axis. In all six rows,

<a id="eq-half" name="eq-half"></a>

**(3)**

$$
p\ge.5+.56u-.16|s_j|\ge.5+.05u+.08|s_j|.
$$

The last step uses $.51\cdot.487>.24$. This proves Lemma 2. Equality $p=.5$ forces $s_j=0$ and $u=0$, hence $X_j=B$.

<a id="sections" name="sections"></a>

## 7. One line through three tiles and three more cuts

We work in the box of the **fixed reference side** $L$, into which we will place any smaller box concentrically. We also fix $c,s,w,Y_0$ from Section 1. The rational intervals below are used to check inequalities. The exact identities for the packing need not hold at other points of those intervals.

In the fixed frame use $(U_0,V_0)$ for the reference center and $(U,V)$ for the actual center. For **only the five tilted tiles**, let $t$ be the tangent of the difference between the actual and reference angles. Suppressing subscripts, set

$$
\begin{aligned}
&t=\frac{\tau-Y_0}{1+\tau Y_0},\qquad r=\sqrt{1+t^2},\quad q=(r-1)/2,\\
&A(\beta)=U-U_0+t(V-\beta),\\
&B(a)=V-V_0+t(a-U).
\end{aligned}
$$

When a line crosses two opposite sides, the section midpoint has $U$ coordinate $U_0+A(\beta)$ on $V=\beta$ or $V$ coordinate $V_0+B(a)$ on $U=a$. The length exceeds the reference length of one by $2q$, possibly zero. We verify both formulas below.

### Signed projections at the corners

Set $\ell=c/s$, $n=V(N)=c-s$, $m=V(M)$ and $\Delta=s(Y-Y_0)$. Since $Y=y_C-.5$, only T and Z among the comparison points move from their reference positions, by $(\Delta,\ell\Delta)$ in the fixed frame. The six support inequalities of Lemma 2 give

<a id="eq-pts" name="eq-pts"></a>

**(4)**

$$
\begin{aligned}
 B_G(U(O))&\le0,& A_G(V(Q))&\le0,\\
 A_J(n)&\ge0,& A_I(m)&\le0,\\
 B_I(U(T))&\ge\ell\Delta,& A_K(V(Z))&\le\Delta .
\end{aligned}
$$

Let $e_i,f_i$ be the two positive unit axes of the actual tile. Use the **signed distance along the chosen normal** from its center to $Z'$. If the point has fixed coordinates $(U',V')$, then

$$
\begin{aligned}
 r_i e_i\cdot(Z'-X_i)&=U'-U_{0,i}-A_i(V'),\\
 r_i f_i\cdot(Z'-X_i)&=V'-V_{0,i}-B_i(U').
\end{aligned}
$$

For a negative axis reverse the sign of the expression. For instance IC uses $-f_I$, giving $V_{0,I}+B_I(U(T))-V(T)\ge r_I/2$, hence $B_I(U(T))\ge\ell\Delta+q_I$. Apply [(1)](#eq-six) in each row and drop $q_i\ge0$ to obtain [(4)](#eq-pts).

### Four lines for a given packing

The first line is fixed. For each other line use the sign of $t$ for the indicated tile. The **same value of $\lambda$** cuts K, J and P in one pass.

| Order | Line | Sign from | $t\ge0$ | $t<0$ |
|---|---|---|---:|---:|
| J→I | $V=n$ | fixed | $c-s$ | $c-s$ |
| I→G | $U=\mu$ | G | 2.49 | 2.87 |
| K→J→P | $U=\lambda$ | K | 1.975 | 1.86 |
| P→G | $V=\alpha$ | P | .91 | 1.13 |

<a id="cuts" name="cuts"></a>

![Figure 5. The reference packing in the U,V frame. At zero tilt difference use the nonnegative column. One line crosses K, J and P.](figures/cuts.svg)

*Figure 5. The reference packing in the U,V frame. At zero tilt difference use the nonnegative column. One line crosses K, J and P.*

To verify the choices use the table in Section 5 with $.76399\le c\le.76401,\ .64521\le s\le.64523$ and $3.8770835\le L\le3.8770836$. Each cut has distance at most $.44$ from every intended center. For example, the fixed $U$ coordinates of the centers of I and K are at most $2.92764392$ and $2.2970018$ respectively. The five tiles satisfy $-.105\le t\le.059$ and $r\le1.006$.

On $V=\beta$ put $d'=\beta-V$. Setting the projection on the first local axis equal to $\pm.5$ gives endpoint offsets $-td'\pm r/2$ in $U$. Their projections on the other axis are $rd'\mp t/2$. On $U=a$ set $d'=a-U$. The offsets in $V$ are $td'\pm r/2$ and the other projections are $rd'\pm t/2$. In either case the magnitude of the other projection is at most

$$
.44r+|t|/2\le .44\cdot1.006+.105/2=.49514<.5.
$$

Thus each line cuts two opposite sides away from their endpoints. The open section lies in the interior of the tile, and we obtain the midpoint formula and length $r$. The midpoint differs from the center by at most $.44|t|$ in the **coordinate along the section**. The perpendicular offset is at most $.44$. For each comparison the centers differ by more than $.936$ along the section, so the midpoint order is unchanged since $.936-2\cdot.44\cdot.105>0$. The reference centers differ by one in that coordinate by [(2)](#eq-pairs). Disjointness of the open sections gives

<a id="eq-levels" name="eq-levels"></a>

**(5)**

$$
\begin{aligned}
 A_J(n)+q_J+q_I&\le A_I(n),\\
 B_I(\mu)+q_I+q_G&\le B_G(\mu),\\
 B_K(\lambda)+q_K+q_J&\le B_J(\lambda),\\
 B_J(\lambda)+q_J+q_P&\le B_P(\lambda),\\
 A_P(\alpha)+q_P+q_G&\le A_G(\alpha).
\end{aligned}
$$

The same $B_J(\lambda)$ occurs in rows three and four. This cancellation is the point of cutting three tiles with one line.

<a id="closure" name="closure"></a>

## 8. Two walls and equality

### From I to G

By [(4)](#eq-pts) and [(5)](#eq-levels), $A_I(n)\ge0\ge A_I(m)$. Since $n>m$, the inequality $-t_I(n-m)\ge0$ implies $t_I\le0$. We have $U(T)>3.37>\mu$ and the slope of $B_I$ is nonpositive. The choice of $\mu$ gives $t_G(\mu-U(O))\le0$, so

<a id="eq-ig" name="eq-ig"></a>

**(6)**

$$
\ell\Delta\le B_I(U(T))\le B_I(\mu)\le B_G(\mu)\le B_G(U(O))\le0.
$$

In particular $\Delta\le0$, so $Y\le Y_0$. Combining both corner conditions on G gives

<a id="eq-combo" name="eq-combo"></a>

**(7)**

$$
B_G(\mu)+\ell^3 A_G(\alpha)\le0.
$$

Indeed, subtract the nonpositive sum $B_G(U(O))+\ell^3 A_G(V(Q))$ from the left side. The difference equals

$$
t_G\bigl(\mu-U(O)-\ell^3(\alpha-V(Q))\bigr).
$$

Use $2.620\le U(O)\le2.621$, $.986\le V(Q)\le.988$ and $\ell^3\le1.665$. For either choice of $\alpha$ we can sign the bracket as follows.

$$
\begin{aligned}
 t_G\ge0:\quad &\mu-U(O)-\ell^3(\alpha-V(Q))\\
 &\le2.49-2.620+1.665\cdot.078=-.00013,\\
 t_G<0:\quad &\mu-U(O)-\ell^3(\alpha-V(Q))\\
 &\ge2.87-2.621-1.665\cdot.144=.00924 .
\end{aligned}
$$

### K and the bottom wall

For a tilted tile let $h$ be its half-width projected on either axis of the box. Angle addition gives $hr=w+tD$ where $D=(c-s)/2$. Since $h\le.71$ and $r-1\le t^2/2$, we obtain

$$
\begin{aligned}
 h&=w+tD-h(r-1)\ge w+t\delta_t,\\
&\delta_t=D-.36t\in[.03814,.09720].
\end{aligned}
$$

Abbreviate $\delta_{t_K}$ to $\delta_K$ and similarly for P. At the reference position $y_{0,K}=w$, and in the actual packing $y_K\ge h_K$. Thus

$$
\begin{aligned}
sA_K(V(Z))+cB_K(\lambda)
 &= y_K-w+t_K(c\lambda-x_K-sV(Z))\\
 &\ge t_K(\delta_K+c\lambda-x_K-sV(Z)).
\end{aligned}
$$

Here $Z=(L-1,Y)$ and $Y=y_C-.5\ge .82$. For $k$ use the identity $U(L-1,Y_0)-k=.5$ from the reference packing in Section 1 and $Y_0=s/c$.

$$
\begin{aligned}
 V(Z)&=cY-s(L-1)\\
 &\ge .76399\cdot.82-.64523\cdot2.8770836>-1.231,\\
 k&=c(L-1)+sY_0-.5\\
 &\le .76401\cdot2.8770836+\frac{.64523^2}{.76399}-.5<2.245.
\end{aligned}
$$

If $t_K<0$, the bracket is at most $.09720+.76401\cdot1.86-2.32+.64523\cdot1.231<0$.

If $t_K\ge0$, then $V(Z)=cY-s(L-1)\le cY_0-s(L-1)\le-1.21$. Hence $V(X_K)-V(Z)\ge.198$. Since $A_K(V(Z))\le\Delta\le0$,

$$
\begin{aligned}
cx_K &\le k-s w-(.198+.038s)t_K\\
     &\le2.245-s w-.222t_K,\qquad x_K\le2.344-.29t_K .
\end{aligned}
$$

The bracket is at least $.05938+.76399\cdot1.975-2.344+.64521\cdot1.21-.07\cdot.059>0$. The product is nonnegative in both cases. Now use [(5)](#eq-levels) to get

<a id="eq-kwall" name="eq-kwall"></a>

**(8)**

$$
\begin{aligned}
0&\le A_K(V(Z))+\ell B_K(\lambda),\\
0&\le B_K(\lambda)\le B_J(\lambda)\le B_P(\lambda).
\end{aligned}
$$

### P and the left wall

Likewise $x_{0,P}=w$ and $x_P\ge h_P$ give

$$
cA_P(\alpha)-sB_P(\lambda)\ge t_P(\delta_P+y_P-c\alpha-s\lambda).
$$

If $t_P<0$, the bracket is bounded above by $.098+1.96-.76399\cdot1.13-.64521\cdot1.86<0$. If $t_P\ge0$, then $\tau_P\le.92$ gives $t_P\le.045$ and $\delta_P\ge.043$. Using $U(X_P)\ge1.767$, $x_P\ge w$ and [(8)](#eq-kwall), we find

$$
\begin{aligned}
 c y_P&\ge z_0+1+s x_P-t_P(\lambda-U(X_P))\\
 &\ge z_0+1+s w-.208\cdot.045,\qquad y_P\ge1.928.
\end{aligned}
$$

The bracket is then at least $.043+1.928-.76401\cdot.91-.64523\cdot1.975>0$. Either way,

<a id="eq-pwall" name="eq-pwall"></a>

**(9)**

$$
B_P(\lambda)\le\ell A_P(\alpha).
$$

### Putting back the extra lengths

Retain the extra lengths and set $Q_1=q_K+2q_J+q_P$, $Q_2=q_P+q_G$. Use the I→G step of $(6)$, then $(7)$, P→G, $(9)$, K→J→P, $(8)$ and $(4)$ in turn.

<a id="eq-end" name="eq-end"></a>

**(10)**

$$
\begin{aligned}
 \ell\Delta+q_I+q_G&\le B_G(\mu)\\
 &\le-\ell^3 A_G(\alpha)\\
 &\le-\ell^2 B_P(\lambda)-\ell^3 Q_2\\
 &\le-\ell^2 B_K(\lambda)-\ell^2 Q_1-\ell^3 Q_2\\
 &\le\ell\Delta-\ell^2 Q_1-\ell^3 Q_2.
\end{aligned}
$$

We have $q_I+q_G+\ell^2 Q_1+\ell^3 Q_2\le0$. Every term is nonnegative and every one of the five $q$ terms has a positive coefficient. All $q$ vanish, hence all $t$ vanish. The factor two on $q_J$ comes from comparing J twice along a single line.

Now $A_i,B_i$ are simply the two components of the center displacement. Both are nonpositive for G, and equality in $(7)$ forces both to vanish. Equality throughout $(6)$ and $(10)$ then forces $\Delta,B_I,A_K,B_K,B_J,B_P,A_P$ to vanish. The remaining terms satisfy $0\le A_J\le A_I\le0$ by $(4),(5)$. This fixes the height of C and all five tilted tiles. Equality at all six corners fixes A, B, C, D and F by [(3)](#eq-half), then the incircle argument of Section 6 fixes E.

### Why four lines?

In the reference packing restrict attention to the five specified pairs and require a **perpendicular crossing of a positive-length segment common to two sides** for each pair. J→I needs $V\le z_0+.5$ and P→G needs $V\ge v-.5$, separated by $v-z_0-1>.024$. J→P needs $U\le u-.5$ and I→G needs $U\ge u+c-s-.5$, a gap of at least $c-s>.118$. We need at least two lines in each direction under this restriction. No minimum is claimed for other methods.

### Smaller boxes and exactly eight optima

Suppose a box of side $l<L$ suffices. Embed it concentrically in $[0,L]^2$. Every center is at least $.5+(L-l)/2$ from each wall even after any symmetry of the box. Yet the proof forces the first coordinate of A to equal $.5$, a contradiction. Hence $L$ is minimal.

**Which tile gives the contradiction?** The argument above uses A (layout index 0). The proof of `lower_if` in [TriMinimum.lean](Kit/src/TriMinimum.lean) uses B (layout index 1). Both centers have first coordinate $1/2$, so neither tile can leave a positive gap at the left wall. Layout indices differ from the [slot numbers](#target).

<a id="eight" name="eight"></a>

![Figure 6. The eight distinct images of the center of I. The dotted lines are the two midlines and the two diagonals.](figures/eight.svg)

*Figure 6. The eight distinct images of the center of I. The dotted lines are the two midlines and the two diagonals.*

Even with labels forgotten we can identify the tile containing the box center in its interior. In the reference packing, the center of I is within $.0001$ of $(2.1885,1.9175)$ in each coordinate by Section 1. Each coordinate difference from the box center is less than $.28$, so the distance is less than $.5$. Thus the box center lies inside I and, by disjoint interiors, inside no other tile. Its tile center satisfies $L-x_I<y_I<L/2<x_I$. It lies on neither a midline nor a diagonal. The eight symmetries yield eight different images, and the proof accounts for every optimum.

<a id="replay" name="replay"></a>

## 9. Grouping and formal verification

### Why a group of bands still retains the true center

Consider a target band $[k/N,(k+1)/N]$ as in [Section 4](#compute). Cover several candidates in the same partner slot by a single interval $[l/N,h/N]$, with $0\le l<h\le N$, and enclose their eight center bounds in one group. A [bit-by-bit argument](Kit/src/TriMask.lean) checks coverage of every live partner sharing a row with the target. We use sixteen necessary directional tests per group. Overlap of covers causes no difficulty because a group covering the true partner suffices.

Write $g$ for the numerator difference of the band supplying the normal, so $g=1$ for the target and $g=h-l$ for the group. Let $i/N$ be an endpoint of that band, and $a/N,b/N$ the endpoints of the other band. With $Q=Ud_i$, the [integer lower bound](Kit/src/PairNat.lean) is

$$
\begin{aligned}
 D_i&=\left\lceil\frac{Q g^2}{2N^2}\right\rceil,\\
 H_{\rm in}&=Q-D_i,\\
 H_{\rm out}&=\left\lfloor\frac{Q+\min(W_{ia},W_{ib})}{2}\right\rfloor-D_i .
\end{aligned}
$$

Use $H_{\rm in}$ when the two bands have overlapping interiors. Since the endpoints lie on the same grid and the target band has width $1/N$, this means $l\le k$ and $k+1\le h$. The incircles imply a necessary distance of at least $U$ along the separating normal. In every other case use $H_{\rm out}$. Bands touching at an endpoint still have the constant signs in their interiors used in Section 4. In both cases a half-angle parameter width $g/N$ gives $1-r\le g^2/(2N^2)$. Indeed, the angular span is at most $2g/N$ and points on the unit-circle chord have distance at least $\cos(g/N)$ from the origin. The correction numerator now contains $g^2$. Lean uses unbounded natural numbers and integers.

The [directional test](Kit/src/TriQuick.lean) checks that any one of these alternatives implies membership of the target center in the specified output. It first uses rectangular bounds and then diagonal supports. In many remaining cases a [product comparison](Kit/src/TriNat.lean) certifies the same endpoint condition without division. The last 114 directions use [half-plane clipping](Kit/src/TriPlane.lean). See the [direction counts](Kit/directions.tsv).

### Reading the formal proof

1. Follow the [initial assignment](Kit/src/TriReady.lean) to the [coverage argument](Kit/src/TriRoute.lean). Every actual tile survives the applicable local tests.
2. Each update checks coverage of partners and preserves the [invariant for the real packing](Kit/src/TriMask.lean). See the [decoder](Kit/src/TriDecode.lean) and [update rule](Kit/src/TriMove.lean). The 388,359 groups cover 2,964,217 pairs.
3. Applying the [geometric theorem](Kit/src/TriMain.lean) to the [completed trace](Kit/src/TriResolved.lean) gives the [final result](Kit/src/TriFinal.lean), discharging the localization hypothesis. The [five final statements](Kit/audit/CheckFinal.lean) can be read separately.

Each of two runs compiled all 114 modules and replayed each in a separate process. All [pairs of object hashes](evidence/builds.tsv) agreed. The seven audits contain 21 type examples and 32 axiom queries. [Replay instructions](REPLAY.md) separate the auxiliary numerical checks from rebuilding the proof. Figures use approximate coordinates. The proof uses rational or real inequalities.

<a id="sources" name="sources"></a>

## 10. Sources and scope

Ahmed’s initial proof A1 and the October revision A2 that he made public are distinct documents. A2 leaves the author field blank. The accompanying source notes credit material supplied anonymously for the global framework, including the twelve marks. The bibliography in A2 also credits an anonymous contribution of geometry and certificates. The source notes do not claim separate peer review for A2. That revision already uses twelve-point coverings, movable marks, assignment analysis and weighted support inequalities for independently turned tiles. Here we give the coordinates and necessary conditions, localize by exclusions depending on the role of each tile and an integer check, then close the argument with the increase in section length. The example and the conclusions are known.

**Scale.** Section 2 of A2 takes a box of side $97/25=3.88$ and tiles of side $h>1$. Scaling the tiles to unit side gives a box of side $3.88/h<3.88$. Our computational box has side $S=3.877084$. The scaled assumptions of A2 do not include unit tiles in a box of side exactly $3.88$.

**How the proofs correspond.** P1 Clip r9 clears the half-angle denominators in the wall identity, uses signed areas to select one of two triangles and uses a product of projection differences to construct a common point. If the required mark changes after reflection, the original assignment first determines the slot. The move from the second to the first [row](#rows) changes only the tag of slot 11.

**Note.** Whether eleven marks suffice and how far twelve marks work at other side lengths are separate questions. This proof fixes twelve marks and does not assume minimality.

**S** Walter Stromquist. [Packing 10 or 11 Unit Squares in a Square](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r8/pdf/#page=2). The Electronic Journal of Combinatorics 10 (2003), #R8, pp. 1–11. §1, Lemmas 1–2, p. 2, also referring to Friedman.

**A1** Manasseh Ahmed. [Optimality of the eleven-square packing](https://github.com/Queuingtheorydotcom/11SquaresOptimal/blob/f9e0de713a0949d1bc6a0fa6b59d96edf6c3d65c/PROOF.md). 2026, f9e0de7.

**A2** Revision made public by Manasseh Ahmed. [Eleven squares: owners, support chains, and angle penalties](https://github.com/Queuingtheorydotcom/11SquaresOptimal/blob/4262f07c7723428c1725bb757ed06d0c4d28be1a/paper/eleven-squares-synthesis.tex). 8 October 2026, 4262f07, Sections 2 and 4, with the appendices on marks and walls. [Source credits and review status](https://github.com/Queuingtheorydotcom/11SquaresOptimal/blob/4262f07c7723428c1725bb757ed06d0c4d28be1a/paper/README.md), “Sources”.

**The Squares Project** [Exposition](https://squaremath.org/papers/n11-optimality-review.html), [T-060 optimality](https://squaremath.org/result/t-060.html), [T-112 uniqueness](https://squaremath.org/result/t-112.html). See also A1 and the exposition for Trump’s packing and its reconstruction by David Ellsworth.

<a id="priority" name="priority"></a>

## 11. Why turn an adjacent pair to the left?

<a id="rotate" name="rotate"></a>

![Figure 7. After the final half-turn, the R², R³ and HR examples. Slots 7 and 1 are highlighted.](figures/priority.svg)

*Figure 7. After the final half-turn, the R², R³ and HR examples. Slots 7 and 1 are highlighted.*

Center the reference packing in the tray. Keep the marks fixed and move the tiles. Write $R$ for a quarter-turn counterclockwise and $H$ for reflection across the horizontal midline. In $HR$ apply $R$ first, then $H$. The table gives the tile containing each mark in its interior. With center $X$ and axes $u,v$ from Section 1 after centering and applying the indicated symmetry, test whether both $|u\cdot(Z-X)|$ and $|v\cdot(Z-X)|$ are below $1/2$ for mark $Z$. Rational interval bounds with $.365769307604<p<.365769307605$ settle every test strictly.

| Turn | $C_0$ | $C_1$ | $C_2$ | $C_3$ | $W_0$ | $W_1$ | $W_2$ | $W_3$ | $a_0$ | $a_1$ | $a_2$ | $a_3$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Original | B | C | E | A | K | F | D | P | J | I | I | G |
| $R^2$ | E | A | B | C | D | P | K | F | I | G | J | I |
| $R^3$ | C | E | A | B | F | D | P | K | I | I | G | J |
| $HR$ | E | C | B | A | F | K | P | D | I | I | J | G |

Drop the adjacent-pair convention and the exclusions based on it. **For $R^3$**, assign $a_1$ to $I$ and leave $a_0$ spare on the left. Tile $K$ holds $W_3$ with center in $[.704608,.704609]\times[1.536287,1.536288]$, below $d$. After the final half-turn, measured in the actual box, slot 7 has horizontal coordinate in $[3.172475,3.172476]$ and slope in $[.844525,.844526]$. Both miss their targets $[3.35,3.378]$ and $[-.05,.05]$.

**For $HR$**, again assign $a_1$ to $I$ and leave $a_0$ spare. With the final half-turn, the net effect in the actual box is to exchange $x$ and $y$. Tile D in slot 7 moves to $(b,b-1)$ and its slope is zero. It meets all the bounds for F. But tile C in slot 1 moves to $(.5+Y_0,b)$. Its horizontal coordinate $1.34452527\ldots$ lies outside the target interval $[.45,.55]$ for A.

Thus **not every orientation** permitted by the relaxed rule lies in the same target windows. With $R^2$, assign $a_0$ to I and leave $a_3$ spare. Every slot then meets the target bounds. The [example checker](examples/priority.py) tests all 1,056 mark–tile combinations across eight symmetries. The last reassignment does not change the spare for $R^3$ or $HR$.
