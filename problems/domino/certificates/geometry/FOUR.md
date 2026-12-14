# Four squares in a domino

[Related results](README.md) · [Earlier seven-point proof](../n4/PROOF.md) · [Sources](REFERENCES.md) · [Lean proofs](../../lean/README.md)

Let $D(4)$ be the least $H$ for which four unit squares fit in a rectangle of width $2H$ and height $H$. Any rotations are allowed and interiors must be disjoint. Then $D(4)$ is the largest real root $v$ of

$$
5v^3+8v^2-32v-4=0,\qquad
1.930283306714<v<1.930283306715 .
$$

Evert Stenlund's packing was recorded in June 2010. This repository's [earlier proof](../n4/PROOF.md) uses seven points of weight $1/2$ and two independent checkers. The proof here takes a different route. It applies Evan Daniel's necessary condition for four squares in a rectangle and minimises the resulting one-variable expression by factorisation. We also give explicit coordinates for equality.

## The geometric input

We use Daniel's [four-square lower bound](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/Rect4.lean#L252-L259). If four unit squares pack a rectangle of height $H<2$ and width $W<4$, there exist $C,S>0$ with $C^2+S^2=1$ such that

$$
2C(S-C)+2(1+C+S-H)+C^2H\le SCW . \tag{1}
$$

Here $(C,S)$ is parallel to a separating line of the two middle squares, after a possible reflection. This reduction applies to arbitrary packings. It does not require the two end squares in the given packing to be upright.

Here is how the reduction works. The centre heights span less than one, so the order by horizontal coordinate and the separating lines exist as in Section 4 of the [width proof](PROOF.md). In the constraint on its neighbour we can replace the leftmost square by an upright corner square. Indeed, for a separating normal $(1,t)$ the right support of the end square is at least $w(1+\lvert t\rvert)+h(t)+\min(0,tH)$ with the notation of that proof. Its inequality (5) bounds this below by $1+\lvert t\rvert+\min(0,tH)$, attained by an upright square at the bottom left or top left. Reflect for the other end.

The nontrivial geometric step is Daniel's [one-square estimate](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/Rect4.lean#L114-L153), including his [two-angle inequalities](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/Rect4Core.lean). Write the middle line as $Sx-Cy=X$, where $S>0$, $C\ge0$ and $C^2+S^2=1$. For the square to its left, constrained by the left corner square, the estimate gives

$$
X\ge 2S-C(H-1)
\quad\text{or}\quad
CX\ge C(S-C)+1+C+S-H.
$$

After a half turn the same alternatives hold for $X'=SW-CH-X$. If $C=0$ the second alternative is impossible since $S=1$ and $H<2$. The first would give $W\ge4$ on adding, so $C>0$. Each of $X,X'$ is at least the smaller of the two bounds. If the first were smaller or equal, adding would again give $W\ge4$. Thus both satisfy the second, and adding gives (1). The accompanying formal proof includes Daniel's geometric lemmas and his [construction](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/Rect4.lean#L325-L334).

## A polynomial minimum

Take $W=2H$ with $H<2$ and set $t=S/(1+C)$. Then $0<t<1$, $C=(1-t^2)/(1+t^2)$ and $S=2t/(1+t^2)$. Substitution in (1) gives $H\ge N(t)/D(t)$, where

$$
N(t)=2(1+2t-t^2)(1+t)^2,\qquad
D(t)=(1+2t-t^2)^2+4t^2>0 .
$$

Let $P(r)=r^3-5r^2-r+1$. There is a root $0.36<r<0.37$ by the signs at the endpoints. It is the only root in $[0,1]$, since for $0\le a<b\le1$,

$$
P(b)-P(a)=(b-a)(a^2+ab+b^2-5(a+b)-1)<0.
$$

Define

$$
\begin{aligned}
v&=(-3r^2+11r+6)/5,\\
Q_0&=(7r^2-39r+16)/5,\\
Q_1&=2(3r^2-16r+9)/5,\\
Q(t)&=(1-t)Q_0+tQ_1+(2+v)t(1-t).
\end{aligned}
$$

The interval for $r$ gives $1.9<v<2$ and $Q_0,Q_1>0$. The key identity is

$$
N(t)-vD(t)=(t-r)^2Q(t).
$$

Indeed the left side minus the right side expands to
$P(r)(-3rt^2+4rt-7r+6t^3-12t^2+16t+4)/5$.
Thus $N(t)/D(t)\ge v$ with equality only at $t=r$. This proves $H\ge v$, also immediate when $H\ge2$.

For $F(x)=5x^3+8x^2-32x-4$ one obtains

$$
F(v)=-P(r)(27r^3-162r^2+72r+556)/25=0 .
$$

For $y>x\ge1.9$ the difference
$F(y)-F(x)=(y-x)(5(y^2+xy+x^2)+8(y+x)-32)$ is positive. Hence $v$ is the largest real root. Direct rational substitution gives opposite signs at the two decimal endpoints above.

## The packing at equality

For a direct check of Stenlund's configuration use the coordinates of the [earlier certificate](../n4/PROOF.md). Set $c=(1-r^2)/(1+r^2)$ and $s=2r/(1+r^2)$. Put an upright square $A=[0,1]\times[v-1,v]$ in the top left corner. From the point $(2c,0)$ draw a square $B$ with edge vectors $(-c,s)$ and $(s,c)$. Take the other two squares to be the half-turn images of $A,B$ about $(v,v/2)$.

The bounds on $r$ imply $0<c<0.78$ and $0<s<0.66$. Thus $B$ lies between $x=c$ and $x=2c+s<2v-1$, and between $y=0$ and $y=c+s<v$. This also separates it from the right upright. The two uprights have disjoint horizontal interiors.

The remaining separations use

$$
1-2c^2=-c+s(v-1),\qquad
2cs+1=v(s+c/2).
$$

Both follow by substitution and $P(r)=0$. The first equates the maximum of $-cx+sy$ on $B$ with its minimum on $A$. The second equates the maximum of $sx+cy$ on $B$ with its value at the centre of the rectangle. Thus $B$ and its half-turn image lie on opposite sides of that line. The other contacts follow by symmetry. This proves attainment.

## What the two proofs use

The previous certificate checks that every closed unit square in the optimal domino contains points of total weight at least one. If a smaller domino held four squares, scaling it up to the optimal size and shrinking each enlarged square back about its centre would give four pairwise disjoint closed unit squares. Their total captured weight would be at least four, exceeding the available $7/2$.

The [Lean theorem](../../lean/four/D4Final.lean) `DominoFour.dn4` instead uses the rectangle result and the univariate calculation above. The [source notes](REFERENCES.md) give the chronology and credit for both arguments. See the [Lean instructions](../../lean/README.md) for the upstream sources and MIT licence.
