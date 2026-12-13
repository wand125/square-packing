# Nine squares in a right isosceles triangle

[Five squares](FIVE.md) · [Illustration and summary](https://wand125.github.io/square-packing/lean-proofs.html#sqt9)

For nine squares of side $a>0$, the **minimum leg is $7a/\sqrt2$**, so the minimum hypotenuse is $7a$. Eight fixed points give a proof for all orientations, independent of the five-square result.

## Three rows and eight points

Scale to $a=1$ and put the hypotenuse of length $H$ along the horizontal axis. The triangle is given by $0\le y\le x$ and $x+y\le H$. For $H=7$ split the rectangles $[1,6]\times[0,1]$, $[2,5]\times[1,2]$ and $[3,4]\times[2,3]$ into unit squares. This gives the $5+3+1$ arrangement in [Friedman’s collection](https://erich-friedman.github.io/packing/squintan/).

Set $t=\sqrt2/2$, $k=4t-2$ and $\ell=k+t$. Every closed unit square inside the triangle of hypotenuse 7 contains at least one of these eight points. Primes denote reflection in $x=7/2$.

| Height | Points | $x$ coordinates |
|---|---|---|
| $k$ | $D,B,B',D'$ | $2,3,4,5$ |
| $\ell$ | $E,A,E'$ | $2+t,7/2,5-t$ |
| $3t$ | $Z$ | $7/2$ |

**Why boundary contact is harmless.** Suppose nine squares fit with $H<7$. Enlarge the whole packing by $7/H$, then shrink each square back to unit size about its new centre. Each closed square now lies strictly inside its enlarged copy. The nine are disjoint even at their boundaries. Two must contain the same one of the eight points, a contradiction.

## Why every square contains a point

By reflection, take the centre $P=(x,y)$ with $x\le7/2$. Choose an edge direction $(c,s)$ so $p=|s|\le c$, $c^2+p^2=1$. Then $t\le c\le1$. A displacement $(X,Y)$ from the centre stays in the square exactly when both projections

$$
 U=cX+sY,\qquad V=-sX+cY
$$

have absolute value at most $1/2$. The half-widths in $y$ and $x-y$ are $h=(c+p)/2$ and $c$. Thus $y\ge h\ge1/2$ and $x-y\ge c$. Split the proof by the height of the centre and put $w=2-k$.

### Below the first row of points · a horizontal section

Let $y\le k$. Write $d=k-y$. Since $0\le d<1/2$, the section at height $k$ contains $(x,k)$. Its length is at least 1. For $p=0$ this is immediate. Otherwise the inequalities for $U,V$ give intervals of lengths $1/c,1/p$ with centres $d/(cp)$ apart. Their overlap has length at least 1 if $d\le h-cp$. Indeed $d\le k-h$, and with $u=c+p\in[1,2t]$,

$$
\begin{aligned}
 2h-cp &= u-(u^2-1)/2\\
 &\ge 2t-1/2\ge k.
\end{aligned}
$$

For $2\le x\le7/2$ the section contains $x$ and has length at least 1. It meets one of the two consecutive integers bracketing $x$. Hence it contains at least one of $D,B,B'$. For $x<2$, use $0\le2-x\le2-c-h$ and $0\le d\le k-h\le2-c-h$. Both absolute projections of $D-P$ are at most

$$
\begin{aligned}
 &c(2-c-h)+p(k-h)\\
 &=1/2-(1-c)^2-p(c-k).
\end{aligned}
$$

This is at most $1/2$ for $c\ge k$. For $c<k$ use $p\le t$ and

$$
\begin{aligned}
 &(1-c)^2+t(c-k)\\
 &=(c-t)(c+2t-2)\ge0 .
\end{aligned}
$$

Thus $D$ belongs to the square.

### Middle, near a leg · two endpoints

Take $k\le y\le\ell$ and $x-y\le w$. Put $d=w-x+y$, $m=y-k$, $n=\ell-y$. Then $0\le d\le w-c<1/2$ and $m+n=t$. Projecting gives

$$
\begin{aligned}
 U_D &=cd-(c+s)m,\\
 V_D &=-sd-(c-s)m,\\
 U_E &=cd+(c+s)n,\\
 V_E &=-sd+(c-s)n.
\end{aligned}
$$

If both points miss, one projection at $D$ must be below $-1/2$, one at $E$ above $1/2$. They cannot use the same axis because $t(c\pm s)\le1$. For different axes the identities

$$
\begin{aligned}
 &(c-s)U_D-(c+s)V_E\\
 &=d-t(c^2-s^2)\ge-c,\\
 &(c-s)U_E-(c+s)V_D\\
 &=d+t(c^2-s^2)\le c
\end{aligned}
$$

rule out the two possibilities, respectively. Indeed $c\pm s\ge0$ and their sum is $2c$. The last bound uses $d\le w-c$ and

$$
\begin{aligned}
 &2c-t(c^2-s^2)\\
 &=2-t+2(1-c)(t(1+c)-1)\\
 &\ge2-t\ge w.
\end{aligned}
$$

### Middle, near the centre · short triangles

Take $k\le y\le\ell$ and $x-y\ge w$. The centre lies in $DBE$, $BEA$ or $BB'A$. Indeed $r=(y-k)/t$ runs from 0 to 1, and the successive horizontal positions on $DE,BE,BA$ and the symmetry axis are

$$
\begin{aligned}
 2+rt &\le 3+r(t-1)\\
      &\le 3+r/2\le7/2.
\end{aligned}
$$

Every side of each triangle has length at most 1. In particular $DE=1$, $BE^2=2-2t$, $BA^2=3/4$ and $EA=3/2-t$.

For any such triangle containing $P$, the three $U$ coordinates relative to $P$ differ by at most 1. They cannot include both a value below $-1/2$ and a value above $1/2$. Reverse the axis if necessary to make all three at least $-1/2$. Do the same for $V$. If all three vertices miss the square, at each vertex one coordinate exceeds $1/2$, so $U+V>0$. The same holds on the convex hull, yet $U+V=0$ at $P$.

### Above the middle row · three points and an angle bound

For $y\ge\ell$, consider a point $(f,g)$ with $x\le f$, $y\ge g$ and $f-g\le2t$. Both absolute projections are bounded by $c(f-g-x+y)$, which is at most $c(2t-c)=1/2-(c-t)^2$. This covers $E$ if $x\le2+t$, and $Z$ if $y\ge3t$.

In the remaining rectangle put

$$
\begin{aligned}
 I&=P-E=(i,j),\\
 J&=Z-P=(m,n),\\
 I+J&=(\alpha,\beta)\\
 &=(3/2-t,2-2t).
\end{aligned}
$$

All four components are nonnegative, so $U+V\ge0$ on both vectors. If both points miss, each vector has a projection greater than $1/2$. These must be on different axes since $\|I+J\|^2=35/4-11t<1$.

If $U(I)>1/2$ and $V(J)>1/2$, put $K=A-P=(m,-j)$. Then

$$
\begin{aligned}
 U(K)&=c\alpha-U(I)<1/2,\\
 V(K)&=V(J)-c\beta>-1/2.
\end{aligned}
$$

The difference $U(K)-V(K)$ is $(c+s)m+(c-s)j\ge0$. Thus the square contains $A$.

If $V(I)>1/2$ and $U(J)>1/2$, then $i-j=x-y-w\ge c-w$. On the other hand,

$$
\begin{aligned}
 i-j&=(c-s)U(I)-(c+s)V(I)\\
    &<(c-s)(c\alpha+s\beta)-c .
\end{aligned}
$$

The strict upper bound follows from $U(I)<c\alpha+s\beta-1/2$ and $V(I)>1/2$, because $c-s$ and $c+s$ are nonnegative with positive sum. To obtain a contradiction it remains to prove $(c-s)(c\alpha+s\beta)\le2c-w$. Put $d=\alpha-\beta=t-1/2$, $e=\alpha+\beta=7/2-3t$ and $f=2-w-\alpha=5t-7/2$. Expanding gives

$$
\begin{aligned}
 &(c-s)(c\alpha+s\beta)\\
 &=\alpha-ep^2-dcs\\
 &\le\alpha-ep^2+dcp .
\end{aligned}
$$

Squaring gives $65/92<t<43/60$. Since $2/3<c\le1$, we have $c^2\le(5c-2)/3$ and $1-c=p^2/(1+c)\le3p^2/5$. Hence

$$
\begin{aligned}
 &1+3(1-c)/5+c^2/3\\
 &\le(62-2c)/45\le27/20\le e,\\
 &2(1-c)=p^2+(1-c)^2\\
 &\le ep^2-(cp)^2/3 .
\end{aligned}
$$

Subtract the upper bound from $2c-w$. The difference is at least

$$
\begin{aligned}
 &(cp-3d/2)^2/3+f-3d^2/4\\
 &=(cp-3d/2)^2/3\\
 &\qquad +(92t-65)/16>0 .
\end{aligned}
$$

This excludes the last possibility and proves the eight-point assertion. A larger triangle contains the construction unchanged. Scaling back by $a$ proves the claimed minimum, with boundary contact allowed.

Reflection covers the other half of the triangle. Thus every square contains a marked point, so $H\ge7$ for nine unit squares. The row construction attains equality. This proof uses no numerical search, angle grid or exclusion tables.

## Related results

The short-triangle argument also appears as Lemma 3 of Erich Friedman,
[*Packing Unit Squares in Squares: A Survey and New Results*](https://erich-friedman.github.io/papers/squares/squares.html#technicallemmas),
*The Electronic Journal of Combinatorics*, Dynamic Survey DS7 (2009), §4.
In the first row between consecutive points one can also apply Lemma 2
there with $x=1$, $y=k$, after translating the left point to horizontal
coordinate 1. The centre then lies to its right or directly above it,
so the whole square lies in the first quadrant. Here $1+2k<2\sqrt2$.
The arguments given above include the endpoints and upper cases.
We make no priority claim for the arrangement or the proof.
