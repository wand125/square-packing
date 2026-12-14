# Nine squares in a domino and the minimum width at a fixed height

[Related results](README.md) · [Staggered rows](STAGGER.md) · [Four squares](FOUR.md) · [Sources and comparisons](REFERENCES.md) · [Lean proofs](../../lean/README.md)

A **domino** is a rectangle of width $2L$ and height $L$. Write $D(n)$ for the least $L$ that admits $n$ unit squares. Each square may be translated and rotated independently. The squares are closed, lie in the closed rectangle and have pairwise disjoint interiors. In particular, contact along an edge or at a vertex is allowed.

**Nine squares fit if and only if**

$$
L\ \ge\ D(9)=2+\frac{\sqrt 2}{3}=2.47140452\ldots .
$$

The packing is due to Evert Stenlund. We prove the lower bound by measuring the intervals that the squares occupy on two horizontal lines. At the critical height, four squares must lie near each wall and just one between the two rows. We then work from **both ends of one row** towards that square. A correction depending on the slope of each separating line cancels when we add the inequalities. This leaves a bound on the width needed for the middle square.

For the nine-square result alone, take $m=4$ and $H=2+\sqrt 2/3$ in Sections 1 and 2, then go straight to Section 4. Section 5 describes every optimal packing. The appendix proves the row inequality used in Section 4. The [sources](REFERENCES.md) describe the earlier chord arguments of Stromquist and others, Evan Daniel's wall and strip estimates, and how they enter this proof.

## 1. The width theorem and the construction

Let $R=\sqrt 2$ and $T=4-R$. Denote by $W_n(H)$ the smallest width of a rectangle of height $H$ holding $n$ unit squares. We impose no order on the two side lengths. For every $2\le H\le T$ the answer is

| Number of squares | Minimum width |
|---|---|
| $1$ | $1$ |
| $3$ | $2$ |
| $2m$ with $m\ge1$ | $m$ |
| $2m+1$ with $m\ge2$ | $\min(m+1,m+2+R-H)$ |

The table gives a necessary and sufficient condition since any larger width also works. For squares of side $a>0$, the minimum width at height $H$ is $aW_n(H/a)$ when $2\le H/a\le T$. The upper endpoint $T$ specifies the range proved here. We do not assert it is sharp. All terminating decimals used as bounds below are exact rationals.

We start with $2m+1$ squares, $m\ge2$, and $1+R\le H\le T$. Write

$$
g=2+R-H,\qquad 0<g\le1 .
$$

In width $m+g$, place two rows of axis-parallel squares against the floor and ceiling. Put $k$ columns against the left wall and $m-k$ against the right, for any $1\le k<m$. Fill the gap with a square at $45^\circ$ centred at $(k+g/2,H/2)$. This diamond consists of the points whose horizontal and vertical distances from its centre sum to at most $R/2$. For any point of the other squares the sum is at least $g/2+H/2-1=R/2$. The diamond also clears the four walls.

For nine squares, $H=2+R/3$ gives $4+g=2H$. If a smaller domino worked, increasing only its height to $H$ would give a packing of width less than $4+g$. We will rule this out.

## 2. Counting chords on two lines

Assume throughout Sections 2–4 that $W\le m+g$ and $W<m+1$. This covers any proposed improvement and also equality when $g<1$.

For one square let $c\ge s\ge0$ be the absolute components of a unit edge vector, in decreasing order. Put

$$
c^2+s^2=1,\qquad t=s/c,\qquad P=c+s,\qquad w=P/2 .
$$

The half-width and half-height are both $w$. A horizontal line at distance $b\ge0$ from the centre cuts the **interior** in an interval of length

$$
\ell(b)=\max\left(0,\min\left(\frac1c,\frac{P-2b}{P^2-1}\right)\right)\qquad (s>0).
$$

Indeed, up to reflection and translation the interval is given by $\lvert cx+sb\rvert<1/2$ and $\lvert cb-sx\rvert<1/2$. Intersecting the two intervals gives the formula since $P^2-1=2cs$. For $s=0$ the length is $1$ if $b<1/2$, and zero otherwise.

For $b<1/2$ we have

$$
\ell(b)\ge\min(1,R-2b). \tag{1}
$$

For the fractional term this follows from

$$
P-2b-(P^2-1)(R-2b)=(R-P)\big((R+P)(R-2b)-1\big).
$$

The second factor is positive by $(R+1)(R-1)=1$. When the right side of (1) is less than $1$, equality requires $P=R$.

### The two wall rows

Draw the lines at height $d$ above the floor and $d$ below the ceiling, where

$$
d=R-\tfrac12,\qquad Y=\tfrac32R-1 .
$$

A square belongs to the bottom row if its centre height $y$ is at most $Y'$ in the table below. It belongs to the top row if $H-y\le Y'$. All others are called middle squares. Since $2Y'<1+R$, the rows are disjoint. The last three columns will be used to estimate chords of middle squares.

| $t$ | $Y'$ | $P_0$ | $r_0$ | $j$ |
|---|---|---|---|---|
| $0\le t\le0.18$ | $4-2R$ | | | |
| $0.18<t\le0.375$ | $1.152$ | $1.161$ | $1$ | $0.344$ |
| $0.375<t\le1$ | $Y$ | $1.287$ | $1.068$ | $0.280$ |

**A bottom square occupies length at least one on the lower line.** The axis-parallel case follows from $1/2\le y\le4-2R$. For $s>0$ there are three cases.

* If $y\le d$, then $y\ge P/2$ gives
  $P-2(d-y)-(P^2-1)\ge(R-P)(R+P-2)\ge0$.
* If $d\le y\le Y$, apply (1) with $y-d\le Y-d=(R-1)/2$.
* If $Y<y\le Y'$, then $t\le0.375$, so $P^2=1+2t/(1+t^2)<1.3^2$. Also $y-d<0.258$. Hence $P^2-P<1-2(y-d)$.

The top row has the same property on the upper line. The open intervals from distinct squares are disjoint. Each row therefore has at most $m$ squares, so there is at least one middle square.

### The sum of the two middle chords

Write $E=6R-3-2H>0.31$. If the distances from a middle centre to our lines are $e,f$, then

$$
Y-d<e,f<H-d-Y',\qquad e+f=H-2d.
$$

We claim

$$
\ell(e)+\ell(f)\ge 1+E,\qquad
\ell(e)+\ell(f)>7-4R\quad\text{if }t\le0.73 .
$$

Here are the details. We call a chord *full* if it has length $1/c$.

* If $t\le0.18$, then $e,f<1/2$. Adding (1) gives at least $2R-2(H-2d)=1+E$. If either chord is full, the other exceeds $R-1$, giving a sum greater than $7-4R$.
* For $t>0.18$, $P\ge P_0$ and $1/c\ge r_0$ follow from the formulas for $P^2$ and $1/c^2=1+t^2$. The polynomial
  $P-2(T-d-Y')-j(P^2-1)$ is concave in $P$ and positive at both $P_0$ and $R$ in each of the last two rows of the table. Thus each fractional term in the chord formula exceeds $j+2(T-H)$ since $0<P^2-1\le1$. If just one chord is full, the sum exceeds $1.344+2(T-H)$, which exceeds both required bounds. Two full chords give at least $2$.
* If neither is full, both fractional terms are positive by the preceding estimates. Their sum is $2(P-H+2d)/(P^2-1)$. Subtract $1+E$ and multiply by $P^2-1$ to get
  $2(R-P)((R+P)(R-H+2d)-1)\ge0$.
  For $t\le0.73$ we also have $P\le1.3975$. The concave polynomial $2(P-T+2d)-1.3432(P^2-1)$ is positive at $1$ and $1.3975$. Thus the sum exceeds $1.3432>7-4R$.

### How many middle squares can remain?

Suppose there are $n\ge2$. On each line count the row on its own side and all middle squares. Ignore the other row. We have $2m+1-n$ row squares contributing at least one each, and the $n$ middle squares contribute at least $1+E$ each across the two lines. With $U=5R-9/2$, the total available for gaps and all excess over these bounds is

$$
0\le 2W-(2m+1+nE)\le2(H-U)-(n-2)E<0.03 . \tag{2}
$$

When $H<U$ this is impossible. In particular **nine squares at $H=2+R/3$ must split as four, four and one**. Continue at Section 4 in this case.

## 3. Ruling out two middle squares near the upper endpoint

For $U\le H\le T$, inequality (2) leaves only $n=2$ to exclude. Each middle square has chord sum at most $1+E+2(H-U)=7-4R$, so both have $t>0.73$. The two wall rows contain $m$ and $m-1$ squares, in some order.

For either middle square,

$$
c<0.808,\quad 2cs>0.952,\quad P>1.39,\quad c-s<0.22.
$$

The distance $b$ to either line satisfies $0.207<b<0.551$. Thus $(c-s)/2<b<P/2$. Both chords use the fractional formula and $0.28<\ell(b)<1.06$. Each chord midpoint differs horizontally from the square centre by less than $0.08$. To see this, the endpoints after reflection and translation as in Section 2 are $(cb-1/2)/s$ and $(1/2-sb)/c$. Averaging gives a displacement of magnitude

$$
(c-s)\lvert 1-P\ell(b)\rvert/2<0.22\cdot0.65/2<0.08.
$$

Each chord therefore contains its centre's horizontal coordinate in its interior, so the two middle squares occur in the same left-to-right order on both lines.

Consider the left one, with centre coordinate $x_0$. On each line its chord starts at $k+\varepsilon$, where $k$ counts the row squares before it. All excess over their unit lengths and all intervening gaps sum to $0\le\varepsilon<0.03$ by (2). Since

$$
0<x_0-k<0.03+0.08+1.06/2<1 ,
$$

the integer $k$ must be the same on both lines. The left endpoints differ by less than $0.03$ and the midpoints by less than $0.16$. Thus the lengths differ by less than $2(0.03+0.16)=0.38$. Start at the right wall for the right middle square and obtain the same bound.

The combined length of the two middle chords must now differ by less than $0.76$ between the lines. On each line this length equals $W$ minus its row count and a remainder in $[0,0.03)$. The row counts differ by one, so the difference exceeds $0.97$. This contradiction leaves exactly one middle square throughout the stated range.

## 4. Adding inequalities from both ends of a row

There are $m$ squares in each wall row and one middle square. Reflect vertically if necessary so that its centre is $(x_0,1+b)$ with $1+b\le H/2$. In particular $0<b\le H/2-1$. Consider the bottom row together with this square. Their centres lie between heights $1/2$ and $H/2$, a range of length less than one. Their inscribed discs give pairwise centre distances at least one. We can therefore order these squares by strictly increasing centre coordinate $x$.

### Separating lines and intercepts

Every consecutive pair admits a weakly separating line. For an elementary proof, translate both squares to the origin by their centres and call the resulting sets $P_1,P_2$. Let $p$ be the centre displacement from left to right. The set $P_1-P_2$ is a convex polygon, the convex hull of all vertex differences. If $p$ were interior, then $\lambda p\in P_1-P_2$ for some $\lambda>1$. Dividing the two points giving this difference by $\lambda$ would give an intersection of the original interiors. Hence $p$ is on or beyond a supporting edge of the polygon. A normal to that edge gives a separation of the two squares.

In the unit normal direction from left to right the centre displacement has projection at least one, by the inscribed discs. Since the vertical displacement has magnitude less than one, the normal must have a positive horizontal component. Write the separating line as

$$
X+t(V-1)=\alpha .
$$

Here $(X,V)$ denotes a point of the plane and $\alpha$ is the horizontal coordinate at height one. For a square with centre $(x,y)$ let $h(t)$ be the maximum of $(X-x)+t(V-y)$ over the square. The minimum is $-h(t)$ by symmetry. The two lines on its left and right need only separate that square from its two neighbours. No common ordering of all the lines is assumed.

For a bottom square, let $v,u$ be the incoming and outgoing line coefficients and $\alpha,\beta$ the respective intercepts. Then

$$
\beta-\alpha\ \ge\ h(v)+h(u)+(u-v)(y-1)
\ \ge\ 1+F(u)-F(v). \tag{3}
$$

The first inequality follows by evaluating the support in the two directions. The second is the **row inequality** proved in the appendix. The correction uses

$$
C=3-2R,\qquad K=12/5,\qquad
B(p)=\min(0.32p,\,0.225p+0.0425,\,C)\quad (p\ge0)
$$

and

$$
F(t)=
\begin{cases}
 B(-t)&t\le0,\\
 0&0<t\le K,\\
 -C&t>K .
\end{cases}
$$

The point of (3) is that the same correction occurs with opposite signs at the two uses of a shared line.

### The width needed for the middle square

Suppose $k$ bottom squares lie to the left of the middle square. Start at the left wall with coefficient and intercept both zero. Adding (3) gives a last intercept at least $k+F(u)$, where $u$ is the last line coefficient. From the right wall repeat the calculation in the reflected horizontal coordinate $W-X$, ending with coefficient $v$. Denote the support function of the middle square by $h_0$. It must lie between these final lines, so

$$
\begin{aligned}
x_0 &\ge k+h_0(u)-bu+F(u),\\
W-x_0 &\ge m-k+h_0(-v)-bv+F(v).
\end{aligned} \tag{4}
$$

An empty side uses its wall as the last line, with coefficient zero.

If $u,v\le K$, both corrections are nonnegative. If the chord of the middle square at height one has endpoint coordinates $x_-,x_+$, then

$$
h_0(u)-bu\ge x_0-x_-,\qquad h_0(-v)-bv\ge x_+-x_0 .
$$

They follow by taking the minimum for the left endpoint and the maximum for the right. By (1), $x_+-x_-\ge\min(1,R-2b)\ge g$.

If one coefficient exceeds $K$, the inscribed disc gives
$h_0(\pm t)\ge\sqrt{1+t^2}/2\ge(5+12t)/26$. Since $b<0.293<12/26$, the contribution on this side beyond the row count is at least

$$
M(H)=1.3-K(H/2-1)-C .
$$

If the other coefficient also exceeds $K$, it has the same lower bound. Otherwise $h_0(\pm t)\ge0.405+0.293\lvert t\rvert$ by $0.405^2+0.293^2<1/4$, so its contribution is at least $0.405$. Finally $M(H)\ge M(T)>0.405$ and

$$
M(H)+0.405-g=6R/5-339/200+(T-H)/5>0 .
$$

In either case **$W\ge m+g$**. The packing in Section 1 is optimal. For nine squares this proves the exact domino threshold.

## 5. All optimal packings in the sloping part of the odd case

Take $m\ge2$, $1+R<H\le T$ and $W=m+g$. Since $g<1$, all the counting and separation arguments apply. We show that every packing in this rectangle has the following form, up to labelling.

1. The middle square is a diamond at $(k+g/2,H/2)$, with $1\le k<m$.
2. The other squares are axis-parallel, in $k$ columns abutting the left wall and $m-k$ abutting the right. The two columns next to the gap touch the floor and ceiling.
3. In each remaining column choose independently a gap $a$ below the bottom square and a gap $a'$ above the top square, with $a,a'\ge0$ and $a+a'\le H-2$. These are all the degrees of freedom.

Indeed, a coefficient greater than $K$ in (4) would give strict inequality. Otherwise the chord must have length exactly $g$. Since $g<1$, equality in (1) requires $R-2b=g$ and $P=R$. Thus the middle centre has height $H/2$ and the square is a diamond. For this square $h_0(t)=\max(1,\lvert t\rvert)/R$. On $t\le K$ the quantity $h_0(t)-bt+F(t)$ has unique minimum $g/2$ at $t=1$. Both final coefficients in (4) must equal one. Neither side can be empty, and $x_0=k+g/2$. Reflecting vertically gives the same conclusion and the same $k$ for the top row.

A diamond of centre height $Y$ in the bottom row would occupy length $E$ on the upper line. The top row already occupies at least $m$ there, and the middle diamond occupies $g-C$. Since $E>C$, this exceeds $W$. The reflected case is also impossible.

Every row step must attain equality in (3). The appendix shows that a transition from a nonnegative input to a negative output would require just such a diamond at height $Y$ from the corresponding wall. Thus starting at either wall with coefficient zero, all coefficients remain nonnegative. Equality for nonnegative coefficients requires an axis-parallel square, input zero and, if the output is positive, contact with the floor (or ceiling after reflection). Consequently all intermediate coefficients vanish. Each intercept advances by one, and the square immediately before the last line touches the floor or ceiling. This fixes the horizontal positions as stated.

In each column the two squares have disjoint interiors exactly when $a+a'\le H-2$. Different columns have disjoint horizontal interiors. In a column away from the gap the horizontal distance alone keeps the squares clear of the diamond, and the adjacent columns work by Section 1. This proves sufficiency as well. The strict lower endpoint matters. At $H=1+R$, deleting a square from a two-row grid also gives an optimum.

**For nine squares** the three possible diamond centres are $(k+R/3,D(9)/2)$ with $k=1,2,3$. Reflection exchanges $1$ and $3$. In either type the two nonadjacent columns can move as above, with $a+a'\le R/3$ in each.

## 6. The remaining counts and heights

For $1+R\le H\le T$ every square contributes at least one in total on the two lines of Section 2, without any width assumption. Thus $2m$ squares require $2W\ge2m$. Two rows of $m$ attain the bound. For $2\le H<1+R$, enlarge the height to $1+R$ to obtain the lower bounds for even counts and for odd counts at least five. Axis-parallel grids, deleting one square when needed, attain them at the original height. One square needs width one by projection.

For three squares suppose $W<2$. Put $\eta=1-W/2>0$ and $\varepsilon=\min(0.01,\eta/5)$. Mark $(W/2,1-\varepsilon)$ and its reflection in the horizontal midline. Each square contains one of these points in its interior. To see this, let $X,V$ be the absolute horizontal and vertical distances of its centre to the nearer point. Containment in the rectangle gives

$$
X\le1-w-\eta,\qquad
V\le\max(1-w-\varepsilon,1-1/R+\varepsilon).
$$

The second bound uses $H/2\le2-1/R$. If $s<1/4$, then $w\le0.625$ and $V<1-w$. If $s\ge1/4$, then $V\le1-w+\varepsilon$ and $s\eta\ge5\varepsilon/4>c\varepsilon$. In either case $cX+sV$ and $sX+cV$ are both strictly less than $2w(1-w)\le1/2$. This proves the claim. Two marks cannot serve three disjoint interiors, and width two suffices by deleting a square from a two-by-two grid.

## Appendix. The row inequality

We prove the second inequality in (3) for every pair of real coefficients $v,u$ and every $w\le y\le Y'$. We also record the equality conditions needed in Section 5. Write $\delta=Y-1$ and $a=0.32$. The function $B$ is nondecreasing and concave with $B(0)=0$. In particular $B(x+y)\le B(x)+B(y)$ for nonnegative $x,y$, by applying concavity to $x$ and $y$ as fractions of $x+y$. The function $F$ is nonincreasing.

### A. Two support estimates

For an axis-parallel square $h(x)=(1+\lvert x\rvert)/2$. Otherwise choose a unit edge vector in the first quadrant, and write it as $(1,p)/r$ with

$$
p>0,\qquad r=r(p)=\sqrt{1+p^2},\qquad q=(1-p)/r .
$$

Here $p$ is unrestricted and $t=\min(p,1/p)$ in the table of Section 2. The half-width is $w=(1+p)/(2r)$. Maximising at a vertex gives, for $x\ge0$,

$$
h(\pm x)=\max(w\mp qx/2,\,\pm q/2+wx).
$$

The positive breakpoint is $p$ and $h(p)=r/2$. Reflection changes $p$ to $1/p$.

First, for every real $x$,

$$
h(x)-\lvert x\rvert(1-w)\ge1-w,\qquad
h(x)+\lvert x\rvert(1-w)\ge w . \tag{5}
$$

It suffices to check $x\ge0$. For a tilted square the excess in the first inequality at $0$ and $p$ is $2w-1$ and $(1+p-r)^2/(2r)$ respectively. Both are positive. Beyond $p$ its slope is $2w-1\ge0$. In the second inequality the left side starts at $w$ with slope $1-1/r\ge0$, and its slope never decreases. For an axis-parallel square (5) is immediate.

Second, put

$$
A(p)=r(p)/2+(1+p)/(2r(p))-1.
$$

For coefficients of the same sign, allowing zero,

$$
h(u)+h(v)\ge1+A(\lvert u-v\rvert). \tag{6}
$$

By reflection and exchange take $0\le u\le v$, with $z=v-u$. Let the unit edge direction vary in the first quadrant. The support sum is linear in the two components on each sector cut out by slopes $0,u,v,\infty$. Indeed each support is half the sum of the absolute projections of the two unit edge vectors onto $(1,u)$ or $(1,v)$. Within a sector the signs are fixed. Each unit vector there is a nonnegative combination of the two boundary unit vectors with coefficient sum at least one, by the triangle inequality. It suffices to check the boundary directions.

For an axis-parallel square and for slope $u$ the respective sums are $1+(u+v)/2$ and $r(u)+z(1+u)/(2r(u))$. Both are at least $1+z/2\ge1+A(z)$. The last inequality follows from $2r(z)A(z)=z+(r(z)-1)^2$ and $r(z)-1\le z$.

At slope $v$ the sum is $r(v)+z(1-v)/(2r(v))$. Write $r=r(v)$ and $s'=r(z)$. Subtracting $1+A(z)$ and multiplying by $2rs'$ gives

$$
\big(2rs'-z(1-z)\big)(r-s')-zs'(v-z)\ge0 .
$$

Indeed $rs'\ge1\ge z(1-z)$ and $2r(r-s')=(v+z)(v-z)+(r-s')^2\ge2z(v-z)$. This proves (6).

We will need the strict estimate

$$
A(p)>\delta p+B(p)\qquad(p>0). \tag{7}
$$

For $\lambda>0$, rearranging $A(p)>\lambda p$ and squaring positive sides reduces it to

$$
4(1-2\lambda)+(1-4\lambda^2)(p+p^3)+(2-8\lambda)p^2>0 .
$$

For $0<p\le0.66$ use $\lambda=0.442$. The cubic is concave on this interval and positive at both endpoints. For $p\ge0.66$ use $\lambda=0.382$. Up to $1$ use $p^2\le p$ to get a positive lower bound. For $p=1+x$ with $x\ge0$ the polynomial becomes

$$
0.720608-0.446784x+0.192912x^2+0.416304x^3 .
$$

The first three terms form a positive quadratic by its negative discriminant. Now $\delta<0.122$, $B(p)\le\min(0.32p,C)$ and $C<0.1716=0.26\cdot0.66$ give (7).

### B. The case $u\ge v$

The left side $h(v)+h(u)+(u-v)(y-1)$ is smallest at $y=w$. For coefficients of the same sign use each part of (5) once, subtracting the term with larger absolute coefficient and adding the smaller. This gives at least one, enough since $F(u)\le F(v)$. When $0\le v\le u$, equality requires an axis-parallel square. The expression then equals $1+v+(u-v)(y-1/2)$, so equality forces $v=0$ and, if $u>0$, also $y=1/2$.

For $v=-m\le0\le u$ we use $m$ locally as a real variable. The required inequality is

$$
h(-m)-m(1-w)+B(m)+h(u)-u(1-w)\ge1+F(u).
$$

For a tilted square write $-p$ for its negative breakpoint, so its positive breakpoint is $1/p$. The part depending on $m$ is concave on $[0,p]$ and nondecreasing thereafter. Test $m=0,p$. For an axis-parallel square it suffices to test zero. At zero (5) proves the result.

Take $m=p$. The part depending on $u$ on the left takes its minimum at $0$ or $1/p$. At zero (5) suffices. At $1/p$ the left side excluding $B(p)$ equals $1-Q(p)$, with

$$
Q(p)=\frac{1+p-r}{1+p+r}=\frac{2p}{(1+p+r)^2},\qquad r=r(p).
$$

Since $1+p\le Rr$ we have $Q(p)\le C$. This handles all $u>K$, where $F(u)=-C$, by bounding over the whole nonnegative half-line.

For $p\ge5/12$ we have $Q(p)\le B(p)$. Indeed $Q(p)/p$ is decreasing and equals $0.32$ at $5/12$. For $b=0.225p+0.0425$ the inequality $Q(p)\le b$ is automatic if $b\ge1$. Otherwise compare $(1+b)r$ with $(1-b)(1+p)$. The difference of their squares, expressed in $x=p-0.4$, is

$$
0.012755+0.2751875x+1.99025x^2+0.79875x^3>0.
$$

The remaining case is $p\le5/12$ and $u\le K$. Since $K\le1/p$, test $u=0,K$ by linearity. At $K$ the compensation needed is $L+p-(L+p+p^2)/r$ with $L=1+K$. This is at most $B(p)=ap$ because

$$
(L+p+p^2)^2-\big(L+(1-a)p\big)^2(1+p^2)
=\frac{p(5-12p)(272+125p-28p^2)}{625}\ge0.
$$

### C. The case $u<v$ and $y\le Y$

The expression is now smallest at the upper end, so take $y=Y$. First dispose of $v>K$ by an estimate also valid for Section D. For $0\le z\le C$,

$$
h(v)-zv+h(u)+zu\ge1.3-KC+0.46>1+2C.
$$

Indeed $h(v)\ge(5+12v)/26$ and $h(u)\ge0.46+0.18\lvert u\rvert$ by the inscribed disc, with $C<0.18$. This gives strict inequality even for the largest possible correction difference.

Take $v\le K$ and $z=\delta$. For coefficients of the same sign, (6) and (7) give a strict bound because $F(u)-F(v)\le B(v-u)$. The remaining case $u=-m<0\le v$ calls for

$$
h(-m)-\delta m+h(v)-\delta v\ge1+B(m).
$$

The part in $v$ on the left takes its minimum at zero or the positive breakpoint $p$ (only zero in the axis-parallel case). At zero the same-sign argument is strict. It suffices to check $v=p$, even if $p>K$, as we are bounding the left side.

If $q/2\le\delta$, the $m$ part has a minimum at $1/p$. With $z=p+1/p\ge2$, the left side there is

$$
\sqrt{z(z+2)}/2-\delta z\ge R-2\delta=1+C .
$$

To see this, square the inequality $\sqrt{z(z+2)}\ge2R+z-2$ and use $z\ge2$. Equality in our bound requires $p=1$.

If $q/2\ge\delta$, then $p\le1$ and the left side minus one is at least

$$
A(p)-\delta p+m(q/2-\delta).
$$

We have $A(p)-\delta p>(1-q)/4$. Since $\delta<1/8$, it suffices to show $5+p+2p^2\ge(5+p/2)r$. The difference of the squares is $p(17(1-p)+3-4p^2+15p^3)/4\ge0$, as seen by splitting at $p=1/2$. For $m\le1/2$ the displayed lower bound thus exceeds $m(1/2-\delta)$. For $m\ge1/2$ it exceeds $(1/2-\delta)/2$. Both suffice since $B(m)\le\min(0.32m,C)$.

It follows in particular that a step from $v\ge0$ to $u<0$ can attain equality only for a diamond at $y=Y$. The height is forced because $u-v<0$.

### D. The case $u<v$ and $Y<y\le Y'$

Set $z=y-1\le C$. For $v>K$ use Section C. For an axis-parallel square and $v\le K$, use $\lvert u\rvert+\lvert v\rvert\ge v-u$ and $1/2-z>a$. Hence take $v\le K$ and $0<t\le0.375$. Write $r=r(t)$ and $q=(1-t)/r$, so $q/2>0.29>z$.

First we show $A(t)-zt>at$. If $t\le0.18$, then $2rA(t)=t+(r-1)^2$ and $r-1\le t^2/2$ give $A(t)/t\ge1/2-t^2/4>a+C$. For the other range $t\le0.375$, $z\le0.152$. Use $r-1\ge0.45t^2$ and

$$
\begin{aligned}
0.056-0.472t^2+0.2t^3
&=0.000171875\\
&\quad +(0.375-t)(0.148875+0.397t-0.2t^2)>0 .
\end{aligned}
$$

Thus $0.944r-1<0.2t^3$ and $(r-1)^2\ge0.2t^4$, giving $A(t)>0.472t$ as required.

Write $B_-(x)=B(\max(0,-x))$ and define

$$
L(x)=h(x)+zx-B_-(x),\qquad G(x)=h(x)-zx+B_-(x).
$$

Since $u<v\le K$, we need $L(u)+G(v)>1$. Write $h_+$ for the support function in Section A with positive breakpoint $t$. We consider both orientations.

* For $h(x)=h_+(-x)$, both $L$ and $G$ are at least $w$ at nonnegative arguments. As $p$ increases from zero, $L(-p)$ decreases to $p=t$ and then increases because $w-z>a$. Also $G(-p)$ is concave up to $t$ and increasing afterwards. It follows that $L(u)+G(v)\ge\min(r,1+A(t)-zt-B(t))>1$.
* For $h(x)=h_+(x)$, $G$ is smallest at $t$. On nonnegative arguments $L$ is also smallest at $t$, giving a sum at least $r>1$ if $u\ge0$. If $u=-p<0$, the sum minus one is at least
  $A(t)-zt+p(q/2-z)-B(p)$.
  Put $M=0.53$. Since $1-q\le t+t^2/2$ and $a>M(1+0.375/2)/2$, we have $at>M(1-q)/2$. Hence the expression before subtracting $B(p)$ exceeds $\min(p,M)(1/2-z)$, by splitting at $p=M$. Both $1/2-z>a$ and $M(1/2-z)>C$ hold, which finishes the estimate.

This completes (3) in all cases and proves the equality conditions used in Section 5.

## Formal statements

The [width proof](../../lean/width/DomAll.lean) proves the table for every positive count and any square side $a>0$, including the upper endpoint $4-\sqrt2$ in units of $a$. The [domino theorem](../../lean/width/DomFinal.lean) gives both the equivalence and the attained minimum for nine squares. The [ten-square theorem](../../lean/width/DomResult.lean) gives $D(10)=5/2$.

The [formal classification](../../lean/equality/EqClass.lean) proves both directions for $1+\sqrt2<H\le5\sqrt2/2-1$ in unit-square coordinates, including the full nine-square case. For $5\sqrt2/2-1<H\le4-\sqrt2$ the **classification** rests on Section 5 of this hand proof. The minimum-width theorem is formalised throughout. See [reproduction instructions](../../lean/README.md).
