# The two corner inequalities for five squares

This note proves the corner lemma of [the five-square theorem](FIVE.md).
Use the same notation with $q=\sqrt3/2$, $\delta=1-q$ and $H<2+2q$. An inner
unit square $P$ has bottom, left and right clearances $X,Y,Z<1$,
and its sum of three normal half-widths is $1+q+e$. Thus

$$
 X+Y+Z+e<1+q
$$

We will prove (4) of the theorem for angles from $30^\circ$ to
$90^\circ$ if $O_y$ is present, and for smaller angles if both
$O_y$ and $O_z$ are present. Here $O_z$ lies near the left end of
the base, and $O_y$ near the right end.

## 1. What separation requires

Use coordinates $(D_y,D_x)$. In the reference position both of
these clearances vanish. For an edge direction
$(c,t)=(\cos\varphi,\sin\varphi)$ in the first quadrant put

$$
 p=p(c,t)=c/2+qt,\quad d=d(c,t)=qc-t/2 .
$$

The vertices in these coordinates, as in [the hexagon lemma](HEX.md),
are as follows.

| Range | Reference vertices |
|---|---|
| $d\ge0$ | $(0,c),(p,0),(p+d,t),(d,c+t)$ |
| $d\le0$ | $(0,c+t),(-d,c),(p-d,0),(p,t)$ |

Suppose $O_z$ is present and $0\le X<\delta$. Let $m,n$ be the bottom
and left clearances of $O_z$ and $e_O$ its half-width excess. Then

$$
 m+n+e_O<q,\qquad X+Y\ge q,\qquad n<Y.
$$

The first bound follows from its right clearance being at least 1.
If $X+Y<q$, the two squares violate (1) of the hexagon lemma.
If $Y\le n$, the differences of the two individual clearances and of
their sums all have absolute value less than $q$. Indeed $X<\delta$,
$m,n<q$ and $X+Y-m-n\le X<q$. This proves the other two assertions.

Take a separating projection $A D_y+B D_x$ directed from $O_z$ to
$P$. Then $A>0$. Otherwise $A(Y-n)\le0$ and $|X-m|<q$, so
$A(Y-n)+B(X-m)$ falls strictly short of
$q\max(|A|,|B|,|A-B|)$, contradicting [§4 of the hexagon lemma](HEX.md).

Divide by $A$ and put $\lambda=B/A$. Let $U$ be the maximum of
$D_y+\lambda D_x$ on the reference position of $O_z$, and $V$ its
minimum on that of $P$. Separation gives
$n+\lambda m+U\le Y+\lambda X+V$. Dropping $n\ge0$ yields

$$
 U\le Y+\lambda(X-m)+V \tag{7}
$$

For the other end of the base use $O_y$, replace $Y$ by $Z$, and
replace the orientation $(c,t)$ of $P$ by $(t,c)$.

## 2. Lower estimates for the maximum on the outer square

### Nonnegative slopes

For $\lambda\ge0$ we can drop $-\lambda m$ as well.
We claim that for every orientation,

$$
 U\ge
 \begin{cases}
  1+(2q-1)\lambda & 0\le\lambda\le1/2,\\
  q+\lambda & 1/2\le\lambda\le1,\\
  1+q\lambda & 1\le\lambda .
 \end{cases} \tag{8}
$$

As in [§3 of the hexagon lemma](HEX.md), the minimum over orientation
can occur only at $0^\circ$, $60^\circ$ or when a square edge is
parallel to the normal. Indeed the maximum is nonnegative and concave
between these changes of formula. Normalize the coefficients by
$A>0$, $B=\lambda A$, $A^2-AB+B^2=q^2$. The unit normal then has
ordinary coordinates $(A,(B-A/2)/q)$.

For $0\le\lambda\le1/2$, the three values of $U$ in the stated order are

$$
 q+1/2,\qquad 1+q\lambda,\qquad
 \frac{1+(q-1/2)\lambda}{\sqrt{1-\lambda+\lambda^2}} .
$$

The first two dominate $1+(2q-1)\lambda$ directly. For the third
compare squares of the positive expressions. After clearing the
denominator, the difference is

$$
 4(1-q)\lambda(1/2-\lambda)
 \{\lambda^2+(1/2+2q)\lambda+1\}\ge0.
$$

For $1/2\le\lambda\le1$ the three values are
$q+\lambda$, $1+q\lambda$ and $q/A+B$. The second exceeds or equals
the first by $(1-q)(1-\lambda)$. The third differs from the first by
$(1-A)(q-B)/A\ge0$, since $A\le1$ and $B\le q$.
For $\lambda\ge1$ exchange the walls, apply the preceding cases to
$1/\lambda$ and multiply by $\lambda$. For $\lambda\ge2$ use
$\lambda+2q-1\ge1+q\lambda$.

### Negative slopes

Put $\lambda=-r$ with $r\ge0$. Because $m\le q-e_O$, (7) gives

$$
 U+r e_O\le Y+qr+V
$$

We shall use both inequalities

$$
 U+r e_O\ge q\quad(r\ge0),\qquad
 U+r e_O\ge1-\delta r^2\quad(0\le r\le1). \tag{9}
$$

In this subsection $(c,t),p,d,e$ refer to the outer square.

**From $0^\circ$ to $30^\circ$.** The vertices give
$U\ge\max(p,p+d-rt)$. For $t>0$ we have $0\le e\le t$.
After adding $re$ this piecewise linear lower bound is minimized
at $r=d/t$. There

$$
 de-t(q-p)=(1-qc-t/2)(q-d)\ge0
$$

proves the first estimate. For $t=0$ use $U\ge p+d$ directly.
For the second, $p+d\ge q+1/2$ by its values at the two ends of this
arc, and $t\le1/2$. Thus it suffices to note

$$
 q+1/2-r/2-(1-\delta r^2)=(1-r)(q-1/2-\delta r)\ge0
$$

for $0\le r\le1$.

**From $30^\circ$ to $60^\circ$.** The vertex $(p,0)$ gives $U\ge p\ge q$.
Put $u=qc+t/2$. Here $e=p+u-1-q$ and $q\le p,u\le1$.
Using $p^2+d^2=1$ and expanding gives

$$
 \begin{aligned}
 (1+q)e-d(t-d)&=(p-q)(1-p)+(u-q)(1-u)\ge0,\\
 (1+q)(p-1)&\ge-d^2,\\
 1/4-dt&=(qt-c/2)^2 .
 \end{aligned}
$$

For the middle line, $1+q\le1+p$ and $p-1\le0$.
Multiply the middle inequality by $t^2$ and use the first in the
term containing $e$ to get

$$
 (1+q)\{(p-1)t^2+dte+\delta d^2\}
 \ge d^2(1/4-dt)\ge0 .
$$

Consequently $p+r_0 e\ge1-\delta r_0^2$ at $r_0=d/t\in[0,1]$.
For $r\ge r_0$ the left side increases weakly and the right side
decreases. For $r\le r_0$ use the vertex $(p+d,t)$. The expression
$p+d-rt+re-1+\delta r^2$ decreases on $[0,r_0]$, since
$t\ge1/2$ and $e+2\delta\le3\delta<1/2$.

**From $60^\circ$ to $90^\circ$.** The vertex $(p-d,0)$ gives
$U\ge p-d\ge1$, where the last inequality follows at both arc endpoints.

## 3. Left clearance of the inner square

Return to the orientation of $P$, assuming $O_z$ is present and
$X<\delta$. First take $0^\circ\le\varphi\le60^\circ$ with
$X\le1-c$.

**Nonnegative slope.** Since $V\le\min(\lambda c,p)$, (7) and (8) imply

$$
 X+Y\ge1\quad\text{or}\quad Y+X/2\ge q+(1-c)/2 . \tag{10}
$$

In fact for $0\le\lambda\le1/2$ we have
$Y\ge1+\lambda(2q-1-c-X)$, and the smaller endpoint value suffices.
For $1/2\le\lambda\le1$ use $Y\ge q+\lambda(1-c-X)$.
For $\lambda\ge1$ note that $c+p\le2q$ by Cauchy–Schwarz.
If $c\ge q$, then $V\le p\le q$. If $c\le q$, then
$2V\le\lambda c+p\le(\lambda+1)q$. In either case $X<\delta<q/2$
gives $V\le\lambda q-(\lambda-1)X$ and hence $X+Y\ge1$.

**Negative slope.** We have $V\le\min(-rc,d-r(c+t))$.
For $0^\circ\le\varphi\le30^\circ$ we obtain $Y\ge c$. Indeed for
$r\le1$ the bound is $Y\ge1-(q-c)r-\delta r^2$. The concave quadratic
has endpoint values $1,c$. For $r\ge1$ we obtain
$Y\ge q+(c-q)r\ge c$.

For $30^\circ\le\varphi\le60^\circ$, put $r_0=d/t$. We have

$$
 Y\ge1-(q-c)r_0-\delta r_0^2 . \tag{11}
$$

Up to $r_0$ the same quadratic is decreasing. On $[r_0,1]$ change
to $V\le d-r(c+t)$, giving a lower bound with derivative
$c+t-q-2\delta r>0$, as $c+t\ge q+1/2$ on this arc. For $r\ge1$
the first bound in (9) gives a line of slope $c+t-q>0$, agreeing
at $r=1$. Thus the weakest bound is at $r_0$.

Finally, for $60^\circ\le\varphi\le90^\circ$ a negative slope yields
$Y\ge1$, using $V\le-r(c+t)$ and $c+t\ge1$ in (9). This last
estimate does not require $X\le1-c$.

## 4. Middle inclinations need only the right corner

Suppose $30^\circ\le\varphi\le60^\circ$ and $O_y$ is present.
By the hexagon lemma $X+Z\ge q$, since the sum of these two clearances
for $O_y$ is less than $q$. Hence $Y+e<1$. We have

$$
 e=(q+1/2)(c+t)-(1+q),\qquad
 et-(q-c)d=(1-qc-t/2)(q-t)\ge0 . \tag{12}
$$

Here $qc+t/2\le1$ by Cauchy–Schwarz. If $X\ge\delta$, we get (5)
from $(1-c-X)d\le(q-c)d\le et<(1-Y)t$.

For the rest of this section assume $X<\delta$. Reflect in the
vertical symmetry axis and **write $(c,t)$ for the new orientation**.
The original orientation is $(t,c)$ and $e$ is unchanged. Put

$$
 r=\frac{d(c,t)}{t},\qquad s=\frac{d(t,c)}{c},\qquad
 0\le r,s\le1,\quad 2rs+r+s=1.
$$

To get (5) for the original orientation it is enough to prove
$Y<1-(1-t)s$. As $X+Y+Z+e<1+q$, it suffices to prove

$$
 (X+Z)+1-(1-t)s+e\ \ge\ 1+q \tag{13}
$$

We may use §3 at the right corner because $X<\delta\le1-c$.
This gives three alternatives.

1. If $X+Z\ge1$, (12) applied with $c,t$ exchanged gives
   $e\ge(q-t)s$. The left side in (13) is at least $2-\delta s\ge1+q$.
2. If $X+Z\ge q+(1-c)/2$, substitute this bound and subtract
   the right side of (13). The result is $q(1-c)(1-t)/c\ge0$.
3. Otherwise $X+Z\ge1-(q-c)r-\delta r^2$. Put $D=q/t,\ E=q/c$. Then

$$
 D=(r+1/2)c+qt,\qquad E=(s+1/2)t+qc,\qquad
 D^2=r^2+r+1,\quad (2r+1)E=2qD .
$$

The required estimate reduces to $D+E\ge 2q+qr+\delta r^2+s$.
Indeed $rc+st+e=D+E-1-q$ by substitution. Multiply the
estimate by $2r+1$, substitute $(2r+1)s=1-r$ and compare squares.

$$
 \begin{aligned}
 &\{(2r+1+2q)D\}^2-\{(2r+1)(2q+qr+\delta r^2)+1-r\}^2\\
 &\quad=\frac{r(1-r)(2r+1)}{4}
 \big\{(14-16q)r^3+(9-8q)r^2+(40q-31)r+24q-20\big\}.
 \end{aligned}
$$

All four coefficients in braces are positive and both original sides
are nonnegative. This proves (13). For $\varphi\ge60^\circ$ the
leftmost vertex alone suffices as in [§3 of the proof](FIVE.md).

## 5. Small inclinations and the right corner

Return to the original orientation $(c,t)$ and suppose
$0^\circ\le\varphi\le30^\circ$, so $q\le c\le1$ and $0\le t\le1/2$.
When $X+c\ge1$ the vertex $F$ suffices. Take $X<1-c\le\delta$ and put

$$
 k=c/2-qt\ge0,\qquad
 K_1=\frac q c,\qquad K_2=1-\frac{k}{c}(c+t-q),\qquad
 K=\min(K_1,K_2).
$$

We have $0\le K\le1$ since $0\le k/c\le1/2$ and $c+t-q\le1/2$.
We claim that $O_y$ forces

$$
 Z+X/2\ge K \tag{14}
$$

At the right corner the orientation becomes $(t,c)$, so the vertices
give

$$
 V\le\min\{\lambda(c+t),k+\lambda t\}
$$

If $\lambda\le0$, §3 gives $Z\ge1$. If $\lambda\ge1$, (7) and (8) give

$$
 Z+X/2\ge1+q-t-k-X/2+(\lambda-1)(q-t-X)\ge1.
$$

Here $t+k=c/2+\delta t\le(1+\delta)/2$ and $X<\delta$.

For $1/2\le\lambda\le1$ we get

$$
 Z+X/2\ge q+1/2-k-t/2+(\lambda-1/2)(1-t-X)
 \ge q+1/2-k-t/2 .
$$

The last expression is at least $q/c$. This is equivalent to
$(q/c-1/2)(1-c)\le(q-1/2)t$, which follows from
$1-c=t^2/(1+c)\le t/\{2(1+q)\}$.

It remains to prove $U\ge K+V$ for $0\le\lambda\le1/2$. Then (7)
will give (14). Check the three possible minima of $U$ from §2.

* For horizontal edges, $U=q+1/2\ge q/c+k+t/2$ by the preceding estimate.
* At $60^\circ$, $U=1+q\lambda$. The upper bound
  $\min\{\lambda(c+t-q),k+\lambda(t-q)\}$ for $V-q\lambda$ reaches
  its maximum at $\lambda=k/c$. Use $K\le K_2$.
* For the edge parallel to the normal, write the unit normal as
  $(A,-T)$ with $A^2+T^2=1$, $q\le A\le1$, $0\le T\le1/2$.
  Set $B=A/2-qT=\lambda A$. Then $U=q/A+\lambda(A+T)$.

In this last case, if $A\le c$, then $T\ge t$, $A+T\ge c+t$ and
$K\le q/c\le q/A$, proving the claim. If $A\ge c$, then $T\le t$ and

$$
 \begin{aligned}
 q+B(A+T)-A(K+k+\lambda t)
 &=q-Kc+(qA-B)(t-T)-(K-A/2)(A-c)\\
 &\ge0 .
 \end{aligned}
$$

For the inequality use $Kc\le q$ and

$$
 K-A/2\le3/5,\quad
 \frac35(A-c)\le\frac25(t+T)(t-T),\quad
 qA-B=(q-1/2)A+qT\ge\frac25(t+T)
$$

The middle inequality follows from $(t+T)(t-T)=(A+c)(A-c)$ with
$A+c\ge3/2$. For the last one use $A\ge q$ and $t\le1/2$.
This finishes (14).

## 6. Combining the two ends for small inclinations

We still have $X+c<1$. Put $g=t/(1+c)$, the tangent of the half-angle.
Then

$$
 t>0,\quad tg=1-c,\quad 0\le g\le2-2q,\qquad
 e=(1+q)(c-1)+t/2 .
$$

The maximum of $g$ occurs at $c=q,\ t=1/2$. In the following identities
use $c^2+t^2=1$ and $q^2=3/4$. In checking signs we may use
$32/37<q<7/8$, by squaring. Split the arc at $(35/37,12/37)$.

### The arc with $35/37\le c\le1$

Here $t\le12/37$. We claim

$$
 e+K\ge q+dg \tag{15}
$$

Substitution and factorization give

$$
 \begin{aligned}
 c(e+K_1-q-dg)&=
 g(1/2-q+c/2-\delta t)\{1-(1+2q)t\},\\
 c(e+K_2-q-dg)&=
 q(2-2q-g)\left\{\frac{1+q/3}{2}
 +\frac{q/3-1}{2}c-\frac{4q/3+1/2}{2}t\right\}.
 \end{aligned}
$$

In the first identity each factor is nonnegative by $c\ge35/37$ and
$t\le12/37$. In the second, $c\le1$ gives a lower bound
$q/3-(4q/3+1/2)\,6/37>0$ for the expression in braces.

Combining (14), (15) and $X+Y+Z+e<1+q$ gives $Y<1-dg$.
Multiplying by $t$ and using $tg=1-c$ gives

$$
 (1-c-X)d\le(1-c)d<(1-Y)t .
$$

This is precisely (5).

### The arc with $q\le c\le35/37$

Use the outer square $O_z$ as well. By §3,

$$
 Y\ge c\quad\text{or}\quad
 Y+X/2\ge q+(1-c)/2 .
$$

Indeed in the first case of (10), $X<1-c$ and $c\ge q$ already imply
the second alternative here. To contradict $X+Y+Z+e<1+q$ in either
case, use (14) together with

$$
 c+e+K\ge1+q,\qquad (1-c)/2+e+K\ge1 . \tag{16}
$$

We prove both estimates for $K_1$ first. On this arc
$47/37\le c+t\le q+1/2$. Therefore

$$
 e-g(c-q)=g\{q+1/2-c/2-(1+q)t\}\ge0
$$

The expression in braces is nonnegative by $c+t\le q+1/2$ and $t\le1/2$.
Consequently

$$
 \begin{aligned}
 c(c+e+K_1-1-q)&=ce-(1-c)(c-q)\ \ge g(c-t)(c-q)\ge0,\\
 c\{(1-c)/2+e+K_1-1\}
 &=c\{(c+t-1)/2-\delta\}+q(1-c)^2\ge0 .
 \end{aligned}
$$

The second line uses $(c+t-1)/2\ge5/37>\delta$. For $K_2$ we have

$$
 \begin{aligned}
 c(c+e+K_2-1-q)&=(c-q)(3c/2+qt-1)\ge0,\\
 c\{(1-c)/2+e+K_2-1\}
 &=q-(1/2+q/2)c+qt(c-q)\ge0 .
 \end{aligned}
$$

In the last line substitute $t\ge12/37$ to obtain a decreasing
affine lower bound in $c$. At $c=35/37$ its value is
$(2283q-1961)/2738>0$. This proves (16), so the assumption $X+c<1$
is impossible on this arc.

Combining §§4–6 with the vertex argument proves the first part of the
[corner lemma](FIVE.md). If only $O_y$ is given, §4 and the vertex
argument suffice for $\varphi\ge30^\circ$. For smaller angles,
reflection in the vertical axis gives orientation at least $60^\circ$.
The vertex argument then applies at the right corner, proving the
second part of the lemma.
