# Five squares in a right isosceles triangle

**Theorem.** Five closed squares of common side $a>0$ fit in a right
isosceles triangle of leg length $L$ exactly when $L\ge4a$.
Their orientations and positions are unrestricted. Boundary contact
is allowed and interiors must be pairwise disjoint.

[The nine-square theorem](NINE.md) · [Summary](https://wand125.github.io/square-packing/lean-proofs.html#sqt5)

## 1. The configuration and the points

By scaling take the square side to be 1. From here on the letters
$a,b$ denote coordinates. Put the right angle at the origin and use

$$
T_L=\{(x,y)\in\mathbb R^2\mid x\ge0,\ y\ge0,\ x+y\le L\}
$$

At $L=4$ put lower left corners at $(0,0),(1,0),(2,0),(0,1),(1,1)$
with all edges parallel to the axes. Every upper right corner has
coordinate sum at most 4. This is the pattern in
[Erich Friedman's collection](https://erich-friedman.github.io/packing/squintan/)
with the axes exchanged. The arrangement fits unchanged at every $L>4$.

Use the seven points of [the earlier six-square certificate](../n6/n6_cert.json).

| Points | Coordinates | Weight per point |
|---|---|---|
| $p_0,p_1$ | $(1/2,3/2),\ (3/2,1/2)$ | $1/2$ |
| $p_2,p_3$ | $(3/4,1),\ (1,3/4)$ | $1/2$ |
| $p_4,p_5$ | $(3/4,2),\ (2,3/4)$ | $1$ |
| $p_6$ | $(3/2,3/2)$ | $1$ |

These weights add to 5. We first prove a covering lemma directly.
Then, assuming five squares fit with $L<4$, we show that two of
them must pass through an additional point $P=(1,1)$.

## 2. Every closed unit square in the triangle of leg 4 has weight at least 1

Count all points belonging to the square, including those on its boundary.

### 2.1. Moving the centre to the boundary

Choose perpendicular unit edge directions $(c,s),(-s,c)$ with
$c\ge |s|$. Write $Z=(a,b)$ for the centre. The half-widths in $x,y$
are $h=(c+|s|)/2$ and that in $x+y$ is
$(|c+s|+|c-s|)/2=c$. Thus

$$
Q\subseteq T_4 \quad\Longleftrightarrow\quad
a\ge h,\quad b\ge h,\quad a+b\le 4-c. \tag{1}
$$

For this section take $s\ge0$, since exchanging coordinates preserves
the weights and changes the orientation from $(c,s)$ to $(c,-s)$.
With orientation fixed, put

$$
\sigma=c+s,\quad \tau=c-s,\quad K=4-c,\quad
\ell=K-2h=4-2c-s
$$

Then $1\le\sigma\le\sqrt2$, $\tau\ge0$, $h=\sigma/2$ and
$\ell\ge4-\sqrt5>1$. The possible centres form the closed triangle
with vertices

$$
O=(h,h),\qquad Z_y=(h,K-h),\qquad Z_x=(K-h,h)
$$

In the orthonormal coordinates $U(x,y)=cx+sy$, $V(x,y)=-sx+cy$
the set $H_i$ of all centres for which the square contains $p_i$
is defined by

$$
|U(Z)-U(p_i)|\le\tfrac12,\qquad |V(Z)-V(p_i)|\le\tfrac12 \tag{2}
$$

Suppose the weight at a centre $Z$ is below 1. Then $Z\notin H_6$.
Choose $W$ from $U,-U,V,-V$ with $W(Z)>W(p_6)+1/2$. The distances
from $p_6$ to the first two points are 1 and those to $p_2$ through
$p_5$ are $\sqrt{13}/4$. For every $i$ the left endpoint in the
$W$ direction therefore satisfies

$$
W(p_i)-\tfrac12\le W(p_6)+\tfrac12<W(Z)
$$

Increase $W$ while fixing the other, perpendicular coordinate. Such
motion cannot enter a new $H_i$, because either that other coordinate
is outside the required interval or the right endpoint has already
been passed. The closed bounded centre triangle has a last point on
this ray, on its boundary. That point still has weight below 1.
It suffices to rule this out on each edge.

### 2.2. The three vertices

For either $(u,v)=(c,s)$ or $(s,c)$ set $M(u,v)=u(1-h)+3v/8$.
Using $u^2+v^2=1$ gives

$$
8\bigl(\tfrac12-M(u,v)\bigr)
=4(1-u)^2(1-v)+(2u-1)^2v\ge0. \tag{3}
$$

Set $\delta=3/4-h$ and $\gamma=2-c-h$. Then
$0\le\delta\le1-h\le\gamma$. The two absolute coordinate
differences from $O$ to either $p_2$ or $p_3$ are $\delta,1-h$
in some order. Those from $Z_y$ to $p_4$ and $Z_x$ to $p_5$ are
$\delta,\gamma$. Hence both absolute projections of every such
difference are bounded by

$$
c\gamma+s\delta=2M(c,s)-\tfrac12\le\tfrac12
$$

Thus $O\in H_2\cap H_3$, $Z_y\in H_4$ and $Z_x\in H_5$.

### 2.3. The two legs

Let $R$ be the square centred at $O$. Write a centre on the vertical
leg as $O+(0,z)$ with $0\le z\le\ell$. For the moment work on the
whole line, with intervals $I_i=\{z\in\mathbb R:p_i\in R+(0,z)\}$.

**The pair $p_2,p_4$.** These lie one unit apart on $x=3/4$.
A vertical segment of length 1 with midpoint at coordinates
$(\alpha,\beta)$ relative to $O$ in the $U,V$ frame lies in $R$
if and only if

$$
|\alpha|\le (1-s)/2,\qquad |\beta|\le (1-c)/2.
$$

Indeed its endpoints add or subtract $(s/2,c/2)$.
The midpoint abscissa $h+c\alpha-s\beta$ thus ranges over
$[cs,\sigma-cs]$. Here $cs\le1/2$ and
$\sigma-cs=1-(\sigma-1)^2/2\ge7/8$. We may take abscissa $3/4$.
Translating the endpoints vertically onto $p_2,p_4$ shows
$I_2\cap I_4\ne\varnothing$. Since $0\in I_2$ and $\ell\in I_4$,
their union covers $[0,\ell]$. Also $I_4=I_2+1$ so that
$[1,\ell]\subseteq I_4$.

**The pair $p_3,p_0$.** By (3), $R$ contains the rectangle

$$
|x-h|\le1-h,\qquad |y-h|\le3/8 \tag{4}
$$

Indeed the absolute projections are bounded by $M(c,s),M(s,c)$.
For $z=9/8-h$ the two points

$$
p_3-(0,z)=(1,h-3/8),\qquad p_0-(0,z)=(1/2,h+3/8)
$$

belong to (4), using $1/2\le h<3/4$. Also
$p_0-(0,1)=(1/2,1/2)$ belongs to (4). Thus $I_3,I_0$ intersect
and contain 0 and 1 respectively, so their union covers $[0,1]$.

For $0\le z\le1$ there is now a point from each pair. For
$1\le z\le\ell$ the square contains $p_4$ alone or with other points.
In both cases its weight is at least 1. Exchange coordinates to treat
the horizontal leg. The orientation changes sign, which leaves the
segment bounds and (4) unchanged. In the expression for the midpoint
abscissa the sign of $s\beta$ changes but the range is the same.

### 2.4. The hypotenuse

On the supporting line $a+b=K$ we have
$\sigma U(Z)+\tau V(Z)=K$, so $V(Z)$ serves as a parameter.
Writing $\Delta U_i=U(Z)-U(p_i)$, $\Delta V_i=V(Z)-V(p_i)$ gives

$$
\sigma\Delta U_i+\tau\Delta V_i=
\begin{cases}
1-c & (i=6),\\
5/4-c & (i=4,5).
\end{cases} \tag{5}
$$

On the interval $|\Delta V_6|\le1/2$ we have
$\sigma|\Delta U_6|\le1-c+\tau/2\le s+\tau/2=\sigma/2$.
This whole interval lies in $H_6$. Its endpoints are also covered
by $H_4,H_5$, one at each end. To see this set

$$
m_4=V(p_4)-V(p_6)=c/2+3s/4,\qquad
m_5=V(p_6)-V(p_5)=3c/4+s/2.
$$

We have $1/2\le\sigma/2\le m_4,m_5\le\sqrt{13}/4<1$ by
Cauchy–Schwarz. At $\Delta V_6=1/2$ we have
$\Delta V_4=1/2-m_4\in[-1/2,0]$, and at $\Delta V_6=-1/2$ we have
$\Delta V_5=m_5-1/2\in[0,1/2]$. Evaluating at those respective
ends, (5) gives

$$
-\sigma/2\le-\tau/2\le\sigma\Delta U_5
\le 5/4-c\le\sigma\Delta U_4
=5/4-c+\tau(m_4-1/2)\le\sigma/2.
$$

For the last inequality expand using $c^2+s^2=1$ and $c>3/5$.

$$
4\bigl[\sigma/2-(5/4-c+\tau(m_4-1/2))\bigr]
=1-cs+(1-c)(5c-3)\ge0
$$

The intervals for $H_4,H_6,H_5$ form a connected set containing
$Z_y,Z_x$. This covers the whole hypotenuse and proves the lemma,
including the horizontal and diagonal orientations.

## 3. If five squares fit below 4, each has a prescribed role

Suppose $L<4$. Enlarge the whole arrangement by $4/L$ about the origin,
then shrink each square about its own new centre to side 1.
Each closed square is now inside the interior of its enlarged copy.
The squares are disjoint as closed sets and lie in the interior
of $T_4$. All pairwise gaps and boundary gaps are positive by compactness.

Each point is counted at most once. The total weight is at most 5
and the lemma makes it at least 5. Each square therefore has weight 1
and every point occurs. Moreover each counted point is interior to
its square. Otherwise translate just that square a sufficiently small
distance along an inward normal of a side containing the point. This
loses the point, stays inside $T_4$ and gains none of the finitely
many previously absent points. Its weight would fall below 1.

Three squares must receive the three points of weight 1. The other
two must divide the four lighter points into pairs.

* The distance $|p_0-p_1|=\sqrt2$ is impossible between two interior
  points of a unit square.
* The segments $p_0p_3$ and $p_1p_2$ meet at $(9/10,9/10)$, four
  fifths of the way along each, so convexity excludes that pairing.

The only remaining assignment is

| Square | $A$ | $B$ | $C$ | $D$ | $E$ |
|---|---|---|---|---|---|
| Interior points | $p_0,p_2$ | $p_1,p_3$ | $p_4$ | $p_5$ | $p_6$ |

## 4. A separating line

We prove that the disjoint squares $A,C$ force $P=(1,1)\in A$.
Suppose instead that $P\notin A$. Take a nearest pair $z_A,z_C$
and put $n=z_C-z_A$. Differentiating the squared distance to $z_C$
along the segment from $z_A$ towards $z\in A$ gives
$-2n\cdot(z-z_A)\ge0$ at the starting point. The same argument
on $C$ gives

$$
n\cdot z\le n\cdot z_A<n\cdot z_C\le n\cdot z'
\qquad(z\in A,\ z'\in C).
$$

Here the strict gap equals $\|n\|^2$. Since
$n_y=n\cdot(p_4-p_2)>0$, put $k=-n_x/n_y$ to obtain

$$
f_k(x,y)=y+k(1-x),\qquad
F(k)=\max_{z\in A} f_k(z)<\min_{z\in C} f_k(z)=G(k) \tag{6}
$$

The value $f_k(x,y)$ is the height at abscissa 1 of the line of
slope $k$ through $(x,y)$. For the comparisons below write

$$
d=1/\sqrt2,\qquad e=\sqrt2-1,\qquad q(t)=\sqrt{1+t^2}-1
$$

The function $q$ is convex with $0\le q'(t)\le d$ on $[0,1]$,
$q(1)=e$ and $ed=1-d$. For negative slopes write $k=-t$ and set

$$
u_t=\frac1{\sqrt{1+t^2}},\quad w_t=t u_t,\quad
\phi(t)=4-2u_t-t,\quad \psi(t)=4-3d-(1-d)t
$$

We will bound $G(k)$ from above by the following quantities and
show that $F(k)$ is strictly larger in each case.

| Slope | Comparison value |
|---|---|
| $0\le k\le1$ | $2+e q(k)$ |
| $k\ge1$ | $2+e^2$ |
| $k=-t,\ 0\le t\le1$ | $\max\{\phi(t),\psi(t)\}$ |
| $k=-t,\ t\ge1$ | $2-t/4$ |

## 5. An upper bound for the lower projection of $C$

For $t\ge1$ we have $G(-t)\le f_{-t}(p_4)=2-t/4$. Take $k\ge-1$
from now on in this section. Write $(X,Y)$ for the centre of $C$
and choose edge directions $(u,v),(-v,u)$ with $w=|v|$ and
$u=\sqrt{1-w^2}\ge w$. Put $h_C=(u+w)/2$. By (1),
$X\ge h_C$ and $Y\le4-X-u$, hence

$$
Y+k(1-X)\le4-u+k-(1+k)h_C.
$$

Translate the centre to $(h_C,4-u-h_C)$. Every vertex value of $f_k$
weakly increases. It suffices to bound the minimum $g(k)$ after this
translation, even if the translated square no longer contains $p_4$.

### 5.1. The candidates at each slope

Put $m=4-2u-w$. Start at the following vertex and add either, both
or neither of the indicated vectors.

| Orientation | Vertex | Edge vectors |
|---|---|---|
| $v=w$ | $(w,m)$ | $(u,w),\ (-w,u)$ |
| $v=-w$ | $(u,m)$ | $(-u,w),\ (w,u)$ |

Each edge adds $\Delta y-k\Delta x$. Keeping only the negative
increments gives the following minimum.

| Slope | $g(k)$ for $v=w$ | $g(k)$ for $v=-w$ |
|---|---|---|
| $k\ge0$ | $m+k(1-w)+\min(0,w-ku)$ | $m+k(1-u)+\min(0,u-kw)$ |
| $k=-t,\ 0\le t\le1$ | $m-t(1-w)$ | $m-t(1-u)+\min(0,w-tu)$ |

For fixed $k$, each branch is convex in $w$ on its interval in
$[0,d]$. Indeed $u=\sqrt{1-w^2}$ is concave, has a nonpositive
coefficient in each branch, and all remaining terms are affine.
One need only test $w=0,d$ and switches between branches.

### 5.2. Nonnegative slopes

At $w=0$ we get 2. At $w=d$ both orientations give

$$
4-3d+(1-d)k+\min(0,d(1-k))
$$

On $0\le k\le1$ this is the tangent to the convex function
$2+e q(k)$ at 1, hence a lower support for that function. After 1
it decreases with slope $1-2d<0$, starting at $2+e^2$.

For $v=w$ the switch $w=ku$ occurs only at $0\le k\le1$.
Then $q(k)=1/u-1$ and

$$
g(k)=4-2u-w+k(1-w)=2+(u+w-1)q(k)\le 2+e q(k).
$$

For $v=-w$ the switch $u=kw$ requires $w>0$ and $k\ge1$. Then

$$
g(k)=4-2u-w+k(1-u)
=2+\frac{w(2w-1)}{1+u}
\le 2+\frac{d(2d-1)}{1+d}=2+e^2.
$$

Indeed $w(2w-1)$ is convex with maximum $d(2d-1)>0$ and the
denominator is at least $1+d$.

### 5.3. Negative slopes with $0\le t\le1$

At $w=0,d$ the respective values are $2-t\le\phi(t)$ and $\psi(t)$.
The only switch is $w=tu$ in the second orientation. There $u=u_t$,
$w=w_t$, giving

$$
g(-t)=4-2u-w-t(1-u)=\phi(t).
$$

This proves every stated upper bound for $G$.

## 6. Comparing with the lower square $A$ if it misses $P$

### 6.1. Identifying the side crossed

Let $A$ have centre $(a,b)$ and edges $(c,s),(-s,c)$ with
$c\ge r=|s|$. Here we must keep both signs of $s$. Write
$h=(c+r)/2$ and $\lambda=a-h$. By (1) and the interior points
$p_0,p_2$,

$$
0\le\lambda<1/2,\qquad 3/2-h<b<1+h.
$$

In the coordinates

$$
\xi(x,y)=c(x-a)+s(y-b),\qquad \eta(x,y)=-s(x-a)+c(y-b)
$$

the interior is given by $|\xi|,|\eta|<1/2$. Moving from $p_2$
to $P$ changes $\xi,\eta$ by $c/4,-s/4$ respectively.

* For $s\ge0$, we have
  $\xi(P)\le c(1-h)+s(h-1/2)=1/2+c(1-c)-s/2\le1/2$,
  since $1-c=s^2/(1+c)$ and $2cs\le1+c$.
  The only way for $P$ to be outside is therefore $s>0$ and
  $\eta(P)<-1/2$.
* For $s=-r<0$, both coordinates increase and
  $\eta(P)\le r(1-h)+c(h-1/2)=1/2+r-r^2-c/2<1/2$,
  since $r-r^2\le1/4<c/2$. Thus $\xi(P)>1/2$ is necessary.

In both cases $r>0$. Set

$$
p=r/c\in(0,1],\qquad
\omega=(1-c)(1-r)=\frac{(c+r-1)^2}{2},\qquad
0<\omega\le e^2/2<1/8
$$

We will also use, for $0\le t\le1$,

$$
2(1-u_t)=t\frac{2u_t w_t}{1+u_t}\le t w_t\le dt. \tag{7}
$$

Each individual vertex gives a lower bound on $F(k)$. Its value
is affine in $k$, which will let us extend endpoint inequalities.

### 6.2. Positive orientation $s>0$

Since $\eta(P)<-1/2$, the line $\eta=-1/2$ lies strictly above
$y=1+p(x-1)$. The opposite edge $\eta=1/2$ is higher by $1/c$.
At every point of this upper edge,

$$
f_k(x,y)>2+q(p)+(p-k)(x-1). \tag{8}
$$

The left and right endpoints have abscissae $\lambda,\lambda+c$.
From the right endpoint move by $(r,-c)$ to the lower right endpoint,
whose abscissa is $a+h=\lambda+c+r$.

**Nonnegative slopes.** At the upper right endpoint (8) gives a value
greater than $2+\omega/c$ when $k=0$, and greater than $2+q(p)$
when $k=p$, using $q(p)=1/c-1$. By convexity of $2+e q(k)$
this endpoint gives a strict improvement throughout $0\le k\le p$.

For $k\ge p$ use the upper left endpoint and $\lambda<1/2$. We get

$$
F(k)>2+q(p)+(k-p)/2.
$$

For $p\le k\le1$, the derivative of $e q(k)$ is at most $ed=1-d<1/2$.
The displayed bound therefore suffices. It keeps increasing for
$k\ge1$ and so preserves the comparison with $2+e^2$.

**Negative slopes.** The upper right endpoint gives a value greater
than

$$
2+\omega/c-(1-c)t \tag{9}
$$

for every $t\ge0$, by (8) and $\lambda+c\ge c$. This lower bound is
at least $2-(1-d)t$, exceeding $\psi(t)$ by at least $3d-2>0$.
For $0\le t\le1$ we also have
$\phi(t)=2-t+2(1-u_t)\le2-(1-d)t$ by (7).

For $t\ge1$ subtract $2-t/4$ from (9). The result

$$
\omega/c+(c-3/4)t
$$

is positive at 0 and at $t=c/r$, where it equals

$$
\frac{c^2/4-\omega}{cr}>0
$$

since $c^2/4\ge1/8>\omega$. It stays positive by linearity up to
$c/r$. At that value the two right endpoints have equal projections,
as the lower one differs by $-c+tr$. For $t\ge c/r$ the lower
endpoint gives a nondecreasing function of $t$, because its abscissa
is at least $c+r\ge1$. The comparison value keeps decreasing.

### 6.3. Negative orientation $s=-r<0$

Since $\xi(P)>1/2$ we obtain

$$
b>1+\frac{1/2-c(1-a)}{r}.
$$

Write $S$ for the highest vertex. Substituting $a=h+\lambda$ yields

$$
x_S=a-(c-r)/2=\lambda+r,\qquad
y_S=b+h>2+\omega/r+(c/r)\lambda. \tag{10}
$$

Together with $b<1+h$ this gives
$c(1-a)>1/2-rh=c(c-r)/2$. Therefore $x_S<1$. We also have

$$
\frac{1-c}{r}=\frac{r}{1+c}\le\frac d{1+d}=e,\qquad
\frac{\omega}{r}=\frac r2\left(1-\frac{1-c}{r}\right)^2
\ge\frac r2(1-e)^2=e^2r. \tag{11}
$$

**Nonnegative slopes.** For $0\le k\le1$, (10) gives

$$
f_k(S)>2+\omega/r+(1-r)k+(c/r-k)\lambda
\ge2+(1-d)k\ge2+e q(k).
$$

Here $q(0)=0$ and $q'\le d$. The value at $S$ increases with $k$
because $x_S<1$, and so exceeds $2+e^2$ for all $k\ge1$.

**Negative slopes up to $t=p$.** By (10),

$$
f_{-t}(S)>2+\omega/r-t(1-r).
$$

The function $w_t=t/\sqrt{1+t^2}$ increases and $w_p=r$.
Thus $2(1-u_t)\le tr$ by (7), proving the comparison with $\phi(t)$.
For $\psi(t)$ use $t\le r/c\le r/d$ and (11), and complete the square.

$$
t(d-r)-\omega/r
\le (1-e^2)r-r^2/d
\le d(1-e^2)^2/4=3d-2.
$$

This gives $2+\omega/r-t(1-r)\ge4-3d-(1-d)t=\psi(t)$.

**From $p$ to 1.** Let $J=S+(c,-r)$ be the rightmost vertex.
Then $f_{-t}(J)-f_{-t}(S)=-r+tc$, zero at $t=p$.
As $x_J=a+h\ge c+r\ge1$, the value at $J$ is nondecreasing in $t$.
On the other side $\psi$ decreases and

$$
\phi'(t)=\frac{2t}{(1+t^2)^{3/2}}-1\le0
$$

since $2t\le1+t^2$. Thus both comparisons at $t=p$ carry over to
$t=1$.

**Beyond 1.** Keep the same vertex. By (10) and (11),

$$
\begin{aligned}
f_{-t}(J)&\ge f_{-1}(J)>2+\omega/r-(1-c)\\
&\ge2+(e^2-e)r\ge2+(e^2-e)d
=2-e^2>7/4\ge2-t/4.
\end{aligned}
$$

Here $e^2-e<0$ and $r\le d$.

All orientations and real slopes are covered, including $|s|=c$,
when $p=c/r=1$. We have $F(k)>G(k)$ for every real $k$, contradicting
the strictly separating line (6). We conclude $P\in A$.

## 7. Conclusion

Exchanging the two coordinates takes $p_1,p_3,p_5$ to $p_0,p_2,p_4$
and fixes $P,T_4$. Applying the argument to $B,D$ gives $P\in B$ as
well. But the construction in §3 made $A,B$ disjoint even as closed
sets. This rules out $L<4$. Together with the explicit arrangement
and scaling, this proves the theorem. No uniqueness or priority claim
is intended.
