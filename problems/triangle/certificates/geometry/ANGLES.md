# Projection estimates for nine squares

These are the two local estimates used in [the nine-square proof](NINE.md).
We work in the hypothetical packing of altitude $H<2+3q$ described
there, with $q=\sqrt3/2$ and $\kappa=2-2q$. The sides in order are
bottom, left and right. Write $x,y,z$ for clearances in that order.

At the bottom left corner let $O,Q$ be the two squares with $x,y<q$,
ordered by increasing $x+y$. Write $(a,b)=(x(Q),y(Q))$. Recall that
both clearances increase from $O$ to $Q$, and

$$
0<a,b<q,\qquad a+b\ge q+\kappa\min(a,b,1/5).
$$

We prove the following statements.

* If $(X,Y,Z)$ are the clearances of $P_x$ and $X\ge a$, then
  $Y-Z>2b+a-1$. Here $X<q$ and $Y,Z\ge q$. We use the square at the
  other end of the bottom side that plays the role of $Q$ there.
* Suppose $a<1/5$ and put $\rho=q-b$. Write $R=P_y$, and exchange
  the bottom and left sides, so that the first two clearances of $Q$
  become $(b,a)$ and those of $R$ become $(v,u)$.
  If $v<b$, then $u+(v+e_R)/2\ge1+\rho-\kappa a$, where $e_R$ is
  defined below. Here $u\ge q$ and $0<\rho\le(1-\kappa)a$.

Sections 1 and 2 give the tools for the first estimate in Section 3.
Sections 4 through 6 prove the second. All terminating decimals in this
proof denote exact rationals. The convenient inequalities
$.866025<q<.866026$ follow by squaring.

## 1. Coordinates and support bounds

Represent a square's orientation by one unit edge
$(c,t)=(\cos\phi,\sin\phi)$ in the first quadrant, allowing both
endpoints. Changing the choice of edge by a quarter turn preserves the
square. Its half-width in the unit direction $n=(A,s)$ is

$$
w(n)=(|cA+ts|+|cs-tA|)/2 .
$$

Let $h_x,h_y,h_z$ be the half-widths in directions $(0,1),(q,-1/2)$
and $(-q,-1/2)$. Each lies in $[1/2,\sqrt2/2]$. Define
$e=h_x+h_y+h_z-(1+q)$. We use

$$
e\ge0,\qquad x+y+z=H-1-q-e.
$$

For the first inequality split the quadrant at $30^\circ,60^\circ$.
The half-width sum is linear in $(c,t)$ on each arc and is $1+q$ at
every endpoint. We repeatedly use the following arc observation. A
linear expression bounded below by the same nonnegative constant at both
ends of an arc shorter than a semicircle has that bound throughout. Each
intermediate unit vector is a nonnegative linear combination of the two
end vectors, and the coefficients sum to at least one by the triangle
inequality. The second identity follows by summing the centre distances.

Use the square of the same orientation translated until $x=y=0$ as a
reference. In coordinates $(D_y,D_x)$ put
$p=c/2+qt$ and $d=qc-t/2$. The two unit edges in these coordinates
are $(d,t)$ and $(-p,c)$. Translating their four endpoints to make
both coordinate minima zero gives the following table.

| Range of $\phi$ | Reference vertices in $(D_y,D_x)$ |
|---|---|
| $0^\circ$ to $60^\circ$ | $(0,c), (p,0), (p+d,t), (d,c+t)$ |
| $60^\circ$ to $90^\circ$ | $(0,c+t), (-d,c), (p-d,0), (p,t)$ |

Write $B=A/2+qs$. Then $A^2-AB+B^2=q^2$. A projection onto $n$
multiplied by $q$ is the functional $(U,V)\mapsto AU+BV$.
Let $\ell_S,U_S$ denote its minimum and maximum on the reference
square of $S$, suppressing the direction when clear. They are

$$
\ell_S=A h_y+B h_x-qw(n),\qquad U_S=A h_y+B h_x+qw(n).
$$

The actual endpoints add $Ay(S)+Bx(S)$ to both values. If $n$ separates
$S$ from $T$ in this order, with $\Delta x=x(T)-x(S)$ and
$\Delta y=y(T)-y(S)$, we have

$$
A\Delta y+B\Delta x\ge U_S-\ell_T. \tag{A}
$$

By [the two-wall argument](HEX.md) one can take a separating direction
parallel to an edge of either square, with

$$
A\Delta y+B\Delta x\ge q\max(|A|,|B|,|A-B|). \tag{B}
$$

In particular if $\Delta y\ge0$ and $|\Delta x|<q$, necessarily
$A>0$. A nonpositive $A$ would bound the left side strictly below
$q|B|$ for $B\ne0$, or by zero for $B=0$. If both differences are
positive and less than $q$, both coefficients are positive.

### Positive coefficients

The following bounds hold for every reference square.

$$
\begin{array}{ll}
0\le B\le A: & U\ge\max(A,qA+B),\\
0\le A\le B: & U\ge\max(B,qB+A),\\
B\le0\le A: & U\ge A+B.
\end{array} \tag{7}
$$

For $A,B\ge0$ we have $U\ge(A+B+q)/2$ and $|A-B|\le q$.
For $B\le0\le A$ we have $A\le q$ and $U\ge(A+q)/2+B$.
It remains to show $U\ge qA+B$ when $0\le B\le A$. The opposite
order follows by exchanging walls, which exchanges the coordinates
and the coefficients.

Take $A>0$, let $r=B/A$, and first suppose $1/2\le r\le1$.
The angle of $n$ is in $[0^\circ,30^\circ]$. As the square turns,
$U$ is linear in $c,t$ between $0^\circ,60^\circ,90^\circ$ and
the orientation with an edge parallel to $n$. Indeed, only the signs
in $h_x,h_y,w(n)$ can change. Substitution gives $qA+B$ at
$0^\circ,90^\circ$, $A+qB$ at $60^\circ$, and $AB+q$ at the parallel
orientation. The last difference from $qA+B$ is $(1-A)(q-B)\ge0$,
since $B\le q$ on this arc. The arc observation proves the bound.

For $0\le r\le1/2$ we need two more precise lower bounds. Set

$$
z_0=1/2-r,\qquad
F(z)=q+1/2-(1-2q/3)z-11z^2/12,\qquad G(r)=1+(2q-1)r .
$$

Then

$$
U/A\ge\max\{F(z_0),G(r)\}. \tag{8}
$$

As $G(r)-(q+r)=(1-q)(1-2r)\ge0$, this completes (7) once (8) is
proved. The values of $U/A$ at $0^\circ,90^\circ$ and $60^\circ$ are
$q+1/2$ and $1+qr$, respectively. Both dominate $G(r)$. They also
dominate $F(z_0)$. For the second comparison use
$q-(1-2q/3)\le11/24$ and
$(1-q)/2\ge11/192$, then complete the square in $z_0-1/4$.
At the parallel orientation the table gives

$$
\frac{B(A-s)+q}{A}=A\big(q+1/2-(1-2q/3)z_0\big),
\qquad A=\frac{q}{\sqrt{1-r+r^2}}.
$$

Here $1-A\le2z_0^2/3$ by $A=(1+4z_0^2/3)^{-1/2}$, and the factor
multiplying $A$ is at most $11/8$. This proves the bound by $F$.
For $G$ square both positive quantities and use

$$
[1+(q-1/2)r]^2-G(r)^2(1-r+r^2)
=(4-4q)r(1/2-r)\,[r^2+(1/2+2q)r+1]\ge0 .
$$

The arc observation now proves (8).

## 2. The support forced by two squares at one corner

We claim that in every direction with $0<A\le B$ the actual upper
endpoint of $Q$ satisfies

$$
Ab+Ba+U_Q\ge2qA+B. \tag{D}
$$

If $a\ge1-q$, combine (7) with
$Ab+Ba=A(a+b)+(B-A)a\ge qA+(B-A)(1-q)$.
It remains to consider $a\le1/5$, since $1-q<1/5$.

### Reading the separation from $O$

Take an axis from $O$ to $Q$ and denote its coefficients by $A',B'$.
Both are positive by (B). Write $r=B'/A'$. Then $qr\le b+ra$ by
(B), so $r\le q/(q-1/5)<7/5$. Denote the orientation parameters of
$Q$ by $c,t,p,d$. For any lower bound $K$ for $U_O/A'$, (A) at
each of the indicated vertices gives

$$
\begin{array}{ll}
d\ge0: & K\le b+ra+rc,\\
d\le0: & K\le b+ra+\min\{r(c+t),-d+rc\}.
\end{array} \tag{9}
$$

We can use $K=F(1/2-r)$ and $K=G(r)$ for $r\le1/2$,
$K=q+r$ for $1/2\le r\le1$, and $K=1+qr$ for $r\ge1$.

If $d\ge0$ and $c\le q$, then $1/2\le c\le q$, and we obtain

$$
a+b\ge q+\kappa(1-c). \tag{10}
$$

Indeed for $r\le1/2$ we have $a+b\ge1+r(2q-1-c)$, at least the
smaller of $1$ and $q+(1-c)/2$. For $1/2\le r\le1$ we get
$a+b\ge q+r(1-c)$. For $r\ge1$ we get
$a+b\ge1+r(q-c)-(r-1)a\ge1+q-c-2/25$.
All three bounds imply (10), using $\kappa<3/10$ and $c\le q$ in
the last case.

If $d\le0$, then $c\le1/2$ and $t\ge q$. We will use

$$
b+2a\ge q+4c^2/5 . \tag{11}
$$

First observe that

$$
1/2+d-c/2=(1-t)/2+(q-1/2)c\ge4c^2/5 ,
$$

because $1-t\ge c^2/2$ and $c\le1/2$. For $1/2\le r\le1$, use
the second vertex in (9) to get $a+b\ge q+d+r(1-c)$.
For $r\ge1$ the same vertex gives
$a+b\ge1+d+q-c+(r-1)(q-c-a)$, with the last term nonnegative.
Both give even $a+b\ge q+4c^2/5$.

For $r\le1/2$, set $z_0=1/2-r$ again. We show

$$
F(z_0)\ge q+c^2/5+\min\{r(c+t),-d+rc\}.
$$

The two linear terms meet at $z_0=qk$, $k=c/t$, with $0\le qk\le1/2$.
By concavity of $F$ on each piece, check only $0,qk,1/2$. At zero
use $1/2+d-c/2\ge4c^2/5$ above. At $1/2$ use
$F(1/2)\ge q+1/20$ and $c^2\le1/4$. At the meeting point expand

$$
\begin{aligned}
F(qk)-q-(1/2-qk)(c+t)
&=(1-t)\big(1/2-(q-1/2)k\big)+k^2(qt-11/16)\\
&\ge(2/7)(1-t)+k^2/16\ge c^2/5 .
\end{aligned}
$$

The first factor bound uses $k\le1/(2q)$, the last inequality uses
$1-t\ge c^2/2$ and $k\ge c$. By (9), $b+a/2\ge q+c^2/5$.
Multiplying by four and using $b\le q$ gives (11).

### Passing to the test direction

Return to the coefficients $0<A\le B$ of (D). When $d\ge0$ and
$c\ge q$, the vertex $(d,c+t)$ gives $U_Q\ge qA+B$ because
$d+c+t=(1+q)c+t/2\ge1+q$ on $[0^\circ,30^\circ]$ and
$c+t\ge1$. This proves (D) using $a+b\ge q$.

If $d\ge0$ and $1/2\le c\le q$, mix the vertices $(d,c+t)$ and
$(p+d,t)$ in the proportions $(1-t):(c+t-1)$. Their average has
second coordinate 1 and first coordinate

$$
d+p(c+t-1)/c=q-(1-c)(p-q)/c\ge q-\kappa(1-c),
$$

by $cd+tp=q$, $p\le1$ and $c\ge1/2$. Now apply (10).

Finally suppose $d\le0$. If $B\ge2A$, mix $(0,c+t)$ and $(p,t)$
in the same proportions. For $c>0$ this gives
$U_Q\ge B+Ap(c+t-1)/c\ge B+A(q-4c^2/5)$. The last comparison
follows by multiplying by $c(1+t)$ and using

$$
(1+t)[p(c+t-1)-c(q-4c^2/5)]
=c^2\left[1/2-(q-1/2)t+\big(4(1+t)/5-q-1/2\big)c\right]\ge0 .
$$

For $c=0$ use $(p,t)=(q,1)$. In either case (11) implies (D).

For $A\le B\le2A$, the vertex $(p,t)$ suffices. It is enough to
check $b+p+(B/A)(a+t-1)\ge2q$ at $B/A=1,2$, by linearity.
At 1 use $a+b\ge q$ and $p+t\ge1+q$ by the arc observation on
$[60^\circ,90^\circ]$. At 2 use (11) and
$p+2t+4c^2/5\ge q+2$. Indeed
$(q+2)(1-t)\le3(3c^2/5)\le c/2+4c^2/5$
by $1-t=c^2/(1+t)\le3c^2/5$ and $c\le1/2$.
This completes (D).

## 3. The first estimate

Let $P=P_x$. For a separator from $Q$ to $P$, the differences
$Y-b>0$ and $|X-a|<q$ imply $A>0$ by (B). Put $\lambda=B/A$.
We assume $X\ge a$.

### Slopes up to one

If $\lambda\le1/2$, (B) implies $Y-b+(X-a)/2\ge q$. Therefore
$Y-Z>2Y+X-1-2q\ge2b+a-1$, as required.

For $1/2\le\lambda\le1$ write $C=qA+s/2$. The direction $n$
has angle $\theta\in[0^\circ,30^\circ]$, so $A\ge q$, $0\le s\le1/2$.
We need an upper bound on the lower endpoint of $P$:

$$
AY+BX+\ell_P\le(A-B)Y+B(H-Z-C). \tag{C}
$$

Using the clearance sum, this is equivalent to
$q w(n)+B h_z-(A-B)h_y\ge BC$. For the orientation being tested,
fix the signs in the absolute values defining $h_y$. Keeping them
fixed gives a linear expression at most $h_y$ for all orientations,
with equality at the test orientation. Its coefficient is nonpositive.
Thus when proving a lower bound for the resulting expression at arc
endpoints, we can replace the signed expression by the actual $h_y$.
The only breakpoints left for $w(n),h_z$ are
$0^\circ,\theta,30^\circ,90^\circ$. At these four endpoints the
values with the actual $h_y$ are respectively

$$
q(A+s)/2+qs(q+1/2),\qquad BC,\qquad B,\qquad
q(A+s)/2+qs(q+1/2).
$$

They are at least $BC$ by $BC=q/2+As$, $A+s\ge1$,
$q(q+1/2)\ge1$ and $C\le1$. The arc observation proves (C).

The following identity uses $A^2+s^2=1$ and $q^2=3/4$:

$$
(1+A)\{B(C-q)-(2B-A)(1-q)\}
=s\{(1-q)^2(A-q)+(1/2-s)(s+(1-q)/2)\}\ge0. \tag{12}
$$

Combine (A), (7), and (C):
$Ab+Ba+qA+B\le(A-B)Y+B(H-Z-C)$.
Since $H<2+3q$, $Z\ge q$, $2B-A\ge0$ and $B>0$, this gives

$$
\begin{aligned}
(A-B)(Y-Z)&>Ab+Ba-B(1+q-C)\\
&\ge (A-B)(2b+a-1)+(2B-A)(a+b-q).
\end{aligned}
$$

The last inequality is (12). The final summand is nonnegative, so
$A=B$ is impossible and $A>B$ gives the first estimate.

### Slopes from one to two

Exchange the two walls in (C). The coefficients become $B,A$ and
the second Cartesian component becomes $qA-s/2$, leaving $C$
unchanged. Now $X<q$ and $Z\ge q$, so

$$
AY+BX+\ell_P\le(B-A)X+A(H-Z-C)
<Bq+A(2+q-C)\le2qA+B .
$$

The last inequality is (12) for the exchanged coefficients. This
contradicts (D) and separation.

### Slopes at least two

This case also needs the corner at the other end of the bottom side.
Write $W=h_x+h_y+h_z$ for $P$, and put
$D=A(Z-q)+(B-A)(q-X)\ge0$. Then

$$
2qA+B\le AY+BX+\ell_P
< A(2+q-W)+Bq-D+\ell_P . \tag{13}
$$

As $W\ge1+q$ and $B\ge2A$, we get $\ell_P>A$. The first row of
the vertex table would give $\ell_P\le Ap\le A$. Thus $P$ has
$\phi>60^\circ$. In this range $W=(1+q)t+c/2$. Set
$h=1/2-c$, $v=t-q$, $M=B-2A$, all nonnegative.
Substituting first $\ell_P\le A(p-d)$ and then
$\ell_P\le-Ad+Bc$ in (13) gives

$$
\begin{aligned}
D&<-(1-q)M+A(qh-v/2),\\
D&<M(q-1/2-h)-A\big((3/2-q)h+(q+1/2)v\big).
\end{aligned}
$$

The second forces $h<q-1/2$. Multiply the first by $q-1/2-h$ and
the second by $1-q$ and add to eliminate $M$. This gives

$$
(1/2-h)D<A\big[(2q-3/2-qh)h-(q-1/2-h/2)v\big].
$$

Since $v(2q+v)=h(1-h)$ and $.53(2q+v)\le .53(1+q)<1$,
we have $v\ge .53h(1-h)$. The expression in brackets is at most

$$
.233h-.866h^2-(.366-h/2)\,.53h(1-h)
\le h/25-2h^2/5\le .001 .
$$

Positivity now gives $h<1/10$. Hence $c>2/5$, $t<23/25$ by
$c^2+t^2=1$, and $D<.003A$. Since $B-A\ge A$,

$$
q-.003<X<q,\qquad q\le Z<q+.003 .
$$

Reflect the packing left to right. The new orientation of $P$ is
$(c',t')=(t,c)$, with $c'<23/25$ and $2/5<t'\le1/2$.
In particular its new angle is at most $30^\circ$ and
$p'=c'/2+qt'\le q$. Write $T$ for the square playing the role of
$Q$ at this reflected corner. The differences from $T$ to $P$ are

$$
i=Z-y(T),\qquad j=X-x(T).
$$

Here $0\le i\le q+.003$, $-.003\le j<q$, and $i+j\le q+.003$
since $x(T)+y(T)\ge q$. Use fresh coefficients $A,B$ for a separator
from $T$ to $P$. Again $A>0$ by (B). Write $D'=Ai+Bj$.

* If $0\le B\le A$, then $\ell_P\le Bc'$. By (7) and (A),
  $\max\{A-.92B,\ qA+.08B\}\le D'\le A(q+.006)$.
  Indeed $D'=A(i+j)-(A-B)j$. The second lower bound forces
  $B\le .075A$, which contradicts the first.
* If $B\ge A$, use $\ell_P\le Ap'\le .92A$ and
  $D'\le B(i+j)\le B(q+.003)$. The same contradiction follows
  with $A,B$ interchanged.
* If $B\le0$, then $\ell_P\le Bc'\le0$. From (B), (7) and (A),

$$
\max\{q(A-B),A+B\}\le D'\le A(q+.003)-.003B .
$$

The first term forces $-B\le .003A/(q-.003)<.004A$, which rules
out the second. No separator exists in this last range of slopes.
This proves the first estimate.

## 4. The second estimate and the negative slopes

Assume $a<1/5$ and $\rho=q-b$. Exchange the two walls as in the
statement. The clearances of $Q,R$ are now $(b,a)$ and $(v,u)$,
respectively, with $0\le v<b<q$, $u\ge q$. Choose a separator
$n$ from $Q$ to $R$. As before $A>0$, and $\lambda=B/A$.
The desired inequality is

$$
T:=u+(v+e_R)/2\ge1+\rho-\kappa a. \tag{14}
$$

For $\lambda\ge1/2$, (B) and $v-b<0$ give
$u+v/2\ge q+a+b/2$. When $0\le\lambda\le1/2$, (8) gives
$U_Q\ge A+(2q-1)B$. The reference vertex with first coordinate 0
gives $\ell_R\le3B/2$, and hence $U_Q-\ell_R\ge A-qB$.
By (A), $u+v/2\ge1+a-\rho/2$.
Both estimates imply (14) since $3q/2>1$ and
$3\rho/2\le3(1-\kappa)a/2\le(1+\kappa)a$.

### A vertex that works at every negative slope

For the new wall order we claim

$$
U_Q/A\ge1+\rho-5a/4\ge1+\rho-(1+\kappa)a. \tag{E}
$$

Use the orientation $c,t,p,d$ and separator ratio $r$ of Section 2
in the **original** wall order. In the exchanged coordinates, $Q$
has a reference vertex $(c,0)$ if $d\ge0$, or $(c+t,0)$ if $d\le0$.
The latter suffices since $c+t\ge1$ and $\rho\le a$.
For $d\ge0$ and $r\le1$, (7) and (9) give
$q+r\le b+ra+rc$, so $c\ge1+\rho/r-a\ge1+\rho-a$.
For $r\ge1$ we have $1+qr\le b+ra+rc$ and
$(r-1)(1-b)\le ra/4$. To see the last inequality recall $qr\le b+ra$.
When $1\le r\le5/4$,

$$
qr-b-4(r-1)(1-b)\ge(r-1)(5q-4)\ge0
$$

by $b\le q$. When $r\ge5/4$, $b\ge r(q-a)\ge5(q-1/5)/4$
implies $1-b\le q/4$, and $(r-1)q\le ra$.
Thus $c\ge q+(1-b)/r-a\ge1+\rho-5a/4$.
This proves (E), since $\kappa>1/4$.

### Restricting the orientation of $R$

Suppose (14) fails and $B\le0$. Combining (E) with (A) and
$u\le T$ gives

$$
qB\le B(b-v)<\ell_R. \tag{15}
$$

Take $c,t,p,d$ now for $R$ in the exchanged coordinates. The vertex
$(0,c+t)$ excludes the second row of the table, and $(0,c)$ excludes
$c\ge q$ in the first row. Hence $30^\circ\le\phi\le60^\circ$,
$1/2\le c\le q$, $1/2\le t\le q$, $d\ge0$.
For $B\le-A$, the vertex $(d,c+t)$ gives
$\ell_R\le Ad+B(c+t)\le B(c+t-d)\le qB$, since
$c+t-d\ge q$ by the arc observation. This rules out $\lambda\le-1$.
Only $-A\le B\le0$ needs further attention. In fact $B<0$
by (15) and $\ell_R\le Bc$, so $v+c<b\le q$.

In this orientation range the widths give
$e_R=(q+1/2)(c+t)-(1+q)$. We have

$$
\ell_R\le qB+A e_R,\qquad 0\le e_R<2\kappa\cdot .123. \tag{16}
$$

For the first bound interpolate the vertices $(0,c),(d,c+t)$
to second coordinate $q$. The first coordinate there is
$(q-c)d/t\le e_R$, because

$$
t e_R-(q-c)d=(1-qc-t/2)(q-t)\ge0.
$$

The nonnegativity uses the dot product of two unit vectors.
For the strict upper bound on $e_R$ substitute
$c+t\le\sqrt2<1.41422$ and $q<.866026$.

## 5. Two uses of the same square $O$

We need one number $0\le J\le(1-q)/2$ that works simultaneously in

$$
\begin{aligned}
u&\ge1-J,\\
U_O(n')/B'&\ge q+r+2J(1-r)
\quad\text{if }B'>0,\quad 0\le r=A'/B'\le1.
\end{aligned} \tag{F}
$$

All coordinates here use the exchanged walls. Let $\beta=x(O)$
and $\gamma=y(O)$ in this order. By (2) in
[the nine-square argument](NINE.md),
$\beta+\gamma\le a+b-q\le a<1/5$. The actual square $R$ contains
the point $(u,v+c)$ in distance coordinates, with $c$ still from $R$.
Set $Y_0=v+c-\beta$. Then $3/10\le Y_0\le q$.

It suffices for the first inequality in (F) to find a point
$(X_0,Y_0)$ in the reference square of $O$ with $X_0\ge1-J$.
Indeed a separator from $O$ to $R$ has positive first coefficient by
(B), since $u>\gamma$ and $|v-\beta|<q$. Compare the actual points
$(X_0+\gamma,Y_0+\beta)$ and $(u,v+c)$ on this separator. Their
second coordinates agree, so $u\ge X_0+\gamma$.

In the rest of this section $c,t,p,d,\phi$ refer to **$O$**. Choose
$J$ by the following table, taking either applicable row at a shared
endpoint.

| Orientation of $O$ | $J$ |
|---|---|
| $0^\circ$ to $30^\circ$ | $(1-q)/2$ |
| $30^\circ$ to $60^\circ$ | $0$ |
| $60^\circ$ to $90^\circ$ | $(1-p)/2$ |

For the first two rows, if $Y_0\ge t$ take the point on the segment
joining $(p+d,t)$ to $(d,c+t)$. Its first coordinate satisfies

$$
cX_0=cd+p(c+t-Y_0)=q+p(c-Y_0)\ge q+p(c-q).
$$

If $c\le q$, the last expression is at least $c$ by $p\le1$.
If $c\ge q$, it is at least $(q+c)/2\ge c(1+q)/2$ by $p\ge1/2$.
If $Y_0\le t$, use the segment from $(p,0)$ to $(p+d,t)$.
Now $X_0=p+dY_0/t$. In the first row $Y_0/t\ge3/5$ and
$p+3d/5\ge1$. In the second $Y_0/t\ge3/10$ and $p+3d/10\ge1$.
Both linear bounds follow by checking the two ends of the respective
arcs.

For the last row, $p\ge q$ and $p\le1$. Set $j=-d\in[0,1/2]$.
The segment from $(p-d,0)$ to $(p,t)$ gives
$X_0=p+j(1-Y_0/t)\ge(1+p)/2$. Indeed $t=qp+j/2$ and
$t\le1+p-2qj$ by $p\ge q$, $j\le1/2$. Consequently

$$
2j(t-q)=j^2-2qj(1-p)=(1-p)(1+p-2qj)\ge(1-p)t .
$$

This proves the first part of (F) for all three rows.

For the second part of (F) evaluate $rD_y+D_x$ on the reference
square. In the first row use $(d,c+t)$ and
$c+t+rd\ge1+qr$ by $c+t\ge1$ and $c+t+d\ge1+q$.
In the second row use the point just constructed at $Y_0=q$,
with first coordinate at least 1. In the last row use $(p,t)$ and
$t+p\ge1+q$, so $t+rp\ge q+r+(1-p)(1-r)$.
The linear bounds at the first and last rows follow by the arc
observation. Thus the same $J$ works throughout (F).

## 6. Using a second separator to finish the proof

Keep $n$ as the separator from $Q$ to $R$ and put

$$
F_0=U_Q(n)/A,\qquad D_0=a+F_0-1-\rho .
$$

We will prove

$$
D_0\ge0,\qquad
a\le .123\quad\Longrightarrow\quad \rho+J\le2\kappa a+D_0 . \tag{G}
$$

Here $J$ is the number from (F). Take a separator $n'$ from $O$ to
$Q$, with positive coefficients $A',B'$. Write $r=A'/B'$.
By (B), $q r\le ra+b$, hence $0<r\le q/(q-1/5)<2$.
Since $O$ has nonnegative clearances, (A) gives

$$
U_O(n')\le A'a+B'b+\ell_Q(n'). \tag{17}
$$

For $1/2\le r\le2$ we use $\ell_Q(n')\le A'B'$.
This is the first sector of [the lower-endpoint bound](HEX.md),
after exchanging the walls if $A'<B'$. To see it directly, assume
$B'\le A'\le2B'$, so $A'\ge q$ and $B'\ge1/2$. In the vertex table
for $Q$, if $d\ge0$ and $c\le A'$ use $(0,c)$. When $d\ge0$ and
$c\ge A'$, the angle of $Q$ is at most that of $n'$, so $p\le B'$
and $(p,0)$ works. When $d\le0$, use $(-d,c)$ and
$-2A'd+c=A't+(1-2qA')c\le A'$ to get
$-A'd+B'c\le B'(-2A'd+c)\le A'B'$.

### When $1\le r\le2$

We have either $F_0\ge1$ or $\ell_Q(n')\le B'F_0$.
Indeed, when $d\le0$ the bottom vertex gives $F_0\ge p-d\ge1$
by the arc observation on $[60^\circ,90^\circ]$.
When $d\ge0$, we claim $F_0\ge c$. The vertex $(p,0)$ suffices if
$p\ge c$. Otherwise $2qt\le c$ and
$p+d-t-c=(q-1/2)c-(3/2-q)t\ge0$.
Since $B\ge-A$, the vertex $(p+d,t)$ then gives $F_0\ge c$.
Now $\ell_Q(n')\le B'c$ as claimed.

If $F_0\ge1$, then $D_0\ge a-\rho\ge0$. Otherwise use
$U_O(n')\ge qA'+B'$ in (17), giving
$D_0\ge(r-1)(q-a)\ge0$.
Also $2A'B'\le q(A'+B')$ by $A'+B'\le2q$ and
$4A'B'\le(A'+B')^2$. The sum bound follows from the unit-direction
identity $A'^2-A'B'+B'^2=q^2$.
Using $\ell_Q(n')\le A'B'$ in (17) and $b<q$ now gives

$$
A'a>qA'/2+(1-3q/2)B'\ge(1-q)A'.
$$

Thus $a>1-q>.123$, proving (G) on this range.

### When $0<r\le1$

Use a bottom vertex $(l,0)$ of the reference square of $Q$.
Then $l\le F_0$ and $\ell_Q(n')\le A'l\le A'F_0$.
Combine (F) with (17) to obtain

$$
(1-r)(\rho+2J)\le rD_0 . \tag{18}
$$

Thus $D_0\ge0$, and if $r\le1/2$ we already have $\rho+J\le D_0$.
For $1/2\le r\le1$ use the stronger endpoint bound
$\ell_Q(n')\le A'B'$ in (17). This gives
$\rho+2J(1-r)\le r(a-(1-B'))$.

Put $m=.5358\le2\kappa$, $w=r(1-r)$ and
$f(r)=(m+2w/5)(r-1/2)^2$. We have $1-B'\ge f(r)$.
Indeed $B'^2(1-w)=q^2$ gives

$$
(1-w)(1+B')(1-B')=(r-1/2)^2.
$$

Also $B'(1-w)=q\sqrt{1-w}\le q(1-w/2)$. Therefore

$$
(m+2w/5)(1-w)(1+B')
\le(m+2w/5)\big(1+q-(1+q/2)w\big)\le1 .
$$

The last step uses $m(1+q)\le1$ and
$2(1+q)/5\le m(1+q/2)$. We have proved

$$
\rho+2J(1-r)\le r(a-f(r)). \tag{19}
$$

### Two rational inequalities

Suppose $a\le .123$. We want
$E_0=r(ma+D_0-\rho-J)\ge0$.
Using (18) and $m$ times (19) gives

$$
E_0\ge mrf(r)+(1+m-2r)\rho+[2(1+m)(1-r)-r]J .
$$

For $1+m-2r\ge0$, discard the term with $\rho$. If the coefficient
of $J$ is nonnegative we are done. Otherwise use $J\le .067$ and
$f(r)\ge m(r-1/2)^2$. The resulting lower bound is positive.
Indeed with $h=r-.92\ge-1/2$ it expands as

$$
\begin{aligned}
&m^2r(r-1/2)^2+[2(1+m)(1-r)-r]\cdot .067\\
&=.28708164h^3+.5052636864h^2-.000299307312h+.00141368119232\\
&\ge .35h^2-.0003|h|+.0014>0 .
\end{aligned}
$$

If $1+m-2r\le0$, use (19) to bound $\rho$ from above instead.
After collecting terms,

$$
E_0/r\ge(2r-1)f(r)+(3-4r)J+(1+m-2r)a.
$$

Now $r\ge3/4$, so replace $J$ by $.067$ and $a$ by $.123$.
With $h=r-.9$ we have $|h|\le1/5$ and

$$
\begin{aligned}
&(2r-1)f(r)+(3-4r)\cdot .067+(1+m-2r)\cdot .123\\
&=-.8h^5-1.6h^4-.0084h^3+1.01392h^2-.006032h+.0004938\\
&\ge .94h^2-.0061|h|+.00049>0 .
\end{aligned}
$$

Both final quadratics have positive leading coefficient and negative
discriminant. This proves (G) since $m\le2\kappa$.

### Contradiction

By (A) and (16),

$$
Au\ge Aa+U_Q+B(b-v)-\ell_R
\ge A(a+F_0-e_R).
$$

The second inequality uses $B(b-v)\ge qB$. Since
$T=u+(v+e_R)/2<1+\rho-\kappa a$ and $v\ge0$, it follows that

$$
\kappa a+D_0<e_R/2.
$$

Now $D_0\ge0$ and (16) imply $a<.123$, so the second part of (G)
applies. Yet $u\ge1-J$ from (F) and the same strict inequality for
$T$ give

$$
\rho+J>\kappa a+e_R/2>2\kappa a+D_0 ,
$$

contradicting (G). This proves (14) and completes both estimates used
in [the nine-square proof](NINE.md).
