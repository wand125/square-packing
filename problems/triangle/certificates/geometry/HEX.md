# Two unit squares at a 60-degree corner

[Five and six squares](FIVE.md) · [Nine squares](NINE.md) · [Further projection inequalities](ANGLES.md)

## 1. Clearance differences

Set $q=\sqrt3/2$, $\kappa=2-2q$ and $\delta=1-q$.
The signed distances from a point $(X,Y)$ to the left and bottom
walls of the corner are

$$
 u=qX-Y/2,\qquad v=Y
$$

For a closed unit square $S$ let $u_S=\min_S u$ and $v_S=\min_S v$.
Suppose $P,Q$ are two such squares with disjoint interiors. Write
$\Delta u=u_Q-u_P$ and $\Delta v=v_Q-v_P$. We prove

$$
 \max\{|\Delta u|,|\Delta v|,|\Delta u+\Delta v|\}\ge q . \tag{1}
$$

The three strict reverse inequalities describe an open hexagon in the
plane of clearance differences. We also need two sharpenings, valid
in either order of the two wall coordinates.

$$
\begin{array}{ll}
(\Delta u,\Delta v)=(i,j),\quad i,j>0
 &\Longrightarrow i+j\ge q+\kappa\min(i,j,1/5),\\[3pt]
(\Delta u,\Delta v)=(j,-i),\quad 0<i<q,\ j\ge q
 &\Longrightarrow j\ge q+\kappa\min(i,q-i,1/5).
\end{array} \tag{2}
$$

**Separating direction.** Choose a unit normal that weakly separates
the squares, pointing from $P$ to $Q$. It can be chosen parallel
to an edge of one of the squares. Indeed, $P-Q$ is a convex polygon.
Its interior is the difference of the two interiors. To see this, the
difference of the centres is interior, and contraction of $P-Q$ about
that point by any positive factor less than one gives differences
of interior points. Every interior point belongs to such a contraction.
Thus the origin lies outside the interior. An edge half-plane inequality
is violated or met with equality at the origin. The edge normal separates
the two squares. That edge of the difference polygon comes from an
exposed edge of at least one summand, and the normal is parallel to
another edge of the same square.

For the estimates below, any separating direction suffices. Let
$(A,-T)$ be the unit normal and $B=A/2-qT$. Thus

$$
 Au+Bv=q(AX-TY),\qquad A^2+T^2=1 .
$$

We may reverse the axis and exchange the squares together, and may
exchange the two walls, so that $A\ge |B|$. Indeed the reflection
exchanging the walls interchanges $A,B$, and preserves the normal's
length. Now $-A/(2q)\le T\le3A/(2q)$, hence
$A\ge1/2$ and $-1/2\le T\le q$.

Translate a square, without rotation, until both its clearances
are zero. Call this its reference position and denote the minimum
and maximum of $Au+Bv$ there by $\ell,U$. Returning $S$ to its
actual position adds $Au_S+Bv_S$ to both ends. Thus separation requires

$$
 A\Delta u+B\Delta v\ \ge\ U_P-\ell_Q \tag{3}
$$

## 2. Four vertices and the lower endpoint

Choose one unit edge direction $(c,t)=(\cos\varphi,\sin\varphi)$ in the
first quadrant. Put $p=c/2+qt$ and $d=qc-t/2$. Applying the wall
coordinates to the edge vectors $(c,t)$ and $(-t,c)$ gives
$(d,t)$ and $(-p,c)$. Translating to zero clearances gives these vertices.

| Orientation | Reference vertices $(u,v)$ |
|---|---|
| $0^\circ$ to $60^\circ$ | $(0,c),(p,0),(p+d,t),(d,c+t)$ |
| $60^\circ$ to $90^\circ$ | $(0,c+t),(-d,c),(p-d,0),(p,t)$ |

Let $\ell_*$ be the lower endpoint when a square edge is parallel to
the normal. Write $U_0,U_{60}$ for the upper endpoints at orientations
$0^\circ,60^\circ$ respectively. Substitution into the table gives

| Range | Edge direction in the aligned case | $\ell_*$ | $U_0$ | $U_{60}$ |
|---|---|---|---|---|
| I. $T\le0$ | $(A,-T)$ | $AB$ | $qA+B$ | $A+qB$ |
| II. $T\ge0,\ B\ge0$ | $(T,A)$ | $B(A+T)$ | $(q+1/2)A$ | $A+qB$ |
| III. $B\le0$ | $(T,A)$ | $BT$ | $(q+1/2)A$ | $A$ |

In the aligned case the upper endpoint is $\ell_*+q$, because
the unscaled projection has length one.

**Claim.** For every orientation, $\ell\le\ell_*$.

**I.** Here $A\ge q$ and $B\ge1/2$. For $d\ge0,\ c\le A$ use
$(0,c)$, giving $Bc\le BA$. For $d\ge0,\ c\ge A$ the square angle
is at most the angle of the normal, hence $p=\cos(60^\circ-\varphi)\le B$.
Use $(p,0)$. For $d\le0$ use $(-d,c)$. Since $2qA\ge1$ we have
$-2Ad+c=At+(1-2qA)c\le A$, so $-Ad+Bc\le B(-2Ad+c)\le AB$.

**II.** Here $A\ge q$ and $0\le T\le1/2$. For $d\ge0$ the vertex
$(0,c)$ gives $Bc\le B(A+T)$. For $d\le0,\ c\le T$ use $(0,c+t)$,
since $c+t\le T+A$ on this arc. For $d\le0,\ c\ge T$ we have
$t\le A$, so $(-d,c)$ suffices by

$$
 -Ad+Bc=At/2-(qA-B)c\le A^2/2-(qA-B)T=B(A+T).
$$

**III.** Here $1/2\le T\le q$. For $d\le0$ use $B(c+t)\le BT$.
For $d\ge0,\ c\ge T$ use $Bc\le BT$. In the remaining case
$d\ge0,\ c<T$, observe that

$$
 (t+A)(Tt-Ac)=(T-c)(1+At+cT)\ge(T-c)(t+A)
$$

since $(1-t)(1-A)+cT\ge0$. Also $B\ge-1/2$, so $q+B\ge0$.
Use $(d,c+t)$ to obtain

$$
 Ad+B(c+t)=Bc+q(Ac-Tt)\le BT+(q+B)(c-T)\le BT .
$$

## 3. The upper endpoint

Put

$$
 M=\max(A,A-B),\qquad E=\max\{0,\ B-(1-\kappa)A,\ \kappa A-|B|\}.
$$

We prove

$$
 U\ \ge\ \ell_*+qM+E/5. \tag{4}
$$

As the square turns, a maximizing vertex changes only when an edge is
perpendicular to the normal, so another edge is parallel to it.
We must also split at $60^\circ$ where the reference vertex formulas
change. On each intervening arc $U$ is linear in $c,t$ and nonnegative
by the vertex on $v=0$. Its second derivative with respect to angle
in radians is $-U\le0$, so the minimum occurs at an endpoint.
The orientations $90^\circ$ and $0^\circ$ agree. This leaves exactly
the three columns of values above, including the aligned case.

First note that

$$
 A+B\le2q,\quad 2A-B\le2q,\quad
 0\le E\le2(1-M) . \tag{5}
$$

The first two follow by dotting $(A,T)$ with $(q,\mp1/2)$.
For $B\ge0$, use $B-(1-\kappa)A\le2q(1-A)$ and
$\kappa A-B\le\kappa+2q-2A$. For $B\le0$ use
$\kappa A+B\le\kappa+2q-2A+2B$. This proves the last bound.
Consequently $qM+E/5\le q$, settling the aligned orientation.

Write $D=\ell_*+qM$ for the remaining two orientations.

**I.** We have $U_{60}-U_0=(1-q)(A-B)\ge0$ and
$U_0-D=B(1-A)\ge(1-A)/2\ge E/5$.

**II.** Here $M=A$ and $E=\max(0,\kappa A-B)$. First,

$$
 \begin{aligned}
 U_0-D&=A(1-A)/2+(qA-B)T\ge0,\\
 U_{60}-D&=\delta(A-B)+B(1-A)-BT\\
 &\ge(48T^2-22T+3)/56>0 .
 \end{aligned}
$$

For the second line substitute $A-B\ge3/7+6T/7$,
$B\le1/2-6T/7$ and $\delta\ge1/8$. The quadratic has negative
discriminant and positive leading coefficient.

If $E>0$ then $B<\kappa A$ and $1/4<\kappa<27/100$, so

$$
 B(A+T)+E/5\le(3/2+1/5)\kappa A<A/2 .
$$

This proves $U_0\ge D+E/5$. Moreover

$$
 U_{60}-D-E/5=3\kappa A/10-B(A+T-q-1/5).
$$

Since $T=(A/2-B)/q\le6(1/2-B)/5$,

$$
 B(A+T-q-1/5)\le B(11/20-6B/5)
 \le121/1920 < 9/140 \le3\kappa A/10.
$$

The middle estimate follows by completing the square and the last one
uses $A\ge q>6/7$.

**III.** Write $h=-B$. Here $U_0\ge U_{60}$ and
$E=\max(0,\kappa A-h)$. On this arc $A+T\ge q+1/2$,
hence $h\le(q+1/2)(T-1/2)$. By the arithmetic-geometric mean inequality,

$$
 h(q-T)\le(q+1/2)(q-1/2)^2/4=(q-1/2)/8<1/16\le\delta A .
$$

It follows that $U_{60}-D=\delta A-h(q-T)\ge0$. If $E>0$,

$$
 U_{60}-D-E/5=3\kappa A/10-h(q-T-1/5)\ge3(\kappa A-h)/10\ge0 .
$$

This proves (4) throughout.

## 4. Restoring the signs and the order of the walls

Equations (3), (4) and $\ell_Q\le\ell_*$ imply

$$
 A\Delta u+B\Delta v\ge qM+E/5 \tag{6}
$$

In particular, in **any** original orientation pointing from $P$ to $Q$,

$$
 A\Delta u+B\Delta v\ \ge\ q\max(|A|,|B|,|A-B|).
$$

Indeed the left side is unchanged on reversing the normal and exchanging
the squares, or on reflecting the corner and exchanging the two wall
coordinates. The maximum on the right is invariant under both operations
and equals $M$ after normalization. This homogeneous inequality applies
also to nonzero multiples of the normal pointing the same way.

To retain the correction term in (6), work with $A\ge |B|$ and
bound $|Aa+Bb|$ in both orders of the clearance differences $(a,b)$.

**The hexagon.** Suppose $|a|,|b|,|a+b|$ are all below $q$.
For $B\ge0$,

$$
 |Aa+Bb|\le(A-B)|a|+B|a+b|<qA .
$$

For $B\le0$ we have $|Aa+Bb|\le A|a|-B|b|<q(A-B)$.
Both contradict (6), proving (1).

**Two positive differences.** Let $i,j>0$, $m=\min(i,j,1/5)$.
Suppose $i+j<q+\kappa m$, so $i,j<q$. If $B\le0$,
$|Ai+Bj|\le\max(Ai,-Bj)<qA$. For $B\ge0$,

$$
 0< Ai+Bj=A(i+j)-(A-B)j
 < qA+\{B-(1-\kappa)A\}m\le qA+E/5 .
$$

The same proof applies with $i,j$ interchanged, again contradicting (6).

**Opposite signs.** Suppose $0<i<q,\ j\ge q$ and
$j<q+\kappa m$ with $m=\min(i,q-i,1/5)$. Then $Aj-Bi>0$.
Using $i\ge m$ for $B\ge0$ and $i\le q-m$ for $B\le0$ gives

$$
 Aj-Bi<qM+(\kappa A-|B|)m\le qM+E/5 .
$$

In the other order,

$$
 \begin{aligned}
 Bj-Ai&\le A(j-i)<qA,\\
 Ai-Bj&\le Ai-Bq+A(j-q)<q(A-B).
 \end{aligned}
$$

Here $j-q<\kappa m<i$ in the first line, and
$j-q<\kappa m<q-i$ in the second. This also contradicts (6)
and proves both inequalities in (2).
