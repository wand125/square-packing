# Ten squares and the three corners

**Theorem.** For ten closed unit squares with disjoint interiors and arbitrary
positions and orientations, the minimum side of the enclosing equilateral
triangle satisfies

$$
  2+\frac{5.744}{\sqrt3}\ \le\ s_\triangle(10)\ \le\ 2+2\sqrt3 .
$$

Boundary contact is allowed. Every square can rotate independently.
The lower endpoint is about $5.31630$. This strengthens the [three-cut lower bound](https://github.com/wand125/square-packing/blob/00fa68f29e3a31c77f9db813842f87466b1ec076/problems/triangle/certificates/geometry/TEN.md) by
$.004/\sqrt3$. The four-plus-six arrangement attributed to [Erich Friedman](https://erich-friedman.github.io/packing/squintri/)
in Section 5 there leaves a gap of
$.256/\sqrt3$. These bounds leave the optimum undetermined. Both bounds scale with the common square side.

We use Sections 1–3 of that proof, cited below as **Cuts**, and the
[hexagon lemma](https://github.com/wand125/square-packing/blob/00fa68f29e3a31c77f9db813842f87466b1ec076/problems/triangle/certificates/geometry/HEX.md), cited as **Hex**. The new constraint involves **two different squares**.
If the two sections through one square were too short, its clearance
and orientation would rule out separation from the adjacent corner square. All decimal constants in the proof are exact rationals.

## 1. Each corner has a square

Keep $q=\sqrt3/2$, $Y=.939$ and the F threshold $.14$ from Cuts.
Suppose the proposed lower bound fails. As before, enlarge the
container if necessary so that its altitude $H$ satisfies

$$
  2+3q\le H<2+2q+.872.
$$

For each side write $m$ for the square's minimum distance to its line.
Mark F if $m<.14$ and J if $.14\le m<.872$. Moving the side inward by
$.14$ or $.872$ and applying the seven- or five-square bound gives at
least four F and at least six marks in total on this side. Indeed
$H-.14<1+4q$ since $.866025<q<.866026$, and $H-.872<2+2q$.

The sum of the three clearances equals $H$ minus the sum of the three
half-widths. The [half-width bounds for a single square](https://github.com/wand125/square-packing/blob/00fa68f29e3a31c77f9db813842f87466b1ec076/problems/triangle/certificates/geometry/FIVE.md) in Section 2
therefore put it between $2+3q-39/20>3\cdot.872$ and
$1+q+.872$. Each square gets at most two marks.

Take two walls with clearances $x,y$. Among the squares with $x<.14$,
any two $y$ values differ by more than $q-.14$, by Hex (1).
There are exactly four such squares since $4(q-.14)>1+q+.872$.
For the least $y$ of the four,

$$
 x+y<.14+1+q+.872-3(q-.14)<q.
$$

Exchanging $x,y$ gives a square with $y<.14$ and $x+y<q$.
These must be the same square, since any two with $x+y<q$ would
violate Hex (1). Every FF square at this corner has $x+y<q$.
Thus there is one FF square per corner. The twelve F marks leave
six squares with one F each and one square with none. There are
at least six J marks.

## 2. Lengths contributed by two marks

Use the phase $a=|\sin(2\phi)|$ for an edge at angle $\phi$ to a side.
Keep $h=\max(h_0,h_1)$ from Cuts, where

$$
 h_0(a)=1.1937-.2433a,\qquad h_1(a)=1.21688-.2677a .
$$

The lengths we count for F and J respectively are

$$
 f_m(a)=\min\{1+a^2/8,\ h(a)+2m\},\qquad
 j(a)=\min\{1,.134/a\},\quad j(0)=1 .
$$

Indeed the last inequality of Cuts (1) allows the extra $2m$ in
the linear terms since $a\le1$, and the middle inequality for F
follows from $1+a^2/8\le1.125<2(Y-.14)$. For J use
$2(Y-.872)=.134$. The remaining inequalities follow exactly as
in Cuts (2) since $j$ is no larger than the former J bound. Each
counted segment, except for its endpoints, lies in the square's
interior. A single F gives at least $.9504$ and a single J at
least $.134$.

For two marks let $a,b$ be the phases. By Cuts (3),

$$
 a^2-\sigma ab+b^2=3/4\quad(\sigma=1\text{ or }-1),\qquad
 a+b\le\sqrt3<1.733 .
$$

**FF gives at least $1.96705$.** Two quadratic terms give at least
$2$, and two linear terms give at least $2(1.21688)-.2677(1.733)$.
In the mixed case use $a\le.48+a^2/1.92$ from $(a-.96)^2\ge0$.
Replacing the resulting constant by a multiple of $a^2-\sigma ab+b^2$
gives

$$
 h_0(a)+1+b^2/8-1.96705
 \ge .01976925a^2-.146488\sigma ab+.271488b^2\ge0,
$$

since $.146488^2<4(.01976925)(.271488)$.

**JJ gives at least $.30945$.** This is immediate if either term
is $1$. Otherwise their sum is at least $.536/(a+b)\ge.536/\sqrt3$.

**FJ gives at least $1.14623$.** Write $x$ for the F clearance, and
use $a$ for F and $b$ for J. Suppose instead

$$
 f_x(a)+j(b)<1.14623. \tag{1}
$$

The quadratic term of $f_x$ is impossible. Indeed

$$
 b\le a/2+q\sqrt{1-a^2}\le a/2+.866026-.433a^2,\qquad
 j(b)\ge.285106-.151652b.
$$

The first bound follows from the phase relation and
$\sqrt{1-a^2}\le1-a^2/2$. The second follows by multiplying by $b$
when $j(b)<1$ and using $.285106^2<4(.134)(.151652)$.
Substitution gives

$$
 1+a^2/8+j(b)-1.14623
 \ge .190665316a^2-.075826a+.285106-.151652(.866026)-.14623>0
$$

by the negative discriminant.

Thus $f_x(a)=h(a)+2x$. Write $j_0$ for the former J bound of Cuts.
Since $j\ge(67/69)j_0$, the former FJ inequality
$h(a)+j_0(b)\ge1.1426$ and $h(a)\ge.9504$ give

$$
 f_x(a)+j(b)\ge.9504+(67/69)(.1922)+2x .
$$

Combining with (1) gives $x<.0047$. Also $a>.76$ by
$h_1(.76)+.134>1.14623$, and $b>.65$ by
$.9504+.134/.65>1.14623$.

## 3. The separating direction rules out (1)

Place the F wall at the bottom and the J wall on the left, using a
reflection if necessary. Let $P$ be the FF square at their corner,
$Q$ the FJ square of (1). Write $u$ for left clearance and $v$ for
bottom clearance. Then the differences from $P$ to $Q$ satisfy

$$
 0<\Delta u<.872,\qquad -.14<\Delta v<.0047 .
$$

Use the unit separating normal $(A,-T)$ of Hex pointing from $P$ to $Q$.
With $u,v$ also denoting the signed distances of a point from the
two walls, take the projection $Au+Cv$, which is $q$ times the ordinary
scalar projection onto the normal. Here $C=A/2-qT$ is the coefficient
called $B$ in Hex. Set $D=A\Delta u+C\Delta v$ and $\kappa=2-2q$.
Hex Section 4 gives

$$
 D\ge q\max\{|A|,|C|,|A-C|\}.
$$

Hence $A>0$ since otherwise $D\le.14|C|$. If $C<0$,
$q(A-C)\le D<.872A-.14C$ implies $-C<.009A$.
Then Hex (6) gives $D/A\ge q+(\kappa-.009)/5$, contradicting
$D/A<.872+.14(.009)$.

For $C\ge0$, put $M=\max(A,C)$ and $r=\min(A,C)/M$.
Exchanging walls if needed to apply Hex (6) yields

$$
 q+\frac{\max\{0,\kappa-r,r-1+\kappa\}}5
 \le D/M<.8767 .
$$

It follows that $.21<r<.79$. If $M=C$ we would have
$D/C<.872(.79)+.0047<q$. Thus $r=C/A$. The identity
$A^2(1-r+r^2)=3/4$ gives $A>.948$ since $1-r+r^2<.8341$.

Choose a unit edge of $Q$ with angle $\phi$ in $[0^\circ,90^\circ]$
from the horizontal. Here $a=\sin(2\phi)>.76$ and
$b=|\sin(2\phi-120^\circ)|>.65$. The first implies
$\phi<67.5^\circ$. If $\phi\ge60^\circ$, the second sine would
be at most $\sin(15^\circ)<.65$. So $\phi<60^\circ$.
Also $c=\cos\phi<.91$, since $4c^2(1-c^2)=a^2>.76^2$.

Translate each square separately until both clearances vanish, as in
Hex Section 2. In these positions write $U_P$ for the maximum of $Au+Cv$
on $P$, and $\ell_Q$ for its minimum on $Q$. The vertex $(u,v)=(0,c)$
of $Q$ gives $\ell_Q\le Cc$. Let $\ell_*$ denote the minimum in the same
reference position when one edge is parallel to the normal. By the
endpoint table of Hex it is either
$AC$ or $C(A+T)$ with $T\ge0$ in the latter case. Hence
$\ell_*\ge AC$. By Hex (3) and (4),

$$
 .872+.0047r>D/A\ge (U_P-\ell_Q)/A\ge q+r(A-c).
$$

But $r(A-c-.0047)>.21(.948-.91-.0047)>.872-q$.
This contradiction proves the FJ estimate.

## 4. Sum over the three lines

If the square without F has $w$ J marks, their contribution is at
least $e_w$ with $(e_0,e_1,e_2)=(0,.134,.30945)$. At least $6-w$
of the six single-F squares have a J as well. Summing the lengths
gives at least

$$
 3(1.96705)+(6-w)(1.14623)+w(.9504)+e_w
 \ \ge\ 12.69632 ,
$$

since the three values at $w=0,1,2$ are respectively
$12.77853$, $12.71670$, $12.69632$. On each line the counted open
segments are disjoint. But the three lines together have length

$$
 3(H-Y)/q<6+3(1.933)/q<12.696112 .
$$

This proves the lower bound. The [rational checks](check_corners.py)
verify the constants in this supplement using the Python standard
library. Run `python3 -IB check_corners.py` with Python 3.10 or later.
