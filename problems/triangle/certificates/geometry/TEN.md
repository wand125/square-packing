# A three-direction lower bound for ten squares

Let $s_\triangle(n)$ be the least side length of an equilateral triangle
containing $n$ closed unit squares with pairwise disjoint interiors.
The squares can translate and rotate independently. Edges and vertices
may touch.

**Theorem.**

$$
2+\frac{5.74}{\sqrt3}\ \le\ s_\triangle(10)\ \le\ 2+2\sqrt3 .
$$

The lower bound improves on the bound from [nine squares](NINE.md)
by $1.74/\sqrt3-1$, about $0.00458947$. The gap to the upper bound is
$0.26/\sqrt3$, about $0.15011107$. The optimum remains undetermined by
this argument. All terminating decimals used in the proof are exact
rational numbers.

The idea is to cut the triangle by three lines, one parallel to each
side. We bound from below the total length of the intervals they cut
out of the squares. When two lines cross the same square, its one
orientation constrains both lengths at once.

## 1. The sides and their nearby squares

Write $q=\sqrt3/2$ and $H=qL$ for the altitude of a triangle of side
$L$. We use two earlier lower bounds, expressed as altitudes.

* Five squares need at least $2+2q$ by
  [the five-square proof](FIVE.md).
* Seven squares need at least $1+4q$ by
  [the seven-square result](../n7/PROOF.md). This also follows by
  taking $m=4$ in [the direct lattice proof](../series11-23/lean/README.md).

Suppose ten squares fit with $L<2+5.74/\sqrt3$. By enlarging just the
container if necessary we may assume

$$
2+3q\le H<2q+2.87.
$$

This interval is nonempty since $.866025<q<.866026$, by squaring.
Fix one side. Let $m$ denote the minimum inward distance of a particular
square to the line containing that side. Classify the square for this
side alone as follows.

| Symbol | Clearance |
|---|---|
| F | $0\le m<.14$ |
| J | $.14\le m<.87$ |
| Neither | $m\ge .87$ |

Write B for the union of F and J. Each side has at least four F and
at least six B. Indeed, if at most three squares have $m<.14$, moving
the side inward by $.14$ leaves seven squares in altitude less than
$2q+2.73<1+4q$. If at most five have $m<.87$, moving it inward by
$.87$ leaves five squares in altitude less than $2+2q$. Both
contradict the bounds above.

A square has a B designation at **at most two sides**. To see this,
write $W$ for the sum of its three half-widths perpendicular to the
sides. In a unit direction $(u,v)$ the half-width of a square with
unit edge $(c,p)$ is $(|cu+pv|+|cv-pu|)/2$. Choose a horizontal base
and $c,p\ge0$. The three unit normals are $(0,1),(\pm q,-1/2)$.
Expanding gives

$$
W=\frac{(3/2+q)(c+p)+|qc-p/2|+|qp-c/2|}{2}.
$$

The four sign choices yield linear forms in $(c,p)$ with coefficient
pairs
$(q+1/2,q+1/2),(1+q,1/2),(1/2,1+q),(1,1)$.
Their squared norms are at most $2+2q<(39/20)^2$. Thus $W\le39/20$
by Cauchy–Schwarz. The three distances from the centre sum to $H$,
so the three clearances sum to

$$
H-W\ge2+3q-39/20>3\cdot.87 .
$$

## 2. How much length does one line cut out?

Take the parallel at inward distance $Y=.939$ from the chosen side.
For a square of type B the line crosses its interior, since
$m<Y<m+1$. Write $c,p$ for the absolute cosine and sine of the
angle between a square edge and this side, interchanging them if
necessary so that $c\ge p\ge0$. Set

$$
a=2cp,\quad t=c+p,\quad c^2+p^2=1,\quad
0\le a\le1,\quad t^2=1+a.
$$

A positive number $w$ is a lower bound for the length of this section
if

$$
cw\le1,\qquad aw\le2(Y-m),\qquad aw\le2(t-Y+m). \tag{1}
$$

Here is a direct proof that also deals with contact. Orient the
horizontal coordinate so one edge is $(c,p)$ and the other is $(-p,c)$.
Use the square centre as origin and let $d=Y-m-t/2$. The last two
inequalities of (1) mean $2|d|\le t-aw$.
Choose $k\in[-1,1]$ with $2d=k(t-aw)$, taking $k=0$ when $t=aw$.
In coordinates along the square edges, centre a horizontal segment of
length $w$ at

$$
\left(k(1-cw)/2,\ k(1-pw)/2\right).
$$

Its vertical coordinate is $d$. Its two edge-coordinate increments
have magnitudes at most $cw/2$ and $pw/2$, so it is in the closed
square. For $p>0$ both edge coordinates are strictly inside their
limits on the open segment. For $p=0$ we have $c=1$ and $|d|<1/2$
since $m<Y<m+1$. The same conclusion follows.

### Two useful estimates

For all these orientations put

$$
h_0(a)=1.1937-.2433a,\qquad h_1(a)=1.21688-.2677a,\qquad
h(a)=\max\{h_0(a),h_1(a)\}.
$$

We claim

$$
c(1+a^2/8)\le1,\qquad ah(a)\le2(t-Y). \tag{2}
$$

For the first use $a^2\le4p^2$, $c\le1$ and $1-c=p^2/(1+c)\ge p^2/2$.
For the second, set $N=1.414214>\sqrt2$. Since
$1-a=2-t^2\le2N(N-t)$,

$$
\begin{aligned}
(1+t)(.9497-.1213a)
&=.8284(1+t)+.1213(1+t)(1-a)\\
&\le .8284(1+t)+.1213(1+N)2N(N-t)\\
&\le .8284(1+N)<2 .
\end{aligned}
$$

Here $.1213(1+N)2N<.8284$. Multiply by $t-1\ge0$ and use
$a=(t+1)(t-1)$ to obtain $a(.9497-.1213a)\le2(t-1)$.
To add $2(1-Y)=.122$ to the right side, we can add either
$.122a(2-a)$ or $.122a(2.19-1.2a)$ on the left. Indeed
$1-a(2-a)=(1-a)^2\ge0$ and $2.19^2<4\cdot1.2$.
The resulting two left sides are $ah_0(a)$ and $ah_1(a)$.
This proves (2).

### A guaranteed interval for each designation

For F we can use

$$
f(a)=\min\{1+a^2/8,\ h(a)\}\ge .9504,
$$

since $h_0(a)\ge h_0(1)=.9504$.
Indeed (2) implies the first and third inequalities of (1).
The second follows from $af(a)\le1.21688<2(Y-.14)$.

For J use $j(0)=1$ and $j(a)=\min\{1,.138/a\}$ when $a>0$.
Then $j(a)\ge.138$, $cj(a)\le1$, and
$aj(a)\le .138=2(Y-.87)$. For the last part of (1) it suffices
by (2) that $j(a)\le h_0(a)$. For $a\le.15$ the right side
exceeds 1. For $a\ge.15$ the left side is at most $.92<.9504$.

## 3. Two lines through the same square

Let $a,b$ be the parameters from two different sides for one square.
The two doubled angles differ by $120^\circ$ up to sign and multiples
of $180^\circ$, before taking absolute sines. Thus one of the following
equalities holds:

$$
a^2-ab+b^2=3/4,\qquad a^2+ab+b^2=3/4 . \tag{3}
$$

For instance if $x=\sin(2\phi)$, the other signed sine can be written,
up to sign, as $y=x/2\pm q\cos(2\phi)$. Then
$x^2-xy+y^2=3/4$. Taking absolute values gives (3).
In particular $a^2-ab+b^2\le3/4$ and

$$
a+b\le\sqrt3<1.733,\qquad b\le a/2+q<a/2+.867.
$$

For positive $u,v$ we also have

$$
ua+vb\le\sqrt{u^2+uv+v^2}.
$$

Indeed subtract $3(ua+vb)^2$ from
$4(u^2+uv+v^2)(a^2-ab+b^2)$ to obtain
$[(u+2v)a-(2u+v)b]^2$.

**Two F designations.** We claim $f(a)+f(b)\ge1.9669$.
If both minima use the quadratic terms, the sum is at least 2.
If both use $h$, use $h\ge h_1$ twice to get
$2\cdot1.21688-.2677\cdot1.733>1.9669$.
For mixed terms take $h$ at $a$ and the quadratic at $b$. Use
$h(a)\ge h_0(a)=.9504+.2433(1-a)$. We need only show

$$
.2433(1-a)+b^2/8
\ge .12165(1-a^2)+b^2/8\ge .0165 .
$$

The first comparison follows from $(1-a)^2\ge0$. For the second take
$\sigma\in\{1,-1\}$ such that $a^2-\sigma ab+b^2=3/4$. Replace $1$ by
$4(a^2-\sigma ab+b^2)/3$. The difference from $.0165$ becomes

$$
.01855a^2-.1402\sigma ab+.2652b^2\ge0
$$

because $.1402^2<4\cdot.01855\cdot.2652$.

**One F and one J.** We claim $f(a)+j(b)\ge1.1426$.
Use the following three bounds:

$$
j(b)\ge .276-.138b,\qquad
j(b)\ge .3339-.202b,\qquad
j(b)\ge .3186-.184b . \tag{4}
$$

All hold trivially if $j(b)=1$. Otherwise multiply by $b$.
The first follows from $.138(1-b)^2\ge0$, the second from
$.3339^2<4\cdot.138\cdot.202$, and the third from
$.3186^2<4\cdot.138\cdot.184$.
For the quadratic part of $f$ use the first bound to get

$$
1+a^2/8+j(b)\ge 1.276-.138\cdot.867-.069a+a^2/8>1.1426,
$$

by completing the square at $a=.276$. For the other part use $h\ge h_1$
and $.2677a+.202b\le\sqrt{.2677^2+.2677\cdot.202+.202^2}<.4081$.
By the second bound in (4) the sum is at least
$1.21688+.3339-.4081=1.14268$.

**Two J designations.** The third bound in (4) gives
$j(a)+j(b)\ge.6372-.184\cdot1.733>.3183$.

## 4. Adding the intervals

For square $i$ let $F_i,B_i$ be its numbers of F and B designations.
By Section 1, $0\le F_i\le B_i\le2$. For the six possible cases the
total length we have counted on this square is bounded below as shown.
A single expression smaller than or equal to each entry is

$$
P(F_i,B_i)=\frac{8243 F_i+1922 B_i-661}{10000}.
$$

| Designations | $F_i$ | $B_i$ | Length lower bound | $P(F_i,B_i)$ |
|---|---:|---:|---:|---:|
| None | 0 | 0 | 0 | $-.0661$ |
| J | 0 | 1 | .138 | .1261 |
| F | 1 | 1 | .9504 | .9504 |
| JJ | 0 | 2 | .3183 | .3183 |
| FJ | 1 | 2 | 1.1426 | 1.1426 |
| FF | 2 | 2 | 1.9669 | 1.9669 |

Each of the three sides has at least four F and six B, so the sum of
the lengths taken over the three lines is at least

$$
\frac{8243\cdot12+1922\cdot18-661\cdot10}{10000}=12.6902 .
$$

On a single line the open segments belong to pairwise disjoint interiors.
Each lies inside the triangle's section of length $L-Y/q$.
Adding the three available lengths gives strictly less than

$$
6+\frac{3(2.87-.939)}{q}<12.690 .
$$

This contradicts the lower bound, proving the theorem's first inequality.
The argument uses only the five- and seven-square lower bounds.

## 5. Upper bound and comparison

The [1997 packing attributed to Erich Friedman](https://erich-friedman.github.io/packing/squintri/)
([diagram](https://erich-friedman.github.io/packing/squintri/ts10.gif))
places four squares along the bottom and six above them. Indeed at
$L=2+2\sqrt3$ the part above height 1 has side
$L-1/q=2+4/\sqrt3>4$. The row of four fits below its base, and the
[six-square construction](FIVE.md) fits above it. This proves attainment
of the stated upper bound, without any claim that it is the minimum.
For common square side $s>0$ both bounds scale by $s$.

The [arithmetic check](check_ten.py) uses rational comparisons for the
constants and decimal estimates. Run it with Python 3.10 or later from
this directory.

~~~sh
python3 -IB check_ten.py
~~~

The geometric deductions are given above. The script checks the
arithmetic, without searching over positions or angles.
