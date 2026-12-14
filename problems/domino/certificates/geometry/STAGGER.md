# A rectangle bound from staggered rows of points

[Related results](README.md) · [Nine squares and fixed heights](PROOF.md) · [Sources](REFERENCES.md) · [Lean proofs](../../lean/README.md)

Consider unit squares at arbitrary angles in a rectangle of width $W$ and height $H$. Contact is allowed, interiors must be disjoint. We place points so that **every square contains a point in its interior**. Each point can then serve at most one square.

## The bound

Write $d=\sqrt2-1/2$ and $q=\sqrt3/2$. For integers $m\ge2$ and $k\ge1$,

$$
W<m,\qquad H\le2d+(k-1)q
\quad\Longrightarrow\quad
n\le km-\lceil k/2\rceil .
$$

Consequently, if $k\le H\le2d+(k-1)q$ and $km-\lceil k/2\rceil<n\le km$, the least width for $n$ squares is exactly $m$. An $m$ by $k$ grid attains it. In particular the least width for $2m$ squares is $m$ throughout

$$
2\le H\le 2\sqrt2-1+\frac{\sqrt3}{2}.
$$

The assertion for $m=1$ follows by projection and a vertical stack. This even-count range extends past the upper endpoint of the [all-count theorem](PROOF.md).

## The points

Assume $W>0$ and increase the height to its allowed maximum. Put $p=W/m<1$. On line $y=d+jq$, for $j=0,\ldots,k-1$, mark the following horizontal coordinates.

| Row | Coordinates | Count |
|---|---|---|
| $j$ even | $p,2p,\ldots,(m-1)p$ | $m-1$ |
| $j$ odd | $p/2,3p/2,\ldots,(m-1/2)p$ | $m$ |

There are $km-\lceil k/2\rceil$ marks. We show that every square captures one. We treat the two outer bands, the triangles between rows, then the two narrow regions along the side walls.

Use orthogonal unit edge vectors $(c,s),(-s,c)$ with $c,s\ge0$. Write $h=(c+s)/2$. The centre is at least $h$ from each wall. A point whose horizontal and vertical distances from the centre are both strictly below $1-h$ is interior. Each of its two absolute projections on the edge directions is strictly below $(c+s)(1-h)=2h(1-h)\le1/2$.

### Below the lowest row and above the highest row

Consider a centre below or on the lowest row. Its vertical distance $e$ from that row satisfies $0\le e\le d-h<1/2$. The point directly above the centre on the row is interior by the inscribed disc. Suppose two consecutive marks bracket this point, at horizontal distances $f,p-f$. If both marks miss the interior, they cannot violate opposite bounds along the same square axis because their distance is less than one. They cannot violate the same bound on the same side because the segment between them contains an interior point.

They must therefore miss on different axes. By the triangle inequality, exchanging $c,s$ if needed, this requires

$$
cf+se\ge1/2,\qquad s(p-f)+ce\ge1/2 .
$$

Multiplying by $s,c$ respectively and adding yields $csp+e\ge h$. Since $e\le d-h$, this gives $c+s-csp\le d$. But

$$
c+s-cs=1-\tfrac12(c+s-1)^2\ge\sqrt2-1/2=d .
$$

If $cs>0$, then $p<1$ makes $c+s-csp>d$. If $cs=0$, that expression is $1>d$. Either way we have a contradiction.

Beyond the end marks of an even row, the distance to the nearest mark is horizontally at most $p-h$ and vertically at most $d-h$, both less than $1-h$. Beyond an odd row the centre would be less than $p/2<1/2$ from a side wall, which is impossible. Reflect vertically for the top band. These arguments include a single row or a row with just one mark.

### Triangles between consecutive rows

Join each pair of successive marks in one row to the mark opposite their midpoint on the neighbouring row. The triangles have side lengths $p$ and $\sqrt{p^2/4+q^2}$, all strictly below one.

If the centre lies in a closed triangle of this kind, a vertex must lie inside the square. Use the square's axes with origin at its centre. On either axis the three vertex coordinates have range less than one. We may choose the sign of that axis so that all three coordinates exceed $-1/2$. Indeed if any is at most $-1/2$, all are below $1/2$, so reverse the sign. Do this independently for the two axes. A vertex outside the interior must now have a coordinate at least $1/2$, so its coordinate sum is positive. If this held for all vertices their convex hull could not contain the origin.

### The regions along the sides

Between rows, the triangles just constructed fill the strip from the segment joining the two leftmost marks to the segment joining the two rightmost marks. This follows by taking the marks in order of horizontal coordinate and using each consecutive triple. It remains to consider a centre between one of these end segments and the wall.

After reflection and translation suppose the wall is $x=0$ and the end marks are $A=(p,0)$ and $B=(p/2,q)$. Write the centre as $(p-r,u)$. The wall constraint and the sloping segment give

$$
0\le r\le p/2,\qquad 0\le u\le2rq/p,\qquad r\le p-h .
$$

Put $R=p/2-r$ and $v=q-u$. Choose the square axes again after reflection. The two displacement vectors from the centre are $(r,-u)$ and $-(R,-v)$. If a mark with pair $(a,b)=(r,u)$ or $(R,v)$ misses the interior, $a\le p/2<1/2$ leaves only the following possibilities.

$$
\text{I}\quad sa+cb\ge1/2,\qquad
\text{II}\quad sb-ca\ge1/2 .
$$

All four pairs of failures lead to contradictions, with the first entry referring to $A$.

* **I, I.** Adding yields $sp/2+cq\ge1$. If $s>0$, then $sp/2+cq<s/2+cq\le1$ by Cauchy–Schwarz. If $s=0$, use $q<1$.
* **I, II.** Here $c>0$, and $r\le p-h<1-h$ gives
  $u\ge(1/2-sr)/c\ge s/2+(1-s)^2/(2c)\ge(1-s+s^2)/2\ge3/8$.
  Since $v\ge1/2$, this contradicts $q<7/8$.
* **II, II.** We get $u,v\ge1/2$, contrary to $q<1$.
* **II, I.** Since $u\ge1/2$, we have $r\ge p/(4q)>p/4$. Then $R<1/4$ and $v\le q-1/2<3/8$. This gives $R^2+v^2<1/4$, putting $B$ in the open inscribed disc.

Thus no centre is missed. The strict horizontal spacing $p<1$ lets us include equality in the height bound.

## Domino consequences

Write $D(n)$ for the least $L$ admitting $n$ squares in $2L$ by $L$. In each row below, $k\le m/2\le2d+(k-1)q$. A smaller domino would have width less than $m$ and the bound above would exclude the indicated counts. The grid attains them at $L=m/2$.

| $m$ | $k$ | Number of marks | $n$ | $D(n)$ |
|---|---|---|---|---|
| 3 | 1 | 2 | 3 | $3/2$ |
| 4 | 2 | 7 | 8 | $2$ |
| 5 | 2 | 9 | 10 | $5/2$ |
| 6 | 3 | 16 | 17, 18 | $3$ |
| 7 | 3 | 19 | 20, 21 | $7/2$ |
| 8 | 4 | 30 | 31, 32 | $4$ |
| 10 | 5 | 47 | 48–50 | $5$ |
| 12 | 6 | 69 | 70–72 | $6$ |
| 14 | 7 | 94 | 95–98 | $7$ |

Three further arguments complete the list.

* **One or two.** Projection gives $D(n)\ge1$ and one row attains it.
* **Five through eight.** In a rectangle of width $W<4$ and height $H<2$, put four marks at $p,2p,3p,4p$ on the horizontal midline with $p=W/5$. Repeat the outer-band proof with $d$ replaced by $H/2$. Its key strict estimate holds since $c+s-1=2cs/(1+c+s)\ge(2\sqrt2-2)cs$, so $p<4/5<2\sqrt2-2$ gives $c+s-csp\ge1>H/2$. Thus at most four squares fit. A four-by-two grid gives $D(n)=2$ for $5\le n\le8$.
* **Sixteen.** Turn the domino through a right angle. If $L<3$, the width is below $3$ and the height below $6$. Take $m=3,k=6$, since $2d+5q>6$. The six rows of two and three alternating marks give only fifteen points. A six-by-three grid gives $D(16)=3$.

Counting eight just once, this gives 25 values. The [formal list](../../lean/stagger/MeshSummary.lean) is `Stagger.all_cases`. The [general width theorem](../../lean/stagger/MeshExact.lean) uses the index of the last row, one less than the number $k$ of rows here. The triangle and corner arguments have classical precedents. See [sources and overlapping results](REFERENCES.md) for these and for earlier proofs of some of the same values.
