# Three empty corners in an equilateral triangle

Let $n\ge 1$ closed unit squares fit in an equilateral triangle of side $L$.
Their orientations and positions are arbitrary. Their interiors are pairwise
disjoint, and boundary contacts are allowed. Then

$$
L\ \ge\ C_n=\sqrt{1+4n/\sqrt3}.
$$

This estimate uses the area left empty at each vertex. We make no priority
claim for it. For the [lattice series](SERIES.md) it improves on the lattice
bound at $n=232$ and $254$.

## A square cannot reach the tip

Choose a vertex as the origin and its inward angle bisector as the positive
$x$-axis. The two inward unit normals are $u_\pm=(1/2,\pm\sqrt3/2)$.
For a square with orthonormal edge directions $e,f$, write
$w(u)=(|e\cdot u|+|f\cdot u|)/2$ for its half-width in a unit direction $u$.
If $p$ is its centre, containment gives $p\cdot u_\pm\ge w(u_\pm)$.
The normals sum to $(1,0)$. Thus every point of the square has

$$
x\ge w(u_+)+w(u_-)-w((1,0)).
$$

After exchanging the edges, reversing directions and reflecting in the
bisector if needed, write $e=(c,s)$, $f=(-s,c)$ with $c\ge s\ge 0$ and
$c^2+s^2=1$. Using $|a+b|+|a-b|=2\max(|a|,|b|)$ gives

$$
2x\ge\max(c,\sqrt3s)+\sqrt3c-c-s.
$$

* If $c\ge\sqrt3s$, then $s\le 1/2$ and $c\ge\sqrt3/2$. The right side
  is $\sqrt3c-s\ge1$.
* Otherwise the angle of $e$ lies between $30^\circ$ and $45^\circ$.
  Here $c+s\ge(1+\sqrt3)/2$, since cosine plus sine is increasing on
  that interval. The right side is $(\sqrt3-1)(c+s)\ge1$.

In either case $x\ge1/2$.

## Counting the area

The tip cut off at $x=1/2$ has altitude $1/2$, base $1/\sqrt3$, and
area $\sqrt3/12$. A square can touch its cut edge. The three tips have
disjoint interiors. Indeed, each lies within distance $1/\sqrt3$ of its
vertex, and the ordinary area bound gives $L\ge\sqrt{4/\sqrt3}>2/\sqrt3$.
Consequently $n\le(\sqrt3/4)L^2-\sqrt3/4$, as required.

## Comparison with the lattice

At $n=m(m-1)/2+1$ write $V_m=m+2/\sqrt3$ and $A_n=\sqrt{4n/\sqrt3}$.
Then $C_n^2-A_n^2=1$ and

$$
C_n^2-V_m^2=\frac{2(m-1)(m-2)}{\sqrt3}-m^2-\frac13.
$$

| $m$ | $n$ | Lattice $V_m$ | Area $A_n$ | Three tips $C_n$ |
|---:|---:|---:|---:|---:|
| 22 | 232 | 23.154701 | 23.146945 | 23.168536 |
| 23 | 254 | 24.154701 | 24.219576 | 24.240212 |

Decimals are for orientation only. Run
`python3 -IB tools/check_corner_area.py` from this directory for the exact
comparisons. The geometric proof is above. Neither row establishes
attainment of the bound.
