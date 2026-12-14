# Packing unit squares just below an integer side length

*wand125 · Working draft 1 · 14 December 2026*

## Abstract

How many of the $K^2$ squares of a unit grid can we keep if we shorten both sides of its box? We give a construction that loses fewer than $25K^{3/8}$ squares for every integer $K\ge2$. At each end of a tilted band we put two blocks of columns at the same angle. The second block gains one level. We turn the gap between them into three trapezoids and choose the position of the second block to make the longest fill touch its boundary. The proof uses a finite cover by 2,778 integer intervals up to $2^{92}$ and one set of rational estimates above that point. A separate choice of scales gives a leading coefficient of about $21.649745$ as $K$ tends to infinity.

## 1. The deficiency and the two bounds

Let $s(N)$ be the smallest side of a square containing $N$ closed unit squares with pairwise disjoint interiors. Rotations are allowed. For integer $K\ge2$ put

$$
 c^*(K)=\max\{j\in\{0,\ldots,K^2-1\}:s(K^2-j)=K\}.
$$

The area bound and the grid give $s(K^2)=K$. We use $C=K^2-N$ for the number of squares lost by a particular construction in a box of side **strictly less** than $K$. Removing squares preserves feasibility. Thus $c^*(K)+1$ is the smallest possible $C$. This distinction accounts for both units in the rounding in (1).

**Theorem 1.** For each integer $K\ge2$ we can construct a packing with $0<C<K^2$ and

$$
 \begin{gathered}
 s(K^2-C)<K,\qquad C<25K^{3/8},\\
 \boxed{c^*(K)\le\lceil25K^{3/8}\rceil-2.}
 \end{gathered}\tag{1}
$$

**Theorem 2.** As $K\to\infty$ through the integers,

$$
 \boxed{c^*(K)\le64\left(\frac{\sqrt2}{6}\right)^{3/4}K^{3/8}
                         +O(K^{7/20}).}\tag{2}
$$

The exponent $3/8$ in the upper bound is due to [Sungjoon Ryu, Theorem 1.1](https://github.com/squarepacker/k2-minus-c-upper/blob/v1.1/paper/paper.tex). One of his bounds is $40.62K^{3/8}+1.4\cdot10^{-5}$ for $K\ge3.4\cdot10^{26}$. [Hakan Karakuş](https://github.com/jlevy/squares/issues/1117#issuecomment-7472276309) reports the matching lower order $\Omega(K^{3/8})$. We use the band construction of [Erdős and Graham](https://mathweb.ucsd.edu/~ronspubs/75_06_squares.pdf) and the tilted columns and horizontal layers of [Hong Duc Bui, Sections 3–4](https://arxiv.org/abs/2508.04603v2) and Ryu, Sections 6–8. Our change is to divide each end across its width and fill the space between two different heights.

Two elementary extensions help distinguish a change of scale from a new end construction. Repeating a packing of side $L<K$ in a $d$ by $d$ array gives deficit $d^2C$ at $dK$. If $K-1\le L<K$, adding a border of integer width $j$ along two adjacent sides gives $2j(K-1)+j^2$ further squares in side $L+j$. The deficit at $K+j$ is then $C+2j$. Below we reuse the sloping boundary at progressively smaller scales inside the original box.

Sections 2–4 specify the packing. Section 5 proves (1) up to $2^{92}$ by exact computation. Sections 6–9 prove it for all larger $K$. Section 10 proves (2) independently of the finite calculation. Section 11 compares counts with two constructions of Evan Daniel. This working draft was prepared with AI assistance. The proof has not undergone peer review or formal verification.

## 2. Columns joined to horizontal rows

Write $\mathcal T(\chi,z,L)$ for the trapezoid $0\le x\le L$, $0\le y\le r(x)=\chi+zx$, with $\chi,z,L>0$. Choose a half-angle tangent $0<t<1$ and set

$$
 \begin{gathered}
 a=\frac{1-t^2}{1+t^2},\quad u=\frac{2t}{1+t^2},\quad
 q=1-a,\quad T=u/a,\quad \lambda=1/a,\quad d=1+zT,\\
 w=u-za,\quad Z=\frac{qd}{z\lambda},\quad
 \kappa=(\lambda-1)Z=\frac{q^2d}{z},\quad c=T+\lambda-1 .
 \end{gathered}
$$

Assume $z\le T<1$ and $0<\kappa<T$. The tilted squares have edges $(a,u)$ and $(-u,a)$. In the coordinate $\xi=x+Ty$ these displacements are $\lambda$ and $0$, and the ceiling is $dy\le\chi+z\xi$.

**Block lemma.** Choose integers $M,P\ge1$ and an intercept $s$ with

$$
 s\ge MT,\qquad \eta=r(s)-\varrho(M)\ge0,\qquad
 \varrho(M)=Mad+w .\tag{3}
$$

Put $e=s+P+c$ and $V=e+P(\lambda-1)$. We can place $MP$ squares under the line $y=r(x)$ between the following boundaries. In particular, if $e\le L$ the entire block lies in the trapezoid.

$$
 s-Ty\le x\le \min\{e-(T-\kappa)y,\ V-Ty\}.\tag{4}
$$

For $0\le i<P$, $0\le j<M$ define

$$
 J_i=\min\{M,\lfloor i/Z\rfloor\},\qquad
 p_j=\min\{P,\lceil(j+1)Z\rceil\}.
$$

In column $i$, start at $(s+i\lambda-J_iT,J_i)$ and place $M-J_i$ tilted squares in direction $(-u,a)$. In row $j$, start at $(s+p_j\lambda-jT,j)$ and place $P-p_j$ axis-parallel squares to the right. Omit empty columns and rows.

The maximum of $y-zx$ in column $i$ occurs at its top right vertex. There $y=Ma+qJ_i+u$ and $\xi=s+(i+1)\lambda$. Since $du-z\lambda=w$ and $qdJ_i\le zi\lambda$, (3) puts the vertex under the ceiling. The least $x$ is at least $s+i\lambda-J_iT-(M-J_i)u\ge0$. At the left end of a nonempty row,

$$
 r(s+p_j\lambda-jT)\ge (Ma+(j+1)q)d+w-jzT\ge j+1 .
$$

Columns separate in $\xi$, rows in $y$. Exactly $p_j$ columns have $J_i\le j$. They are separated from row $j$ in $\xi$, the others in $y$. The tilted columns therefore contain $\sum_j p_j$ squares, and the rows supply the rest of $MP$.

For the first upper bound in (4), a nonempty column satisfies

$$
 \xi-\kappa y\le s+(i+1)\lambda-\kappa J_i
       \le s+i+\lambda+\kappa\le e .
$$

At the top right of a row the same coordinate is $s+P+(\lambda-1)p_j-j\kappa+T-\kappa\le e$. The two bounding lines meet at height $J=P/Z$. No nonempty horizontal row reaches above $J$, and every column has $\xi\le s+P\lambda\le V$. This proves (4). We allow the empty block $P=0$ with $c=0$.

## 3. Two blocks at each end of a band

### The frame

Choose an integer $2<b<K$. Use the cosine $\gamma$ and sine $\sigma$ given by Section 2 with $t_b=1/b+1/b^3$. Define

$$
 z=\sigma/\gamma,\quad W=b\gamma+\sigma,\quad
 0<\epsilon=b-W=\frac{2t_b(bt_b-1)}{1+t_b^2}<\frac3{b^3},
 \quad L_0=K-\epsilon .
$$

Put a $(K-b)\times(K-b)$ grid in the lower left corner. The band on the right has parameters $(S,\ell)=(K,L_0)$ and the band above the grid has $(S,\ell)=(K-b,K-b)$. In band coordinates the rectangle is $[0,W]\times[0,\ell]$. Its maps into the box are $(x,y)\mapsto(K-b+x,y)$ and $(x,y)\mapsto(y,L_0-x)$, respectively.

Choose an integer $m$ for each band and let $R=S-2m>0$. The $bR$ central squares start at $(\sigma+i\gamma,y_0+j/\gamma+i\sigma)$, with edges $(\gamma,\sigma),(-\sigma,\gamma)$, for $0\le i<b$, $0\le j<R$. Set

$$
 \begin{aligned}
 y_0&=\frac{\ell-(R-1)/\gamma-b\sigma-\gamma}{2},\\
 \chi&=y_0-\sigma z=m/\gamma-D_0,\\
 D_0&=\frac{(S-1)/\gamma+b\sigma+\gamma-\ell}{2}+\sigma z .
 \end{aligned}\tag{5}
$$

Squares in each row share edges. Row $j$ occupies an interval in $y-zx$ with endpoints $\chi+j/\gamma$ and $\chi+(j+1)/\gamma$. Since $\ell-2\chi-zW=R/\gamma$, the trapezoid $\mathcal T(\chi,z,W)$ and its half-turn $(x,y)\mapsto(W-x,\ell-y)$ are free whenever $\chi>0$. We describe one end.

### Why the second block gains a level

Use Section 2 with $t=1/v$ and the slope $z$ from the band. For margins $D_l,D_r$ and an intended gap $F$, choose

$$
 \begin{aligned}
 m&=\left\lceil\frac{D_0+w-zD_l}{1/\gamma-a+zqT}\right\rceil,
 &s&=D_l+mT,\\
 s_2^0&=s+\frac{a+zu}{z},
 &I&=\lfloor s_2^0-s-c-F\rfloor,\\
 s_2&=s_2^0+\Delta,
 &J&=\lfloor W-s_2-c-D_r\rfloor,\\
 e&=s+I+c,
 &e_2&=s_2+J+c .
 \end{aligned}\tag{6}
$$

Here $0\le\Delta<2$. Use $(s,M,P)=(s,m,I)$ and $(s_2,m+1,J)$. The ceiling in the formula for $m$ gives (3) for the first block. Section 5 sometimes moves $s$ to the left to make $\eta=0$, recalculating $s_2^0$ from this $s$. Because $z(s_2^0-s)=ad$, the second intercept gains exactly one level of $\varrho$, with additional slack $z\Delta$. This puts both blocks against the same rising boundary without changing their angle.

Take $\tau=T-\kappa$. To the left and right of the blocks use the following trapezoids and maps, with $L_r=(\chi+ze_2)/(1+z\tau)$. We require $s\ge T\chi$ and $e_2\ge \tau L_r$.

| Region | $(\chi',z',L')$ | $(x,y)$ |
|---|---|---|
| Left | $(s-T\chi,T,\chi)$ | $(y',\chi-x')$ |
| Right | $(W-e_2,\tau,L_r)$ | $(W-y',x')$ |

Write $N_l,N_r$ for their counts, and $N_m$ for the count in the gap. Subtract the grid, both central strips and the four ends from $K^2$ to get

$$
 C=2\sum_{\mathrm{bands}}\{mb-mI-(m+1)J-N_l-N_r-N_m\} .\tag{7}
$$

![Four cuts in one band end and the three trapezoids in the gap](https://wand125.github.io/square-packing/papers/square-deficiency/figures/cuts.svg)

*Figure 1. The blocks lie between the cuts at $s,e$ and $s_2,e_2$. The lower drawing shows the gap in its own coordinates. The angles and widths are exaggerated.*

### Filling the gap

The inequalities $x+\tau y\ge e$, $x+Ty\le s_2$ bound the gap. Change coordinates by the isometry

$$
 x=s_2-aX-uY,\qquad y=-uX+aY .
$$

These inequalities and $0\le y\le\chi+zx$ become

$$
 \begin{gathered}
 0\le X\le W_m-\zeta Y,\qquad TX\le Y\le H+S_m X,\\
 W_m=\frac{s_2-e}{a+u\tau},\quad
 \zeta=\frac{a\kappa}{a+u\tau},\quad
 H=\frac{\chi+zs_2}{a+zu},\quad S_m=\frac{u-za}{a+zu}.
 \end{gathered}\tag{8}
$$

By (5), $2(m-\chi)=R(1/\gamma-1)+S-\ell+b\sigma+\sigma z>0$. The first block has $e\ge\tau\chi$, so $y\le\chi+zx$ and $x+\tau y\ge e$ imply $x\ge0$. The other side gives $x\le s_2\le W$. Choose $0<G<H/2$. Let $U=H-G$, $X_b=W_m-\zeta G$, $X_t=W_m-\zeta(H+S_mW_m)$. Require $X_b,X_t>0$, $0<S_m<T$ and $G\ge TX_b$. Use three trapezoids.

| Region | $(\chi',z',L')$ | $(X,Y)$ |
|---|---|---|
| Bottom | $(G-TX_b,T,X_b)$ | $(X_b-x',G-y')$ |
| Top | $(G,S_m,X_t)$ | $(x',U+y')$ |
| Middle | $(W_m-\zeta U,\zeta,U-G)$ | $(y',U-x')$ |

The two blocks cannot meet across the gap. Their facing lines would cross at $y=(s_2-e)/\kappa$. On the line $x+Ty=s_2$ the ceiling is at $y=aH$. Since $X_t>0$ we have $s_2-e>a\kappa H$, so the crossing is above the ceiling. Equivalently, a point in both blocks would have $y\ge(s_2-e)/\kappa$ and $y\le(\chi+ze)/(1+z\tau)<(s_2-e)/\kappa$.

The levels $G,U$ separate them. At $Y=G$ the available width is $X_b$ and thereafter decreases. Above $U$ we use $Y\le H+S_mW_m$. The unused widths at the bottom and top are at most $\zeta(G-Y)$ and $\zeta(H+S_mW_m-Y)$, respectively. Thus the discarded area is at most

$$
 \frac{\zeta}{2}\{G^2+(G+S_mW_m)^2\}\le\zeta(G+TW_m)^2 .\tag{9}
$$

## 4. Filling a trapezoid along its sloping side

We use two ways to finish a sequence of blocks. The first ends in horizontal rows. The second leaves smaller trapezoids to which we apply the first. The slope $z$ in this section belongs to the current trapezoid.

### Successive cuts

Let the scale be an integer $n\ge2$, put $Q=n^{10}$ and take $t=\alpha/n$. With reserves $D_l,D_r\ge0$, start at

$$
 M=\left\lceil\frac{\chi+zD_l-w}{a-qzT}\right\rceil,\qquad
 s_0=\frac1Q\left\lceil Q\frac{\varrho(M)-\chi}{z}\right\rceil .
$$

We require $a-qzT>0$. The identity $ad-zT=a-qzT$ yields $s_0\ge MT+D_l$ and $0\le\eta<z$. Use the chain when $M\ge\lfloor\chi\rfloor$, $s_0<L-D_r$ and all block conditions hold. A simple alternative, available even in a short trapezoid, is to put $\lfloor\chi+zi\rfloor$ squares in each column $0\le i<\lfloor L\rfloor$.

At the current $s$ choose the largest $t'\in(0,1)$ on the grid $Q^{-1}\mathbb Z$ with $T'\le T-\kappa$. A prime means that we have recomputed all angle parameters. Use the trial cut

$$
 \begin{aligned}
 c_Q&=Q^{-1}\lceil Qc\rceil,\qquad
 M'=\left\lfloor\frac{Md'-w'}{a'd'}+\frac12+\delta_b\right\rfloor,\\
 P&=\left\lceil\frac{\varrho'(M')-\chi}{z}-s-c_Q\right\rceil,\qquad
 s'=s+P+c_Q .
 \end{aligned}\tag{10}
$$

Take $\delta_b=0$ except where specified in Section 5. Require $P,M'\ge1$. If $s'\le L-D_r$, check $s'\ge M'T'$, place $MP$ squares and continue at $s'$. The ceiling for $P$ gives $0\le\eta'<z$. Equation (4) ensures separation, and $s$ increases by at least one. When the trial cut exceeds $L-D_r$, discard the trial and use one of the next two endings.

### Closing with rows

Take $D_l=D_r=0$. To the left of the first cut, put $\lfloor s_0-(j+1)T_0\rfloor$ squares from $x=0$ in each row $0\le j<\lfloor\chi\rfloor$, where $T_0$ is the first slope. At the last cut $s$ replace the trial width by

$$
 \begin{gathered}
 P=\min\{\lfloor(L-s)/\lambda\rfloor,\lfloor MZ\rfloor\},\\
 v=s+\lambda P,\qquad Y=r(v)/d,\qquad H=\lfloor Y\rfloor .
 \end{gathered}
$$

Check $0\le H\le M$, $v\ge TH$, $P-1<(H+1)Z$. Keep the tilted columns of Section 2. For $0\le j<H$ keep the row starts, but use the following counts and total, with $W_j=\min\{P,(j+1)Z+1\}$.

$$
 \begin{aligned}
 n_j&=\lfloor L-s+jT-(\lambda-1)W_j\rfloor-p_j,\\
 N_0&=P(M-H)+\sum_{j=0}^{H-1}\lfloor L-s+jT-(\lambda-1)W_j\rfloor .
 \end{aligned}\tag{11}
$$

Indeed $p_j\le W_j\le P$ and $L-s\ge\lambda P$, so the counts are nonnegative and the rows end by $L$. For $p_j=P$ the left edge still fits since $r(v-jT)=Y+zT(Y-j)\ge j+1$. Every $J_i\le H$, giving $\sum_{j<H}p_j=PH-\sum_i J_i$. This proves the count.

For $j=H,H+1,\ldots$ add as many squares as fit from $x=T+(j+1-\chi)/z$ to $L$. Stop at the first empty row. Here $j+1>Y$ gives $x+jT>v$, so these rows miss the columns. The first start is positive since $x>v-HT\ge0$ at $j=H$.

### Closing with a bend

For this ending require $M_0\ge\chi$ at the first cut. On its left use $\mathcal T(s_0-T_0\chi,T_0,\chi)$ with $(x,y)=(y',\chi-x')$. In the triangle above this trapezoid, row $y=\chi+j$ starts at $(j+1)/z$ and ends by $s_0-T_0(\chi+j+1)$ for integers $j\ge0$. Take whole squares while they fit.

Use the unmodified block of Section 2 at the last cut with

$$
 P=\max\{0,\min\{\lfloor L-D_r-s-c\rfloor,\lfloor MZ\rfloor\}\}.
$$

Use $e,V$ from (4), $J=P/Z$ and $Y=r(V)/d$. Now $e\le L-D_r$ and

$$
 Y=Ma+qJ+(w+\eta+zc)/d\ge J .
$$

Check $V\ge TY$. To the right of (4), put the following two trapezoids, ignoring zero lengths. Here $\tau=T-\kappa$.

| Heights | $(\chi',z',L')$ | $(x,y)$ |
|---|---|---|
| $[0,J]$ | $(L-e,\tau,J)$ | $(L-y',x')$ |
| $[J,Y]$ | $(L-e+\tau J,T,Y-J)$ | $(L-y',J+x')$ |

Their left edges meet at $J$ and reach the ceiling at $Y$. At $y=Y+j$, $j\ge0$ integral, fill from $(Y+j+1-\chi)/z$ to $L$ with whole squares. Finish the three new trapezoids with rows, using plain columns when they give more or when the chain is too short to start.

![The bend and the two trapezoids beyond it](https://wand125.github.io/square-packing/papers/square-deficiency/figures/fold.svg)

*Figure 2. The bend at height $J$ releases a triangle between the two right-hand lines of (4). Dashed lines extend the cuts and mark the levels. The sketch is not to scale.*

## 5. An exact finite cover

For $2\le K\le32$ take a $(K-1)\times(K-1)$ grid. Here $C=2K-1$ and the 31 integer inequalities $C^8<25^8K^3$ hold. We cover the remaining integers through $2^{92}$ by consecutive closed integer intervals $[l,k]$.

**Transfer lemma.** Construct the packing at $k$ and check $b<l$, $R>k-l$ in each band. For $l\le K\le k$ shorten each grid side and reduce each $R$ by $k-K$. Keep the end coordinates relative to their own end of the band. In particular the left trapezoid still uses the original $\chi$ in its map. In (5), $y_0$ increases by $(k-K)(1/\gamma-1)/2$, so both ends still fit. The deficit per end, $mb$ minus the count at the end, stays fixed. Thus it suffices to check

$$
 0<C<2l-1,\qquad C^8<25^8l^3 .\tag{12}
$$

The three types of band ends account for the following numbers of intervals.

| Range | Intervals | Filling one end |
|---|---:|---|
| $32<K\le2^{15}$ | 160 | Plain columns, $m=2$ |
| $2^{15}<K\le2^{33}$ | 336 | One block closed by rows |
| $2^{33}<K\le2^{92}$ | 2,282 | Two blocks and five trapezoids |

In the first range choose $b=\lfloor\sqrt{2k}\rfloor$. In the second let $r$ be the nearest integer to $(3k/5)^{1/5}$, $b=r^3+3r$, $t=1/r$. With the notation of Sections 2–3 use

$$
 \begin{aligned}
 M&=\left\lfloor\frac{D_0+1/\gamma+w}{1/\gamma-a+zqT}\right\rfloor,
 &m&=M-1,\\
 s_*&=(\varrho(M)-\chi)/z,\quad \ell_*=c+b-W,
 &s&=\lceil s_*+\ell_*\rceil-\ell_* .
 \end{aligned}
$$

Use the left rows and (11) with $s_0=s$ and $L=W$, including the top rows. In the third range use (6) with $\Delta=0$ and the chains of Section 4 closed by rows. For profiles 0 through 13 take $s=(\varrho(m)-\chi)/z$ in (6) and $\delta_b=4\lfloor Q\sqrt z\rfloor/Q$ in (10), using each chain's own slope. For profile 14 keep (6) as written and take $\delta_b=0$. The shift of the rounding threshold can change the number of cuts in a short chain. All contact and separation tests are the same.

**Certificate.** The [interval file](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/README.md#interval-file) gives all integer inputs needed to replay the construction. The [format and checks](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/README.md) specify the scaling and a procedure for finding the intervals from scratch. No search over placements is needed. Both [Python](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/check.py) and [C++ with GMP](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/check.cpp) recompute every count, the block conditions, transfer and (12). They count 4,039,288 accepted intermediate blocks, using one end per band, and give $\sum C=36\,893\,768\,240\,716$ over interval endpoints. The largest ratio $C/l^{3/8}$ occurs for

$$
 [l,k]=[13\,354\,663\,937,13\,388\,218\,368],\qquad C=156\,694 .
$$

It is approximately $24.99999983$. The strict inequality is checked on the eighth powers before rounding. The two programs implement the same geometric lemmas.

**Checking the transfer in coordinates.** We [expand six cases](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/geometry.py) into families of tiled rectangles and apply the separating-axis test of Section 11 at both endpoints. Two cases use the first two types in the table. Four use smaller split ends to make the coordinate test practical. All twelve packings pass. If the shift of $y_0$ is also applied to the left trapezoid, all four shortened split cases have overlaps. These tests exercise the coordinate maps. The proof for the full range uses (3)–(12).

A separate [coordinate certificate](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/COORDINATES.md) covers both endpoints of the first split interval and of the interval displayed above, as well as $K=10^{11}$ from Section 11. Each file gives local coordinates and isometries. The [checker](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/hulls.py) tests the translated rectangles in each group, separates the convex hulls of neighboring groups and checks that the final hull lies in the box. It uses no formulas from the construction. At $K=10^{11}$ this verifies $10^{22}-332\,224$ squares from 547,582 stored families.

## 6. Area lost at a cut

The loss of a region is its area minus the number of squares placed in it. For $s\ge T\chi$, the area to the left of $x+Ty=s$ under the ceiling and above $y=0$, with $x\ge0$, is

$$
 \mathcal A(s,T)=\frac{r(s)^2}{2zd}-\frac{\chi^2}{2z}
       =\chi s-\frac{T\chi^2}{2}+\frac{z(s-T\chi)^2}{2d} .
$$

This follows by integrating the horizontal widths up to $r(s)/d$. We use the unbounded extension to the right if an auxiliary intercept exceeds $L$.

### A straight cut

Let $s'=s+P+c'$ with $c'\ge c$ and $\widehat\kappa=T-T'\ge\kappa$. Write $d'=1+zT'$ and $e_1=r(s')-Md'$. Substituting $r(s)=Md+w+\eta-Mqd$ gives

$$
 \begin{aligned}
 U&=\mathcal A(s',T')-\mathcal A(s,T)-MP\\
 &=Mc'+\frac{\widehat\kappa M^2}{2}
    +\frac{e_1^2}{2zd'}-\frac{(w+\eta-Mqd)^2}{2zd}\\
 &\le Mc'+\frac{(\widehat\kappa-\kappa)M^2}{2}
      +\frac{Mq}{z}(w+\eta)+\frac{e_1^2}{2z} .
 \end{aligned}\tag{13}
$$

The cancellation uses $\kappa=q^2d/z$. For the two blocks of Section 3, $c'=c$ and $\widehat\kappa=\kappa$. For (10) with $\delta_b=0$ and $a'd'\le1$, nearest-integer rounding gives $|e_1|\le a'd'/2+z\le1/2+z$, even for the first rejected trial. In both cases we have the identity

$$
 z(s'-s)=Mqd-Mz\widehat\kappa+e_1-w-\eta .\tag{14}
$$

### A bent cut

For $P\le MZ$ the triangle between $x+Ty=V$ and the bend in (4) lies under the ceiling, since $Y\ge J=P/Z$. Its area is $\kappa J^2/2$. Subtracting it and using $z(P\lambda)^2/d=\kappa J^2$ yields

$$
 \begin{aligned}
 U_{\rm bend}&=\mathcal A(V,T)-\mathcal A(s,T)-MP-\kappa J^2/2\\
 &=(Ma+qJ)c+(P\lambda+c)(w+\eta)/d+zc^2/(2d)\\
 &\le Mc+(P\lambda+c)(w+\eta)/d+zc^2/2 .
 \end{aligned}\tag{15}
$$

If the width is limited by $\lfloor MZ\rfloor$ in Section 4, apply (14) to the rejected cut. Since $Mqd/z-MZ=M\kappa$,

$$
 L-e\le D_r+1+M\kappa+(1/2+z)/z .
$$

If the available width is limiting, the first two terms suffice. In the ending with rows we likewise get $0\le r_0=L-v\le\lambda+(1/2+z)/z$, now using $MZ\lambda=Mqd/z$.

### End losses for horizontal rows

In a right triangle of base $b_0$ and height $\sigma_0 b_0$, use rows of lengths $b_0-i/\sigma_0$ for positive integers $i$ as long as the lengths are positive. Their sum before flooring is

$$
 \frac{\sigma_0 b_0^2}{2}-\frac{b_0}{2}
       +\frac{\{\sigma_0 b_0\}(1-\{\sigma_0 b_0\})}{2\sigma_0} ,
$$

where braces denote the fractional part. Flooring costs at most $\sigma_0 b_0$ more, so the loss is at most $(1/2+\sigma_0)b_0$. In the bent ending the left and right triangles have bases $s_0-T_0\chi$ and $L-V+TY$, with slopes $z/(1+zT_0)$ and $z$.

For the ending with rows write $d_l=s_0-T_0\chi$ and $b_0=r_0+TY$. We use

$$
 \begin{aligned}
 U_l&\le\chi+d_l+T_0(\chi+1)+zd_l^2/2,\\
 U_r&\le Mq(w+\eta)/z+(\lambda-1)(P+H)\\
    &\quad +(1+2T)Y+r_0+\{1/2+z(1+T)\}b_0 .
 \end{aligned}\tag{16}
$$

For the left end subtract the $\lfloor\chi\rfloor$ rows from $\mathcal A(s_0,T_0)$, losing less than one per floor. For the right end the area up to $v$ from the last cut is $MP+P\lambda(w+\eta)/d+\kappa J^2/2$. Beyond it the area is $r_0Y+TY^2/2+zb_0^2/2$. The count (11) before flooring is

$$
 MP+r_0H+TH(H-1)/2+(\lambda-1)\sum_{j<H}(P-W_j) .
$$

Here $Y=Ma+qJ+(w+\eta)/d\ge J$. The sum is at least $P^2/(2Z)-P-H$. Indeed the right-endpoint sum for $\max(0,P-Zx)$ differs from its integral by at most $P$ and the extra unit in $W_j$ costs at most $H$. This cancels $\kappa J^2/2$. Flooring costs at most $H$, and $0\le Y-H<1$. The top rows have lengths at least $b_0-T-i/z$ before flooring, starting at $i=1$. Apply the triangle bound with base $\max(0,b_0-T)$ and allow $zTb_0$ for shortening the base. This proves (16).

## 7. Bounds for a chain of blocks

This section bounds the loss without iterating (10). Use unbiased rounding. For each row of the table assume $n\ge n_0$ and

$$
 x\le X=zn^2\le X_+,\quad A\le\chi/n^p\le B,\quad
 L/n^{p+1}\le E,\qquad 0\le D_l,D_r\le Dn^p .
$$

The starting angle has $t=\alpha/n$. The outside row uses the bent ending and equal positive reserves. The others use rows. The number $W_*$ bounds the reciprocal slope defined below. All terminating decimals in the proof denote rationals.

| Region | $n_0$ | $p$ | $[x,X_+]$ | $[A,B]$ | $E$ | $\alpha$ | $W_*$ | $D$ |
|---|---:|---:|---|---|---:|---:|---:|---:|
| Outside | 1764 | 3 | $[1.99,2.001]$ | $[.625,.626]$ | .501 | 1.5 | .76 | $1/84$ |
| Cap | 1764 | 3 | $[1.99,2.001]$ | $[.00999,.01]$ | .00115 | 2.5 | .28 | 0 |
| Left | 42 | 5 | $[3,3.001]$ | $[.5,.514]$ | .626 | 1.3 | 1.25 | 0 |
| Right | 42 | 5 | $[1.34,1.39]$ | $[.5,.555]$ | .63 | 1.3 | 1.27 | 0 |
| Channel | 42 | 5 | $[1.45,2.31]$ | $[1.5,1.62]$ | 2.01 | 1.3 | 1.35 | 0 |

### Bounds that hold at every cut

Write $\epsilon=1/n_0$, $\theta=nT$, $\omega=1/\theta$, $f=n^2q=\theta^2/(\lambda(\lambda+1))$ and $b_*=M/n^p$. The initial $\omega$ lies in $[w_0,w_1]$. Define

$$
 \begin{gathered}
 w_0=\frac{1-\alpha^2\epsilon^2}{2\alpha},\quad
 w_1=\frac1{2\alpha},\quad \theta_-=\frac1{W_*},\quad\theta_+=\frac1{w_0},\\
 \Lambda=1+\theta_+^2\epsilon^2/2,\quad g=\Lambda(\Lambda+1),\quad
 f_-=\theta_-^2/g,\quad f_+=\theta_+^2/2,\\
 d_+=1+X_+\theta_+\epsilon^3,\qquad
 B_*=\frac{B+X_+E\epsilon}{1-f_+\epsilon^2}.
 \end{gathered}
$$

Suppose $w_0\le\omega\le W_*$. Then $\lambda\le\Lambda$, $f_-\le f\le f_+$, $d\le d_+$, and $b_*\le B_*$ if $s\le L$ by $Ma\le r(s)$. For the first cut use $1-qd=a-qzT>0$. Directly from the two ceilings of Section 4,

$$
 \begin{aligned}
 M_0-\chi&\le \frac{B f_+d_++X_+D}{1-f_+d_+\epsilon^2}\,n^{p-2}+1,\\
 \frac{s_0-T_0\chi-D_l}{n^2}&\le
 G_*=\frac1x+\epsilon^{12}
 +\theta_+\left(\frac{B f_+d_++X_+D}{1-f_+d_+\epsilon^2}
                 \epsilon^{5-p}+\epsilon^3\right).
 \end{aligned}\tag{17}
$$

Indeed $s_0-M_0T_0-D_l<1/z+1/Q$. This estimate applies also if the trapezoid is too short to start.

The derivative of $2t/(1-t^2)$ is below 3 for $0\le t\le\alpha\epsilon<1/4$. With $G'=n^2\widehat\kappa$, the trial angle satisfies

$$
 \begin{gathered}
 \frac{f^2d}{X}\le G'<\frac{f^2d}{X}+\frac3{n^8},\\
 \frac{\widehat\kappa}{T}
 \le R_*=\epsilon\left(\frac{\theta_+^3d_+}{4x}+
                      \frac{3\epsilon^8}{\theta_-}\right)<1 .
 \end{gathered}\tag{18}
$$

The last bound applies even to $(\kappa+3/Q)/T$, so a positive grid point exists. The [rational checks](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/check.py) verify for each row that

$$
 (1-R_*)\theta_->gX_+\epsilon,\qquad
 A((1-R_*)\theta_-)^2/g>\theta_+\epsilon^{p-1}.
$$

Thus $T'>z$, $q'>zT'$ and $\chi q'>u'$, also at the initial angle. Consequently $a'd'\le1$, $M_0\ge\chi$ and $M'\ge M$ since $Mq'd'\ge w'$. In particular $b_*\ge A$. The three facts needed at the first rejected trial follow from the same bounds, without assuming that its intercept fits.

### Length of a step and reciprocal slope

Set $\nu=z(s'-s)/(Mqd)$ and $\delta=1/2+X_+\epsilon^2$. By (14), $\nu=1-z\widehat\kappa/(qd)+(e_1-w-\eta)/(Mqd)$. Since $z\kappa/(qd)=q$,

$$
 \begin{aligned}
 \nu_-&=1-f_+\epsilon^2
 -\frac{(\delta+\theta_+\epsilon+X_+\epsilon^2)\epsilon^{p-2}}{A f_-}
 -\frac{3X_+\epsilon^{10}}{f_-},\\
 \nu_+&=1+\frac{\delta\epsilon^{p-2}}{A f_-},
 \qquad 0<\nu_-\le\nu\le\nu_+ .
 \end{aligned}
$$

We check $A f_-\nu_-/X_+>\epsilon^p$ and $c_Q<1$. Thus $s'-s>1$ and $P\ge1$. When $s'\le L-D_r$, the lower bound $s'-s\ge A n^p\theta^2\nu_-/(gX_+)$ and $M'T'\le B_*n^{p-1}\theta$ imply $s'\ge M'T'$ because $A\theta_-\nu_->B_*gX_+\epsilon$.

Measure distance by $\xi_0=(s-s_0)/n^{p+1}$. A step has length $\Delta\xi_0\le S_*=B_*f_+d_+\nu_+\epsilon/x$. Its change in $\omega$ is given by

$$
 \begin{aligned}
 r_-&\le\frac{\Delta\omega}{\Delta\xi_0}
 =\frac{G'X/(f^2d)}{b_*\lambda(\lambda+1)\nu(1-\widehat\kappa/T)}
 \le r_+,\\
 r_-&=\frac1{B_*g\nu_+},\qquad
 r_+=\frac{1+3X_+\epsilon^8/f_-^2}{2A\nu_-(1-R_*)}.
 \end{aligned}\tag{19}
$$

For all five rows $V_*=w_1+r_+ E<W_*$. Hence the first accepted cut that would leave the assumed interval still has $\omega\le V_*$, a contradiction. This proves the bounds by induction. Also $Y<M+1$ at the row ending since $J\le M$ and $w+\eta<1$. Hence $H\le M$, $H\ge\lfloor J\rfloor$ and $v\ge TY$ since $s\ge MT\ge T\chi$.

### Summing the loss

Divide (13) by $n^p\Delta\xi_0=(s'-s)/n$. Use $c_Q\le T+T^2/2+1/Q$, $w+\eta\le u+zq$ and (18). This gives

$$
 \begin{aligned}
 U/(n^p\Delta\xi_0)&\le F_*(\omega),\\
 \nu_- F_*(\omega)&=X_+g\omega+1/\omega+
      \frac{\delta^2g\epsilon^{p-3}}{2A}\omega^2\\
 &\quad +X_+g\epsilon/2+X_+\epsilon^9/f_-+
 X_+f_+\epsilon^3+\frac{3B_*X_+\epsilon^{9-p}}{2f_-} .
 \end{aligned}\tag{20}
$$

The first two terms come from $Mc_Q$ and $Mq(w+\eta)/z$. The third allows for rounding the next height. Convexity gives a uniform upper bound $F_{\max}=\max(F_*(w_0),F_*(V_*))$. The loss on intermediate blocks divided by $n^p$ is at most $F_{\max}L/n^{p+1}$.

For the outside row we use a tighter estimate. For every point $y$ in a step in the $\xi_0$ coordinate, its starting $\omega$ is between $w_0+r_-(y-S_*)$ and $w_1+r_+y$. The former is positive. The maximum $B(y)$ of $F_*$ at these two endpoints is convex in $y$. The normalized loss is therefore at most

$$
 \int_0^E B(y)\,dy
 \le \frac{E}{8}\left(B(0)+2\sum_{i=1}^3B(iE/4)+B(E)\right)<2.127 .
$$

For the rows with zero reserves, bound (16) after division by $n^p$ using

$$
 \begin{gathered}
 d_l/n^2\le G_*,\quad r_0/n^2\le\Lambda\epsilon^2+\delta/x,\quad
 P/n^p\le B_* f_+d_+/x,\\
 H\le Y\le n^p Y_*,\qquad
 Y_*=B_*+(\theta_+\epsilon+X_+\epsilon^2)\epsilon^p .
 \end{gathered}
$$

If the first cut does not fit, the columns alone lose at most $\chi+(1+2z)L$. This follows by integrating the linear ceiling over each full column, allowing one unit for the floor, and discarding a final strip of width less than one. Use $L\le T_0\chi+G_* n^2$ in this case. The following bounds include this alternative.

| Region | $F_{\max}$ at most | Both ends divided by $n^p$, at most |
|---|---:|---:|
| Cap | 6.834 | .02093 |
| Left | 7.281 | 1.236 |
| Right | 3.97 | 1.36 |
| Channel | 6.11 | 4 |

[The rational calculation](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/check.py) uses unrounded bounds. In particular the combined cap bound is below $.029$ and the left bound below $5.794$. The [arithmetic output](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/result.json) rounds upper bounds upwards.

## 8. One choice of parameters for every larger integer

Let $K>2^{92}$. In this section $n$ denotes the smaller scale. Put

$$
 n=\left\lceil\sqrt{.61K^{1/8}}\right\rceil,\qquad h=n^2,\qquad
 b=\lceil h\sqrt{K/2}\rceil,\quad v=h^2 .
$$

Thus $n\ge42$. Write $y_*=1/42$, $e_*=1/1764$, $r=h/K^{1/8}$ and $\beta=b/h^5$. Rounding gives

$$
 \begin{gathered}
 .61\le r\le .61/(1-y_*)^2<.641,\\
 4.18<1/(\sqrt2\,r^4)\le\beta<1/(\sqrt2\,r^4)+e_*^5<5.11 .
 \end{gathered}
$$

In (6) take $D_l=D_r=.625h^3$ and $F=2h^3$. Use the outside row of Section 7 at scale $h$, with reserves $n^5/2$ on both sides. Use the left and right rows at scale $n$ in the three trapezoids at the ends of each such chain. In the gap take $G=.01h^3$ and fill the bottom and top using the cap row at scale $h$.

### Choosing the second intercept by contact

The middle trapezoid in (8) has length $L=H-2G$, slope $\zeta$ and initial height $\chi_m=W_m-\zeta(H-G)$. Use one block with $t_m=1.15/h$ and reserves $D=1.5n^5$. Attach a subscript $m$ to the parameters of Section 2. If $\chi_m^0$ denotes the value at $\Delta=0$, then

$$
 \chi_m=\chi_m^0+\sigma_m\Delta,\qquad
 \sigma_m=\frac1{a+u\tau}-\frac{\zeta z}{a+zu} .
$$

Write $g_m=1-q_m d_m$. Choose

$$
 \begin{aligned}
 M&=\left\lceil\frac{\chi_m^0+\zeta D-w_m}{g_m}\right\rceil,\qquad
 \Delta=\frac{Mg_m+w_m-\zeta D-\chi_m^0}{\sigma_m},\\
 s_m&=D+MT_m,\qquad P=\lfloor L-D-s_m-c_m\rfloor .
 \end{aligned}\tag{21}
$$

We show below that $\sigma_m>1/2$, $0<g_m\le1$ and $1\le P\le MZ_m$. Hence $0\le\Delta<2$. In particular the equation $\chi_m+\zeta s_m=Ma_m d_m+w_m$ holds exactly. The factor $P\lambda_m+c_m$ in (15) now multiplies $w_m$ alone. Close with a bend and use the channel row at scale $n$ for the three resulting trapezoids.

### Dimensions of a band end

The formulas for $t_b$ give $2/b\le z\le2/b+8/b^3$ and $2/b^2\le1/\gamma-1\le2/b^2+10/b^4$. In (5), $2D_0=S/\gamma-\ell+b\sigma+\sigma z$. Since $2-6/b^4<b\sigma\le2$ and $K/b^2\le2/h^2$, we have $1<D_0\le1+K/b^2+12/b^2$. Using $q=2/(h^4+1)$, $T=2h^2/(h^4-1)$ in (6) yields

$$
 \begin{gathered}
 |m-h^4/2|<10h^2,\qquad 1<m-\chi<1+3/h^2,\\
 0\le\eta_1\le\eta_2<3/h^4,\qquad (m+1)q\le1+6/h^2 .
 \end{gathered}\tag{22}
$$

Indeed the denominator for $m$ is between $q$ and $q+4/b^2$. Its numerator lies between $1-11/h^2$ and $1+4/h^2+12/b^2$. The first bound for $m$ gives $R>10$, so the identity for $2(m-\chi)$ in Section 3 gives the lower bound. The first slack is less than the denominator, and $\eta_2=\eta_1+z\Delta$.

The bounds imply $0<\chi<\ell$, $s_2\ge(m+1)T$, $I,J>0$ and $e_2\ge\tau L_r$. For example, $|a/z+u-b/2|<8h$, $T\chi<2h^2$ and $e_2>b/2$. Also $0<\kappa<14/h^3$. In each outside trapezoid, $L_r-\chi=z(e_2-\tau\chi)/(1+z\tau)<3$ on the right and the length is $\chi$ on the left. Both triples obey

$$
 .625\le\chi'/h^3<.626,\quad 1.99<z'h^2<2.001,\quad
 .499<L'/h^4<.501 .
$$

For (8), write $u_*=2+3e_*^4$. We obtain

$$
 \begin{gathered}
 8.34<\zeta h^3<10.24,\quad
 1.99<S_m h^2<T h^2\le u_*,\quad .499<H/h^4<.501,\\
 1.999< W_m/h^3,\ X_b/h^3,\ X_t/h^3,\ \chi_m/h^3<2.001 .
 \end{gathered}\tag{23}
$$

Here the last bounds apply to all four quantities. To see the first one, substitute $q,T,z$ into $\zeta=a^2q^2(1+zT)/(z(1-au\kappa))$, giving $|\zeta h^3-2\beta|<100/h^4$. Also $S_m=T-z(1+T^2)/(1+zT)$, $|\chi+zs_2-m|<3$ and $|a+zu-1|<3/h^4$. Finally $F\le s_2-e<F+3$ and $1\le a+u\tau\le1+3/h^4$ give $2(1-3/h^4)\le W_m/h^3<2+3/h^3$. Subtract at most $\zeta(H+S_mW_m)<7h$ for the other widths. These estimates apply first at $\Delta=0$ and then throughout $0\le\Delta<2$. They imply $\sigma_m>1/2$ directly. The caps have $\chi'/h^3$ between $.01-u_*\,2.001e_*^2>.00999$ and $.01$, and $L'/h^4<2.001e_*<.00115$. In particular $G\ge TX_b$ and $G<H/2$.

### Width and height of the contact block

In the middle trapezoid let $j=1.15$, $x=8.34$, $X=10.24$, $p_-=1.999$, $p_+=2.001$ and $B=1.5$. Set

$$
 \begin{gathered}
 \theta=\frac{2j}{1-j^2e_*^2},\quad
 \Lambda=1+\theta^2 e_*^2/2,\quad
 f_-=\frac{2j^2}{1+j^2e_*^2},\quad f_+=2j^2,\quad d_+=1+X\theta e_*^4,\\
 k_-=\frac{f_-^2}{X},\qquad k_+=\frac{f_+^2d_+}{x}.
 \end{gathered}
$$

Then $2j\le hT_m\le\theta$, $f_-\le h^2q_m\le f_+$, $\lambda_m\le\Lambda$, $1\le d_m\le d_+$ and $k_-\le h\kappa_m\le k_+$. In particular $2j-k_+>1.45$, $\theta<2.31$, $\zeta<T_m<1$ and $g_m>.99$. This proves the bound on $\Delta$. Also $\chi_m q_m>w_m$ by $p_- f_->\theta e_*^2$, so (21) and exact contact give $M\ge\chi_m$. With $c_+=\theta e_*+\Lambda-1$ take

$$
 \begin{aligned}
 M_+&=\frac{p_++XB y_*e_*^3}{1-f_+d_+ e_*^2}+e_*^3,\\
 P_-&=.499-(.02+2B y_*+M_+\theta e_*)e_*-(1+c_+)e_*^4 .
 \end{aligned}
$$

These bound $M/h^3$ from above and $P/h^4$ from below. In particular $P_->.498$. The bend height $J_m=P/Z_m$ satisfies

$$
 0<\frac{xP_-}{f_+d_+}\le\frac{J_m}{h^3}
 \le\frac{.501X\Lambda}{f_-}<1.940<p_- .
$$

Thus $1\le P\le MZ_m$. With $V_m=s_m+\lambda_m P+c_m$,

$$
 J_m\le Y_m=\frac{\chi_m+\zeta V_m}{d_m}
 =Ma_m+q_m J_m+\frac{w_m+\zeta c_m}{d_m}
 \le (M_++e_*^3)h^3<2.003h^3 .
$$

In particular $V_m\ge T_mY_m$. This completes the verification of the bend. An [interval calculation](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/tail/RANGES.md) checks these dimensions after dividing out powers of $1/h$. It includes every possible rounding remainder in (6) and every $0\le\Delta<2$.

## 9. Adding the losses

All costs below are for **one** end. Apart from the two leading terms we measure them in units of $h^3$.

### The two primary blocks

The end has area $\chi W+zW^2/2$. By (5) and $W=b-\epsilon$ its difference from $mb$ is at most $K/b+12/b+(m+2)\epsilon$. The last two terms sum to less than $1/2$. The two small triangles beyond the outside trapezoids can be left empty. Each base is at most $(1+.625)h^3$ and their combined area is at most $(1+.625)^2h$.

For the two applications of (13), the respective values of $e_1$ are

$$
 -(m-\chi)+z(e-m\tau),\qquad
 -(m-\chi)-1+z(e_2-(m+1)\tau).
$$

Their absolute values are bounded by $22/h^2$ and $20.625/h^2$. For the first substitute $e=D_l+mT+a/z+u-F-\delta_1$, $0\le\delta_1<1$. For the second use $W-D_r-1<e_2\le W-D_r$. Both estimates follow from (22), $\kappa<14/h^3$ and $2\le zb\le2+8/b^2$. Also $w+\eta_i\le2/h^2+3/h^4$. Thus the two terms $Mq(w+\eta_i)/z$ together are at most $2b/h^2+60b/h^4$.

After removing $K/b+2b/h^2$, these losses together with the rounding allowance $2/h^2$ for $b$ are bounded, in units of $h^3$, by

$$
 \begin{aligned}
 &2(.5+20e_*^2)(u_*e_*+3e_*^3)+60(5.11)e_*^2\\
 &\quad +\frac{5.11}4(22^2+20.625^2)e_*^2+1.625^2e_*^2+e_*^3
 <.002 .
 \end{aligned}\tag{24}
$$

### One outside trapezoid

Use the constants in the outside row of Section 7. The initial position satisfies $s_0/h^4\le I_*=(D+\theta_+B e_*+G_* e_*)e_*$. Since $I_*+De_*<.499$, the first cut fits. The last rejected step has normalized length at most $S_*$. Equation (19) gives

$$
 .73<w_{\rm last}=w_0+r_-(.499-S_*-I_*-De_*)\le\omega_{\rm end}
 \le V_*<.736 .
$$

Hence the two right slopes multiplied by $n^2=h$ lie in $[1.34,1.39]$, using $(1-R_*)/V_*>1.34$. The left slope times $h$ is in $[3,3.001]$. Also $Y/h^3\le Y_*<.63$ by the formula after (11), since $w+\eta+zc\le u+z(q+c)\le T+z$. We have $V\ge TY$ from $s\ge MT$, $M\ge\chi$ and $V\ge s$. The two right lengths sum to $Y$.

The three new base heights are at least $n^5/2$. For the left one use (17). For the right ones use Section 6 to bound $L-e$ and add at most $TY$. The same bounds apply to the bases of the top triangles. After division by $n^5$ they are at most

$$
 \begin{aligned}
 B_l&=.5+G_*/42<.514,\\
 B_r&=.5+\left(e_*^2+\delta/x+e_*B_*f_+^2d_+/x+
                      Y_*/w_{\rm last}\right)/42<.555 .
 \end{aligned}
$$

This verifies the left and right rows of the table. The last block costs less than $.004$ by (15), using $P\lambda/d\le Mq/z$, $c\le\theta_+e_*+f_+e_*^2$ and $w+\eta\le\theta_+e_*+X_+e_*^2$. The triangle factor is below $.501$. The cost per outside trapezoid is at most

$$
 2.127+.004+\frac{5.794+3.97(.63)+2(1.36)+.501(1.07)}{42}<2.408 .
$$

### The gap and the four ends

The two caps cost less than $.029$ each. The discarded area in (9) costs at most $10.24(.01+u_*\,2.001e_*^2)^2<.002$. In the notation at the end of Section 8, (15) with $\eta=0$ gives for the contact block

$$
 M_+c_++(.501\Lambda+c_+e_*^4)\theta+Xe_*^6c_+^2/2<1.155 .
$$

The other three trapezoids have slopes in $[1.45,2.31]/n^2$. Their lengths divided by $n^6$ are each at most $2.01$, with sum at most $2.001+2.003<4.01$. The base heights divided by $n^5$ are at least $B=1.5$ and at most $B+(M_+-p_-)\theta y_*<1.501$ on the left and $B+y_*^5+2.003\theta y_*<1.62$ on the right. These bounds follow from $s_m-T_m\chi_m=D+(M-\chi_m)T_m$ and $D\le L-e_m<D+1$ with $e_m=s_m+P+c_m$. Include both triangles, again with factor below $.501$. The remaining cost is at most

$$
 (4.01\cdot6.11+3\cdot4+.501\cdot3.13)/42<.907 .
$$

The sum of the normalized bounds is $.002+2(2.408)+2(.029)+.002+1.155+.907=6.94$. Finally $K/b+2b/h^2\le2\sqrt{2K}/h+2/h^2$ and the last term is already in (24). Summing over four ends gives

$$
 C/K^{3/8}\le4\left(2\sqrt2/r+6.94r^3\right)<24.962 .\tag{25}
$$

The expression is convex in $r>0$. Evaluate at $.61$ and $.641$ with $2\sqrt2<2.82843$. This proves Theorem 1 together with Section 5.

### Cost of obtaining a count

For the parameters of Section 8, (25) gives a guaranteed count using a fixed number of integer roots and arithmetic operations. Counting the specified packing exactly takes $O(K^{1/8})$ trial cuts in (10). Indeed Section 7 gives $s'-s\ge c_0 n^p$ in the local scale, with $c_0=A f_-\nu_-/X_+>0$, while $L\le E n^{p+1}$. Thus a chain uses at most $1+En/c_0$ trials. The number of chains is bounded independently of $K$ and the largest local scale is $h=O(K^{1/8})$. This counts trials, not bit operations. At each end a sum of floors in (11) can be evaluated by the Euclidean algorithm without enumerating rows.

## 10. The leading coefficient

We now prove Theorem 2. We change the scales so that, beyond the primary blocks, only the two outside trapezoids contribute to the leading term. Set

$$
 \begin{gathered}
 \rho=(\sqrt2/6)^{1/4},\qquad i=\left\lceil(\rho K^{1/8})^{1/10}\right\rceil,
 \quad h=i^{10},\quad b=\lceil h\sqrt{K/2}\rceil,\quad v=h^2,\\
 A=h^{1/5},\qquad D_l=D_r=Ah^3,\qquad F=2h^{17/5}.
 \end{gathered}
$$

Then $r=h/K^{1/8}=\rho+O(h^{-1/10})$ and $b/h^5\to3$. The tenth power makes the scales below integral and all half-angle tangents rational. As in (22), $m=h^4/2+O(Ah^2)$, $m-\chi=1+O(h^{-2})$ and $(m+1)q\le1+O(h^{-2})$. For the last inequality drop the negative term $-zD_l$ in (6). Both $I,J\sim b/2$. The two errors $e_1$ in (13) are $O((A+h^{2/5})/h^2)$. As in (24), the primary blocks, the difference between $mb$ and the end area, and the two unused triangles cost at most

$$
 K/b+2b/h^2+O\!\left(h^2+h(A+h^{2/5})^2\right).
$$

### The two outside trapezoids

In each, $zh^2=2+O(1/h)$, $\chi=Ah^3+O(1)$ and $L/h^4=1/2+O(A/h^2)$ in local notation. Take scale $h$, starting tangent $1/h$ and reserves $Ah^{5/2}$ at both ends. Close with a bend. The first intercept is $Ah^{5/2}+O(Ah^2)$.

While $\omega=1/(hT)$ lies in $[1/3,1]$, the derivation of (18)–(20) with $p=3$ gives $b_*=A+O(1/h)$, $f=\theta^2/2+O(h^{-2})$, $\widehat\kappa/T=O(1/h)$ and $\nu=1+O(1/h)$. Indeed $M\ge\chi$, $Ma\le r(s)$ and $Mq$ has order $Ah$. A step has order $Ah^3$, larger than $M'T'=O(Ah^2)$. By (19) the rate of change of $\omega$ is $O(1/A)$ and the change per step is $O(1/h)$. Starting at $1/2+O(h^{-2})$, even the first step leaving this range would end at $1/2+O(1/A)$, which is impossible for large $h$. Thus (20) gives

$$
 F_*(\omega)=4\omega+1/\omega+O(1/A)=4+O(1/A).
$$

The last block costs $O(Ah^2)$ by (15). The three smaller trapezoids have base heights $Ah^{5/2}+O(Ah^2)$, slopes $(2+O(1/A))/h$ and lengths at most $(1+o(1))Ah^3$. This uses the bound on $L-e$ after (15) and $TY=O(Ah^2)$. Fill them at scale $n=\sqrt h$ with initial tangent $1/n$ and close with rows.

For $p=5$ and $\omega\in[1/3,3]$, we now have $b_*=A(1+O(1/n))$, $\nu=1+O(n^{-2})$ and $\widehat\kappa/T=O(1/n)$. The step has order $An^5$, while $M'T'=O(An^4)$. In (19) the rate is $(1+O(1/n))/(2A)$ over distance at most $(1+o(1))A$, so $\omega\le1+o(1)$ by the same first-exit argument. Equation (20) is bounded. For (16), $d_l=O(An^2)$, $r_0=O(n^2)$ and $P,Y=O(An^5)$, with $A=n^{2/5}$. If the first cut does not fit, $L=O(An^4)$ and plain columns suffice. The three trapezoids and their upper triangles thus cost $O(Ah^{5/2})$. Each outside trapezoid costs at most

$$
 2h^3+O(h^3/A+Ah^{5/2})=2h^3+O(h^{14/5}).
$$

### The middle and its three smaller trapezoids

In (8), $\zeta h^3\to6$, $H\sim h^4/2$ and $W_m\sim2h^{17/5}$. Set $G=h^{14/5}$. Then $TW_m=O(h^{7/5})=o(G)$, and (9) costs $O(h^{13/5})$. Use (21) with tangent $h^{-6/5}$ and $D=h^{14/5}$. We get

$$
 \begin{gathered}
 T_m\sim2h^{-6/5},\quad \kappa_m\sim(2/3)h^{-9/5},\quad Z_m\sim h^{3/5}/3,\\
 M\sim2h^{17/5},\qquad P\sim h^4/2,\qquad P/Z_m\sim(3/2)h^{17/5}.
 \end{gathered}
$$

In particular $P/Z_m<M$, $0\le\Delta<2$ and $T_mY_m=o(P)$. Exact contact in (15) gives $O(Ph^{-6/5})=O(h^{14/5})$. The two triangular bases are $O(h^{14/5})$, so their row losses have the same bound.

The three smaller trapezoids now have scale $n=h^{3/5}$, $p=14/3$, height $(1+o(1))n^p$, slope $(2+o(1))/n^2$ and length at most $(2+o(1))n^{p+1}$. Start with $1/n$. The derivation of (18)–(20) does not require integral $p$. On $[1/3,3]$ for $\omega$, $b_*=1+o(1)$, $\nu=1+o(1)$ and the step has order $n^p$. The rate in (19) is $1/2+o(1)$, with change $O(1/n)$ per step. Hence $\omega\le3/2+o(1)$. Equation (20) is bounded and (16) costs $O(n^p)$ since $d_l,r_0=O(n^2)$ and $P,Y=O(n^p)$. When $L<s_0=O(n^{p-1}+n^2)$, plain columns suffice. In either case the loss is $O(h^{14/5})$.

### The two caps

Each cap has $L\sim2h^{17/5}$, $\chi\sim h^{14/5}$ and $z\sim2h^{-2}$. Use one block with $t=2h^{-7/10}$. Then

$$
 T\sim4h^{-7/10},\quad q\sim8h^{-7/5},\quad
 \kappa\sim32h^{-4/5}=o(T),\qquad Z\sim4h^{3/5}.
$$

Use $M=\lceil(\chi-w)/(a-qzT)\rceil$ and $s=(\varrho(M)-\chi)/z$. Thus $M\sim h^{14/5}$, $s=MT+O(1/z)=O(h^{21/10})$, $M-\chi=O(h^{7/5})$ and $d_l=O(h^2)$. Since $MZ\sim4h^{17/5}>L$, the row ending has $P=\lfloor(L-s)/\lambda\rfloor$ and $r_0<\lambda$. In (16), $Mqw/z=O(h^{27/10})$ and $(\lambda-1)P=O(h^2)$. The full loss is $O(h^{14/5})$.

### Optimizing the scale

Adding four ends gives

$$
 \begin{aligned}
 C&\le4(2\sqrt{2K}/h+4h^3)+O(h^{14/5})\\
  &=K^{3/8}\Phi(r)+O(K^{7/20}),\qquad
 \Phi(r)=4(2\sqrt2/r+4r^3).
 \end{aligned}
$$

Since $\Phi'(\rho)=0$, rounding the tenth root costs $O(h^{-1/5})$ in $\Phi$. As $\Phi(\rho)=64\rho^3$, this proves (2). The coefficient $64\rho^3$ alone does not give a guarantee for a specified finite $K$.

## 11. How many more squares fit?

Compare two packings at the same integer threshold $K$. If the reference loses $C_{\rm ref}$ squares, the gain is $\Delta N=C_{\rm ref}-C$. We use two different references from Evan Daniel (evand). These comparisons say nothing about optimality at any one $K$.

### Default angle, all admissible widths

[Daniel's junction rule](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction.py) takes half-angle tangent $1/b+10^{-12}$. Let $N_E$ be the largest count over $2\le b\le K-4$. We reproduce both the count and the smallest maximizing width for every row of [his table through 400](https://github.com/evand/square-packing/blob/412e53061de276471314532b26aeb777939f2f20/search/ryu/junction-table-15-400.txt). Beyond 400 we apply the same rule ourselves.

| $K$ | $N_E$ | $N$ | $N-N_E$ |
|---:|---:|---:|---:|
| 15 | 206 | 209 | 3 |
| 400 | 159,888 | 159,892 | 4 |
| 1,000 | 999,822 | 999,827 | 5 |
| 100,000 | 9,999,998,212 | 9,999,998,518 | 306 |
| 1,000,000 | 999,999,994,344 | 999,999,996,418 | 2,074 |

For the 986 integers from 15 to 1,000 the gain is 2, 3, 4 or 5 squares in 4, 114, 456 and 412 cases respectively. The [individual counts](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/small/comparison.csv) sum to a gain of 4,234 across these distinct boxes, including 1,576 through 400.

These are separate finite constructions. The [coordinate certificates](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/small/README.md) describe rectangles tiled by unit squares and exact translations of those rectangles. The checker tests the side length, orthonormal bases, containment and separating axes using integers. It subdivides a family of translates when its convex hull alone cannot establish separation. Thus it can check the last row using only 1,663 families. No part of Theorem 1 relies on these examples.

### Published formula guarantees

For $K\ge7$, [Daniel's two bounds](https://evand.github.io/square-packing/k2c/) give the admissible deficit below. Use only the first entry when $K<300\,000$.

$$
 C_D=\min\left\{4\left\lceil\sqrt{2K-7}\right\rceil,\
 \left\lceil18.9K^{2/5}+35.7K^{1/5}+122\right\rceil\right\}.
$$

For instance $C_D=5\,436$ at $K=10^6$, giving a gain of $1\,854$ over the formula. For larger inputs we [evaluate the profiles](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/finite/comparisons.py) at $K$ itself and use the best valid count among the candidates in Section 5. This may improve on the interval's uniform guarantee.

| $K$ | $C_D$ | $C$ | $C_D-C$ |
|---:|---:|---:|---:|
| $10^{11}$ | 480,527 | 332,224 | 148,303 |
| $10^{12}$ | 1,201,599 | 784,108 | 417,491 |
| $10^{14}$ | 7,546,873 | 4,372,252 | 3,174,621 |
| $10^{16}$ | 47,531,357 | 24,312,320 | 23,219,037 |
| $10^{20}$ | 1,890,357,122 | 763,602,164 | 1,126,754,958 |
| $10^{24}$ | 75,244,507,875 | 24,062,739,936 | 51,181,767,939 |

For example, at $K=10^{16}$ the new packing has $10^{32}-24\,312\,320$ squares. The last column compares with the formula only. Holding the perturbation $10^{-12}$ fixed in the default angle as $K$ grows gives a different comparison.

## Reproducibility

The [computational supplement](https://github.com/wand125/square-packing/blob/main/problems/square-deficiency/README.md) includes the finite interval cover, a generator that does not read this cover, the rational estimates for the infinite range and the separate geometry certificates. It also gives commands and expected totals. Block counts are products. A sum of floors of an arithmetic progression is evaluated by the Euclidean algorithm, so even a row count need not be expanded into individual coordinates.

Extract the [release archive](https://github.com/wand125/square-packing/releases/download/square-deficiency-v1/square-deficiency-v1.tar.gz) and run the following commands in `square-deficiency/`. Python 3.10 or later with the standard library suffices.

```
python3 -IS verify.py
python3 -IS construct.py 10000000000000000
```

The first command checks the numerical conditions and the certificates. The second reproduces the count at $10^{16}$ in Section 11. For $K>2^{92}$, `construct.py` gives a guaranteed count and computes the actual count if called with `--count`. The geometric implications and the asymptotic argument are proved in the text.

## References

1. P. Erdős and R. L. Graham. [On packing squares with equal squares](https://mathweb.ucsd.edu/~ronspubs/75_06_squares.pdf). *Journal of Combinatorial Theory, Series A* **19** (1975), 119–123.
2. H. D. Bui. [Square packing with $O(x^{0.6})$ wasted area](https://arxiv.org/abs/2508.04603v2). arXiv:2508.04603v2, 2026.
3. S. Ryu. [Packing $k^2-c$ unit squares](https://github.com/squarepacker/k2-minus-c-upper/blob/v1.1/paper/paper.tex). An upper bound of order $k^{3/8}$ for the deficiency. Preprint v1.1, 10 October 2026.
4. H. Karakuş. [The cost of shrinking a perfectly tiled square](https://github.com/Hakkush-07/square-packing/blob/258736fca644fadeb8b562fccb0b3fea76d844e6/papers/the-cost-of-shrinking-a-perfectly-tiled-square.tex). Manuscript and [Lean lower bound](https://github.com/Hakkush-07/square-packing/blob/258736fca644fadeb8b562fccb0b3fea76d844e6/SquarePacking/Deficiency.lean#L23), 2026.
5. E. Daniel. [Short of a Square](https://evand.github.io/square-packing/k2c/). Square Packing Atlas. [junction.py and the accompanying table](https://github.com/evand/square-packing/tree/412e53061de276471314532b26aeb777939f2f20/search/ryu) (`412e530`).
