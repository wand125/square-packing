# Sources and scope of the rectangle proofs

[Overview](README.md) · [Nine squares and fixed heights](PROOF.md) · [Staggered rows](STAGGER.md) · [Four squares](FOUR.md) · [Lean proofs](../../lean/README.md)

We distinguish recorded packings, earlier lower bounds and the arguments used in this directory. The comparisons below are limited to the cited material. They make no claim of priority or peer review. Commit dates are given in UTC and do not establish when a result was first made public.

Write $D(n)$ for the least short side of a $2:1$ rectangle holding $n$ unit squares. Use $W_n(H)$ for the least width at fixed height $H$, with either side allowed to be longer. All squares may rotate and touch, and interiors must be disjoint. Put $R=\sqrt2$ and $T=4-R$.

## The constructions

Erich Friedman's [Squares in Dominoes](https://erich-friedman.github.io/packing/squindom/) credits **Evert Stenlund** with the four- and nine-square packings in June 2010. The nine-square dimension is $2+R/3$. The same value follows from the segment $x+y=6+R$ in the $S_8$ table of [Math Magic, June 2010](https://erich-friedman.github.io/mathmagic/0610.html), attributed there to **Maurizio Morandi**. In that table the boundary of $S_8$ is where nine squares start to fit, and the segment includes $y/x=1/2$.

The [rectangle data in this repository](../../../rectangles/README.md) give constructions. For five through fifteen squares the [edge files](../../../rectangles/data/edges) have 17 pieces meeting $2<a<T$ in a nonempty interval. Each has a horizontal piece $b=\lceil n/2\rceil$ from $a=2$, and each odd count has a second piece $b=\lfloor n/2\rfloor+2+R-a$ starting at $a=1+R$. The two formulas agree at the junction. For these counts the predicted widths exceed the heights through $T$, so the convention $a\le b$ is consistent. The [width proof](PROOF.md) supplies a matching lower bound for this range. It makes no claim about all greater heights. In particular the seven-square piece `7.N1` in the data starts beyond this interval.

## Chords and wall counts

* **Classical estimates.** Walter Stromquist's two-line bound is recorded by Wolfram Bentz in [Optimal Packings of 13 and 46 Unit Squares in a Square, Lemma 6, p. 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r126/pdf/#page=3) (2010). For an open square of side greater than one whose centre is between two parallel lines at distance $A\le1$, it gives a total intersection length of at least $\min(1,2R-2A)$. Hiroshi Nagamochi's [Lemma 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r37/pdf/#page=5) and [Lemma 7(i)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r37/pdf/#page=10) (2005) give wall-chord precedents, including the line $y=0.9$. Our proof derives the needed chord estimates directly. It does not depend on his scoring lemma.
* **The line used here.** Evan Daniel's [September note, Section 3](https://github.com/evand/square-packing/blob/e5181076ec3b5b93758f18cb9a7d28505b2e5f00/s12/notes/chord-lemma.md#L185-L188) already gives the exact distance $d=R-1/2$ and centre cutoff $Y=3R/2-1$ for a unit chord. His [6 October formalisation](https://github.com/evand/square-packing/commit/d9b563a1106219016bafa9d65bb2e3453def52b9) and the [ChordLine source](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/ChordLine.lean#L4-L40) use the same factors. His count of at most three near one wall concerns a square container of side at most four and disjoint closed pieces.
* **The present use.** We count open intervals inside squares to allow boundary contact. In Sections 2–3 of [the width proof](PROOF.md), two lines are $A=H-2d$ apart. The classical minimum above equals one throughout the height range where we use the lines. For a middle square, its centre must clear both wall rows. This additional restriction and an angle-dependent cutoff give the stronger sum $2R-2A=6R-2-2H>1$ for that square. Near $T$ we also compare the integer counts before and after the two middle chords. The hand proof then connects the remaining middle square to the two ends of a row.

Daniel's [survey of geometric arguments](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/notes/proof-anatomy.md) and the [Stromquist review in jlevy/squares](https://github.com/jlevy/squares/blob/30d54c2f91d4452d144f503821e79a949d58f183/docs/project/reviews/review-2026-09-07-stromquist-helper-arguments.md) give further context on using geometry to constrain the subsequent count.

## Separating lines and slope corrections

The proof was developed with Daniel's [Squares in Rectangles, Section 5](https://evand.github.io/square-packing/rect/) as a reference. We use the following results and comparisons from [his fixed source revision](https://github.com/evand/square-packing/tree/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack).

| Earlier argument | Use or comparison here |
|---|---|
| [StripWalk](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripWalk.lean#L5-L46) orders centres in a strip below height two, separates neighbours and adds differences of intercepts. | Section 4 applies the ordering to one wall row and the middle square. Two sums run in opposite directions towards that square. |
| [StripKernel](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripKernel.lean#L21-L23) uses the worst centre height in a strip symmetric about its midline. Its [wall bound](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripKernel.lean#L167-L174) rearranges to the first estimate in (5). | We use intercepts at height one and retain $w\le y\le Y'$ with the actual half-height $w$ and angle-dependent upper bound $Y'$. |
| [StripPot](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripPot.lean#L17-L41) treats the two breakpoints and [same-sign lines](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripPot.lean#L218-L224). | The former gives the same deficit $Q(p)$ in Appendix B. The latter agrees with the estimate on the floor side. For the other endpoint we use (6) and (7). |
| [StripOdd](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripOdd.lean#L39-L49) uses the parity of the line index, with further corrections in [StripBand](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripBand.lean#L46-L69). | Our inequality (3) uses one signed function $F$ with $K=12/5$ and $B(p)=\min(0.32p,0.225p+0.0425,3-2R)$. It is chosen to close the estimate at the middle square. |

### What follows directly from earlier results?

Daniel's [25 October record](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/search/rectfront/RECTFRONT.md#L471-L475) and [strip theorem](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripBandMain.lean#L224-L228) cover three, five, seven and nine squares for every strip height $1\le h<2$. This includes a band still described as open in the earlier exposition. His [five-square theorem](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/Rect5Iff.lean#L34-L40) treats arbitrary rectangles. In particular $W_5(H)$ in the present table is already covered.

There is a general overlap as well. For $n$ squares at height $H$, after reflection at least $q=\lceil n/2\rceil$ centres lie in the lower half. Those squares fit in a strip of height $(H+R)/2$. For $2\le H\le3R-2$ this height is at most $h_0=2R-1$. Enlarge the strip to $h_0$ and combine [the strip walk](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripWalk.lean#L64-L73) with [the bound on every step](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripKernel.lean#L128-L134). Each step costs at least $2R-h_0=1$. Thus $W_n(H)\ge q$, attained by two rows. The odd strip theorem also gives this bound up to $H=3R-2+2(3-2R)/(q-1)$ for $q=3,5,7,9$.

For a nine-square domino of short side $L<2+R/3$, five centres therefore fit in the lower half after reflection. The five squares fit in width $2L<5$ and height $h=(L+R)/2<2$. The [five-square strip bound](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/Rect5Iff.lean#L20-L32) gives $2L+4h\ge4+6R$, or **$L\ge1+R$**.

This reduction alone loses information. Take $L_0=(7+2R)/4$ and $d_0=(2L_0-1)/4$. Place five centres at $x=1/2+jd_0$ for $j=0,\ldots,4$. At even indices use upright squares at height $1/2$, at odd indices diamonds at height $L_0/2$. They fit in $2L_0$ by $L_0$. Neighbours touch along a diagonal support since $d_0+L_0/2-1/2=1+R/2$. Non-neighbours are separated horizontally by at least $2d_0>R$. All five centres are in the lower half even though $2+R/3-L_0=(3-2R)/12>0$.

### Why change the correction?

Here is one specific test. It shows the limitation of a direct transfer, without claiming that other deductions from the earlier theorems are impossible.

A single wall row fits in height $h_0=2R-1$. This follows from $Y+R/2=h_0$ for the original cutoff. For the added low-tilt squares $y\le4-2R<1.172$ and $w<0.65$, so $y+w<1.822<h_0$. Write $C=3-2R$ and $\beta=1-h_0/2=C/2$. If $x=\lvert v\rvert$ and $y=\lvert u\rvert$ are the two coefficient magnitudes, Daniel's [bound B](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripPot.lean#L186-L189) and [bound S](https://github.com/evand/square-packing/blob/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack/StripS.lean#L314-L319) give for his step cost $\kappa$

$$
\frac{\kappa-1}{\beta}
\ge\max\big(x+y-2,\min(\lvert x-y\rvert,2-x-y)\big)
\ge\big\lvert\lvert x-1\rvert-\lvert y-1\rvert\big\rvert .
$$

The last inequality follows by splitting at $x+y=2$. Thus $\phi(t)=\beta(1-\lvert\lvert t\rvert-1\rvert)$ satisfies $\kappa\ge1+\phi(u)-\phi(v)$. Moving the reference height for intercepts from $h_0/2$ to one gives $F_*(t)=\phi(t)-\beta t$. This is a consequence we derive here from the two estimates. In particular $F_*(t)=0$ for $0\le t\le1$ and $F_*(t)=C(1-t)$ for $t>1$.

Use a middle square with edge direction $(4/5,3/5)$ at centre height $1+b$ with $b=R/6$. Take final coefficients $t=3/4$ and $1/t=4/3$ in (4) of the [width proof](PROOF.md). Its supports are $h(t)=5/8$ and $h(-1/t)=5/6$. The contribution estimated using $F_*$ falls short of the required $g=2R/3$ because

$$
\begin{aligned}
&h(t)+h(-1/t)-b(t+1/t)\\
&\quad+F_*(t)+F_*(1/t)-g=(33-25R)/72<0.
\end{aligned}
$$

The function $F$ of our row inequality vanishes at both coefficients, improving this particular estimate by $C/3$.

## Four squares in chronological order

* **1 October 2026.** The [earlier domino repository](https://github.com/wand125/squares-in-domino/commit/6178f86c86a62f422c1a02c191ddcde3b78cedcb) records the cubic, an exact packing and a seven-point lower-bound proof with two independent checkers. See the [proof in this repository](../n4/PROOF.md).
* **11 October 2026.** [Daniel's note, Section 6](https://github.com/evand/square-packing/blob/7e3176f6ebcef8c506eff053c264e37899d75b21/notes/strip-split.md#L241-L254) lists that exact result, its two checkers and its seven weighted points. At that time the certificate had no Lean proof.
* **21 October 2026.** Daniel's [four-square rectangle theorem](https://github.com/evand/square-packing/commit/ee4d2cce71aa9669b789864a3dcc0dee6209b397) gives a general criterion. The [present calculation](FOUR.md) specialises it to a domino and proves the minimum by a polynomial identity. The four-square formalisation includes Daniel's code under the MIT licence, with provenance and adaptations documented in the [Lean directory](../../lean/README.md). The nine-square proof and the staggered-point proof do not import his rectangle theorem.

## Staggered points and other exact counts

The corner, pair, triangle and chord arguments have precedents in [Friedman's technical lemmas, Section 4](https://erich-friedman.github.io/papers/squares/squares.html#technicallemmas). Earlier [triangle-container proofs in this repository](../../../triangle/certificates/series11-23/lean) also use them. The [staggered-point proof](STAGGER.md) uses strict interior capture, rows at vertical spacing $\sqrt3/2$, a horizontal spacing below one and explicit treatment of the exposed ends of the rows. The implementation adapts some of the earlier triangle proof code.

Several values also follow by other routes. These comparisons concern the results, without introducing dependencies into the staggered proof.

* Daniel's rectangle theorems give $D(3)=3/2$ and the lower bound two for five through eight squares. For example, a smaller domino for five would give $2L<5$ and require $6L\ge4+6R$, impossible when $L<2$.
* Putting two copies of a domino one above the other gives a square of side $2L$. Thus the [square result for 32 squares](https://evand.github.io/square-packing/k2m4/) gives $D(16)\ge3$. More generally, the [integer-rectangle theorem in this repository](../../../rectangle-upper-bounds/README.md) bounds the count by $AB-5$ when both dimensions are strictly below integers $A,B\ge8$. Taking $A=B=m$ after doubling gives $D(n)\ge m/2$ when $2n\ge m^2-4$. This applies to 31–32, 48–50, 70–72 and 96–98 in the table.
* For 95, if $L<7$, increase the width to $\max(2L,13)<14$ and add a row of 13 squares. The resulting height is below eight, but there are $108=14\cdot8-4$ squares, violating the same theorem.
* [Karakuş, Corollary 6.1](https://arxiv.org/html/2609.37410v1#S6) excludes $AB-1$ squares when both sides are strictly below integers $A,B\ge2$. In a domino this covers, for example, 17 and 18 with $A=6,B=3$, and 31 and 32 with $A=8,B=4$. The [staggered rows](STAGGER.md) also apply when the short side is a half-integer, as in the 20- and 21-square cases.

The [formal statements and reproduction instructions](../../lean/README.md) separate the proof of minimum width up to $4-\sqrt2$ from the formal classification of optimal odd packings up to $5\sqrt2/2-1$. The [hand classification](PROOF.md) covers $1+\sqrt2<H\le4-\sqrt2$.
