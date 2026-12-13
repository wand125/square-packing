# From squares in a square to squares in an isosceles right triangle

**Reference note.** The bounds here are consequences of the stated inputs.
They are separate from the proofs for [five](FIVE.md) and [nine](NINE.md).

Let $R(n)$ be the minimum **leg** of an isosceles right triangle containing
$n$ closed unit squares with disjoint interiors. Let $S(N)$ be the minimum
side of a square containing $N$ such squares. Each small square may be
translated and rotated independently. Contacts at a boundary are allowed.

The following implications convert existing lower bounds. No optimality
claim is made for any of the four triangular packings listed here.

## Two gluings and two strips

Suppose $n$ squares fit with leg $s$, and write $H=\sqrt2 s$.
A triangle and its reflection across the hypotenuse tile a square of side $s$.
Four copies with their right angles at a common point and the four
hypotenuses on the outside tile a square of side $H$. Thus

$$
S(2n)\le s,\qquad S(4n)\le H.
$$

Square interiors from different tiles are disjoint, even when the
original squares touched a side.

In leg coordinates $x,y\ge0,\ x+y\le s$, translate the packing by $(1,0)$
and add $\lfloor s\rfloor$ squares in the strip
$[0,1]\times[0,\lfloor s\rfloor]$. The combined packing lies in a triangle of leg $s+1$.

For a different extension, work in hypotenuse coordinates
$0\le Y\le X,\ X+Y\le H$. Translate by $(1,1)$ and add $\lfloor H\rfloor$
squares in $[1,H+1]\times[0,1]$. Indeed the translated squares lie above
$Y=1$ and satisfy $X+Y\le H+2$. Every point of the new strip satisfies
$Y\le X$ and $X+Y\le H+2$. Thus

$$
R(n+\lfloor H\rfloor)\le s+\sqrt2.
$$

Either operation can be followed by either gluing.

## Consequences

* For seven squares the four-copy construction gives $R(7)\ge S(28)/\sqrt2$.
* If $S(28)>4\sqrt2$, a packing of eight squares must have $H>6$.
  Otherwise embed it in the triangle with hypotenuse 6, add six along the
  hypotenuse, then reflect to get 28 squares in a square of side $4\sqrt2$.
  Having established $H>6$, use the actual triangle, add six, and reflect.
  This yields $R(8)\ge S(28)-\sqrt2$.
* Twelve squares require $H\ge7$ by the four-copy construction and
  [the square bound $S(48)=7$](https://squaremath.org/cases/48.html).
  The [triangle bound $R(10)=5$](../../README.md)
  also suffices. Add seven along the hypotenuse and reflect the resulting
  19-square triangle. Thus $R(12)\ge S(38)-\sqrt2$.
* Sixteen squares require $R(16)\ge R(15)=6$ by the same triangle source,
  or $R(16)\ge S(32)=6$ by the [32-square proof](https://squaremath.org/cases/32.html).

## Which numerical inputs are being used?

The following table uses the verification status reported by
[The Squares Project](https://squaremath.org/) on 14 December 2026.
Its status labels refer to replays in that project. This note uses
the geometric implications above without rerunning those certificates.

| $n$ | Input for the lower bound | Consequence for the leg | Known packing |
|---:|---|---|---|
| 7 | [T-142](https://squaremath.org/cases/28.html) | $R(7)\ge2297/(400\sqrt2)$ | $3+\sqrt2$ |
| 8 | [T-142](https://squaremath.org/cases/28.html) | $R(8)\ge2297/400-\sqrt2$ | $2+2\sqrt2$ |
| 12 | [T-375](https://squaremath.org/cases/38.html) | $R(12)>65779/10000-\sqrt2$ | $4\sqrt2$ |
| 16 | [$R(15)=6$](../../README.md) | $R(16)\ge6$ | $9/\sqrt2$ |

Here $2297/400>4\sqrt2$ by squaring, as required for eight squares.
The last column uses [Erich Friedman's Squares in Tans](https://erich-friedman.github.io/packing/squintan/).
The twelve-square example has three rows of lengths 6, 4 and 2 along
the hypotenuse. Since the lower bound is strict,
$0\le4\sqrt2-R(12)<5\sqrt2-65779/10000$.

### The 28-square inputs

* **Full replay recorded by The Squares Project.** The input for the
  first two rows is $S(28)\ge2297/400$ (T-142). See the
  [fine-net manifest](../../../square-lower-bounds/certificates/mixed_n28_L57425/ASSET.json).
* **Reported in the same registry, awaiting complete replay there.**
  This repository's [continuous-pose manifest](../../../square-lower-bounds/certificates/continuous_n28_L5745/ASSET.json)
  states $S(28)>1149/200$ (T-192). With that stronger input the
  consequences are $R(7)>1149/(200\sqrt2)$ and $R(8)>1149/200-\sqrt2$.
  The [registry](https://squaremath.org/cases/28.html) also lists
  de Winter's extension T-388 as reported. Neither of these two inputs
  enters the table.

### The 38-square inputs

This repository's [fine-net manifest](../../../square-lower-bounds/certificates/mixed_n38_L65775/ASSET.json)
already gives $S(38)\ge2631/400$, hence $R(12)\ge2631/400-\sqrt2$.
The table uses the stronger result $S(38)>65779/10000$ of de Winter.
[The registry entry for T-375](https://squaremath.org/cases/38.html)
documents a complete replay with the producer's code.

### Reproducing the inputs

The three linked manifests specify release assets, SHA-256 digests,
working directories and commands. Follow the [repository instructions](../../../../README.md)
for each source separately. The external T-375 verification is described
by the linked registry. For the right-triangle inputs, see the certificates
for [ten](../n10/PROOF.md) and [fifteen](../n15/PROOF.md).
The numerical consequences change if the inputs change.
