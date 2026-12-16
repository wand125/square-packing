# Eleven squares, four sections

[日本語](README.ja.md) · [Proof](PROOF.md) · [Replay](REPLAY.md) · [Sources](REFERENCES.md)

The least side of a square that can hold eleven independently rotated **unit squares** is approximately **3.8770835900**. With the container fixed and the tiles unlabelled, there are **exactly eight** optimal layouts. The eight form one orbit under the rotations and reflections of the container.

[![Trump’s packing. The five tilted squares are G, I, J, K and P. The six upright squares are A through F.](figures/packing.svg)](PROOF.md#construction)

## The exact statement

Let $p$ be the unique root in $(0.3657693,0.3657694)$ of

$$
5p^8-10p^7-2p^6+14p^5+12p^4-6p^3+2p^2+2p-1=0 .
$$

Set $L_*=(4+6p)/(1+2p-p^2)$. For each $a>0$, a closed square of side $L$ accommodates eleven closed squares of side $a$ **if and only if** $L\ge aL_*$. Their interiors must be pairwise disjoint. Contact along edges and at vertices is allowed. Each placement can choose its own angle. At equality we count a layout as a set of eleven closed subsets of the plane. Relabelling a tile or rotating it by a quarter-turn about its own centre leaves the layout unchanged.

The [final audit](Kit/audit/CheckFinal.lean) spells out the statement, including the enclosure $3.8770835\le L_*\le3.8770836$. The [manuscript](PROOF.md#construction) also gives a tighter enclosure for numerical illustration.

## How to read the proof

1. [Construction](PROOF.md#construction). Check all 55 pairs of tiles by rectangles and oblique projections.
2. [Reduction](PROOF.md#opening). Twelve fixed marks leave five possible assignments. One finite proof uses 15 labels to handle them together.
3. [Localization](PROOF.md#reduction). Integer inequalities keep every possible tile center and orientation in a shrinking family of bounds. The final 103 survivors are bounds on individual tiles.
4. [Equality](PROOF.md#sections). Four lines compare five pairs. Every departure from a common tilt increases a section length. A chain of inequalities forces all five increases to vanish.
5. [Counting](PROOF.md#eight). The central tile distinguishes the eight symmetries.

[Walter Trump’s construction, Manasseh Ahmed’s optimality proof and the classification credited to Joshua Levy](REFERENCES.md) predate this presentation. This package gives the four-section argument with its Lean proof, **P1 Clip r9**. It has its own proof inputs and does not load the earlier `n11-optimality` development.

## Start with a quick check

In this directory, with Python 3.10 or later, run

```sh
python3 -IB check.py
```

This reads the two manifests, the dependency order, the proof inputs and the published comparison tables. It runs offline and does not invoke Lean. For the full proof, follow [REPLAY.md](REPLAY.md). That path uses Lean 4.29.0-rc8, the pinned Mathlib revision and a separate LeanChecker replay for each module.

| Input | Files | Lines | UTF-8 bytes |
|---|---:|---:|---:|
| Handwritten Lean | 64 | 6,285 | 246,253 |
| Generated Lean with integer witnesses and their connections | 50 | 534 | 1,479,000 |
| Proof total | 114 | 6,819 | 1,725,253 |
| Type and axiom audits | 7 | 157 | 6,111 |
| All Lean inputs | 121 | 6,976 | 1,731,364 |

**Two completed builds.** The second began with the archived inputs from the first and an empty proof output directory. Both used the same toolchain and dependency environment. All [114 pairs of object hashes](evidence/builds.tsv) matched. Both passed 21 type examples and 32 [axiom queries](evidence/axioms.tsv). Only `propext`, `Classical.choice` and `Quot.sound` occur in the answers. The tables record those results. Rechecking the mathematics requires running the proof. Repeating a build does not constitute peer review.

## From the data to the theorem

The geometric argument in [TriMain](Kit/src/TriMain.lean) takes a localization result as input. The numerical proof in [TriResolved](Kit/src/TriResolved.lean) supplies that input. [TriFinal](Kit/src/TriFinal.lean) combines them. All five results below are in the namespace `S11.Single`.

| Result | Meaning |
|---|---|
| `completed` | The root, its bounds, feasibility at every scale, necessity of the bound and the fixed-box count. |
| `reduce_one` | Every feasible layout at the reference side can be carried into the eleven [target windows](PROOF.md#target) by symmetry and relabelling. |
| `exact_pose` | No tile in this normalized representation lies on the 45-degree ambiguity. A symmetry and relabelling recover the reference pose. |
| `describe` | A layout at equality belongs to the optimal family precisely when one unique symmetry label gives that layout after scaling. |
| `count_eight` | The family of optimal layouts in a fixed box has cardinality eight. |

The [square model](Kit/src/WallModel.lean) describes positions and real angles. [ElevenNear](Kit/src/ElevenNear.lean) states the windows, [GeoNat](Kit/src/GeoNat.lean) their integer encodings and [CountAll](Kit/src/CountAll.lean) the layout count. The smaller-box contradiction in [§8](PROOF.md#closure) uses A as a witness at the left wall. [TriMinimum](Kit/src/TriMinimum.lean) uses B. Both have center coordinate $x=1/2$.
