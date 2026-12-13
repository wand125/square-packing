# Unit squares in an equilateral triangle

Let s△(n) be the side of the smallest equilateral triangle that contains n non-overlapping unit
squares (any positions, any angles). The October 2026 results follow. See [later records](#later-records) for **n = 56**, the general lattice bound and subsequent proofs for 5, 6 and 9.

| n | s△(n) | ≈ | optimal packing (upper bound) | lower-bound certificate |
|---|---|---|---|---|
| 2 | 2 + 2/√3 | 3.1547 | two squares side by side on the base | the centroid, weight 1 (total 1) |
| 3 | 3/2 + √3 | 3.2321 | "pinwheel": one square on each side | 7 points of weight 1/3 (total 7/3) |
| 4 | 3 + 2/√3 | 4.1547 | three squares on the base, one on top | 3 points of weight 1 (total 3) and Lemma P |
| 6 | 2 + 4/√3 | 4.3094 | pinwheel of three side-by-side pairs, one pair on each side | localization tree: 6 certificates with exclusion boxes and obstacle points, closed by a lemma on three squares |
| 7 | 4 + 2/√3 | 5.1547 | rows 4 + 2 + 1 | lattice, 6 points of weight 1 |
| 11 | 5 + 2/√3 | 6.1547 | rows 5 + 3 + 2 + 1 | lattice, 10 points |
| 16 | 6 + 2/√3 | 7.1547 | rows 6 + 4 + 3 + 2 + 1 | lattice, 15 points |
| 22 | 7 + 2/√3 | 8.1547 | rows 7 + 5 + 4 + 3 + 2 + 1 | lattice, 21 points |
| 29 | 8 + 2/√3 | 9.1547 | rows 8 + 6 + 5 + 4 + 3 + 2 + 1 | lattice, 28 points |
| 37 | 9 + 2/√3 | 10.1547 | tight bottom row of 9, and 28 squares above in the shape of Friedman's n = 28 packing (our coordinates, `certificates/n37/upper/`) | lattice, 36 points |
| 46 | 10 + 2/√3 | 11.1547 | Joshua Wolk's packing: tight bottom row of 10, nine more axis-parallel squares, 15 + 12 squares tilted by ±60° (our coordinates, `certificates/n46/upper/`) | lattice, 45 points |

Upper bounds: our own certificates. For n = 2, 3, 4 and the series n = 7, …, 29 the packings are proved in
Lean 4 and checked by the kernel ([`lean/triangle/`](../../lean/triangle/), see "Lean" below). For n = 6,
37 and 46 they are packing certificates with exact coordinates in Q(√3), `certificates/n6/upper/packing.json`,
`certificates/n37/upper/n37_packing.json` and `certificates/n46/upper/n46_packing.json`, checked exactly by the two checkers in
[`tools/packing_check/`](../../tools/packing_check/). The packings are the ones listed in Erich Friedman's
Packing Center, "Squares in Triangles" (https://erich-friedman.github.io/packing/squintri/); for n = 37 the table
lists a packing by Gianluca Costantino (May 2026), and ours combines a tight bottom row with the shape of
Friedman's n = 28 packing (1997); for n = 46 the packing is Joshua Wolk's (September 2026). We claim no originality for the packings. The lower-bound certificates show that
they are optimal. For n = 7, …, 29 the packing is rows of axis-parallel squares standing on the base, and the
certificate is a patch of the unit triangular lattice (all weights 1, with Lemma P); the series and why the rows
stop being enough at n = 37 and 46 are described in `SERIES.md`.
The results are computer-assisted and checked by two independent checkers. The lower bounds in this table except for 6
and 46 and the upper bounds for n = 2, 3, 4, 7, …, 29 are also checked in Lean 4. They have not been peer reviewed.

## Literature checks for the October results

- Friedman's table lists n = 1 and n = 2 as "Trivial". The proof for n = 2 is included because it
  is the simplest instance of the method.
- For n = 3, 4, 6, 7, 11, 16, 22 and 29 we are not aware of a previous proof of optimality. We checked:
  - Friedman's page (as of 2026-09-30), which gives the packings but no proofs or lower bounds;
  - an arXiv search of abstracts containing "equilateral triangle", "squares" and "packing";
  - general web searches.

  We did not find a lower bound for this container. If you know of one, please open an issue.
- For n = 37 we prove s△(37) = 9 + 2/√3 ≈ 10.15470: our own packing with exact coordinates
  (`certificates/n37/upper/`, two exact checkers) gives the upper bound, and the lattice certificate the lower
  bound. We do not claim the packing as new: Friedman's table lists a packing of 37 squares by Gianluca
  Costantino (May 2026), and the part above the bottom row uses the shape of Friedman's n = 28 packing (1997).
  The table (as of 2026-10-01) lists side 10.15299, below our lower bound; we take it to be a typo. See
  `certificates/n37/PROOF.md`.
- For n = 46 we prove s△(46) = 10 + 2/√3 ≈ 11.15470, the value listed in Friedman's table for Joshua Wolk's
  packing (September 2026). The upper bound is that packing with our exact coordinates
  (`certificates/n46/upper/`, two exact checkers), and the lower bound is the lattice certificate for m = 10,
  checked by both checkers. We are not aware of a previous proof of optimality. See `certificates/n46/PROOF.md`.

## The method

Each lower bound is a finite weighted point set in the triangle T_v of side v = the claimed
value. The checkers prove two things:

1. **Capture.** Every closed unit square Q ⊆ T_v, at any position and any angle, contains points
   of total weight ≥ 1. A point on the boundary of Q counts. This is checked at the container
   itself, with margin zero.
2. **Budget.** The total weight is < n.

Then n squares do not fit in a triangle of side L < v.

- Suppose they did, with disjoint interiors. Translate each square by (v/L − 1)(c_i − G), where
  c_i is its centre and G the common centroid.
- The translated squares are pairwise disjoint closed unit squares in T_v.
- Each of them captures weight ≥ 1, so the total would be ≥ n. This contradicts the budget.

With the packing of side v, this gives s△(n) = v. Details are in `certificates/n*/PROOF.md`.

**Localization (n = 6).** The optimal packing for n = 6 is held in place by contacts between squares, not only
by the walls, and the proof uses a tree of certificates instead of a single one (`certificates/n6/PROOF.md`):

1. A D3 certificate with total < 6 whose exceptions are small boxes around the pinwheel positions. So some square
   is within 0.01 of its pinwheel pose.
2. With that square fixed in its box (an obstacle, given by obstacle points that every square disjoint from it
   avoids), a certificate with total < 5 forces a second square into its box.
3. With two squares in their boxes, a certificate with total < 4 forces the third square of a C3 image of the
   triple {0, 1, 3} into its box.
4. A lemma on three squares, checked in interval arithmetic, shows that three squares in these boxes need
   L ≥ v. With strictly disjoint squares this is a contradiction.

The checker handles exclusion boxes and obstacle points (`checker/SPEC.md`, last section); the obstacle points
are proved separately (`certificates/n6/stage2/`).

**Lemma P (used for n = 4).** For two points p, q at distance exactly 1, a square whose chord
along the line pq crosses two opposite edges and meets the segment [p, q] contains p or q. This
handles the middle square of the base row, which holds both lower points on its two edges.

## Two independent checkers

- **`checker/`** subdivides pose space (centre box × angle bin, with u = tan(θ/2)).
  - For fixed u, the admissible centres in a box form a convex polygon whose vertices are
    rational functions of u.
  - Capture is checked at the vertices, with exact Bernstein bounds over Q(√3).
  - The soundness argument is in `checker/README.md`; the specification is in `checker/SPEC.md`.
  - Standard library only.
- **`checker2/`** is a second checker written from the specification, the proof notes and the
  certificate format, with a different method. Its README describes the method and what its
  author read (Independence section). It verifies the same certificates (n = 2, 3, 4 and the
  series up to n = 46) and rejects the negative controls.
- **`checker2/n6/`** re-checks every part of the n = 6 proof (the six certificates, the obstacle points,
  the triple lemma and its hypotheses, and the links between the stages) by other methods, written
  without reading the first checker's code.

## Reproducing

```bash
# checker 1 (Python 3.10+, standard library)
python checker/check.py certificates/n2/n2_cert.json --n 2
python checker/check.py certificates/n3/n3_cert.json --n 3 --max-depth 44 --jobs 8
python checker/check.py certificates/n4/n4_cert.json --n 4 --max-depth 32 --jobs 8
python checker/check.py certificates/n29/n29_cert.json --n 29 --max-depth 36 --jobs 12   # likewise n7 … n22
python checker/check.py certificates/n37/n37_cert.json --n 37 --max-depth 40 --jobs 16
python tools/make_lattice_cert.py 9 out.json   # regenerates certificates/n37/n37_cert.json byte for byte
python checker/check.py certificates/n46/n46_cert.json --n 46 --max-depth 40 --jobs 16
python tools/make_lattice_cert.py 10 out.json  # regenerates certificates/n46/n46_cert.json byte for byte
cd checker && python -m pytest -q tests          # needs pytest; about 1.5 minutes

# stand-alone check of the n = 2 lemma (needs sympy and mpmath)
python certificates/n2/check_n2.py

# n = 6: six certificates, obstacle points, triple lemma (commands in certificates/n6/PROOF.md)
python checker/check.py certificates/n6/loc3/cert_e1_100.json --n 6 --max-depth 40 --jobs 8
python certificates/n6/stage2/reprove_obstacles.py
```

Each run prints a JSON summary with `"status": "verified"`. The summary also contains the
certificate's sha256, the exact total weight and whether it is < n. The recorded runs are
`certificates/n*/check_record.json`. Checker 2 needs sympy and gmpy2; see `checker2/README.md`.

`tools/` has the float and exact random probes used as sanity checks (not part of the proofs).
It also has the script that checks the n = 3 pinwheel packing.

## Lean

[`lean/triangle/`](../../lean/triangle/) at the repository root contains Lean 4 proofs of
- `minSideTri n` for n = 2, 3, 4: `2 + 2/√3`, `3/2 + √3`, `3 + 2/√3`;
- `minSideTri n` for n = 7, 11, 16, 22, 29: `m + 2/√3` for m = 4, …, 8;
- the n = 37 lower bound `∀ s, PacksTri 37 s → 9 + 2/√3 ≤ s`.

All are checked by the kernel with only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`). The lower bounds use a third
checker, proved sound in Lean once: each leaf of a box tree carries a Farkas-type certificate
(nonnegative polynomial multipliers over Q(√3)) that the kernel checks. It covers all angles
directly and uses neither the D3 symmetry nor Lemma P. The trusted base and the build are
described in `lean/triangle/README.md`.

## Later records

**December 2026.** [The 56-square construction and proof](certificates/series11-23/README.md)
give **s△(56) = 11 + 2/√3**. Eleven squares lie along the base and 45 above them.
The [Lean proof of the minimum](certificates/series11-23/lean/ExactWitness.lean)
combines the geometric lower bound with the exact coordinates in one model.
See the [statements and verification instructions](certificates/series11-23/lean/README.md).
We make no priority or uniqueness claim.

For every integer m ≥ 2 the [lattice argument](SERIES.md) gives
s△(m(m − 1)/2 + 1) ≥ m + 2/√3. See the separate [geometric proof in Lean](certificates/series11-23/lean/README.md).
For m ≥ 4 a reduction to a six-point lemma also gives a short independent check.
We publish records for m = 11 through 23. Only m = 11 has a matching construction in
this batch. At n = 232 and 254 the [three-corner area bound](CORNER-AREA.md)
is stronger. See the [diagram and comparison table](https://wand125.github.io/square-packing/triangle-records.html).

From this directory, with Python 3.10+ and its standard library, run

```sh
python3 -IB certificates/series11-23/verify_lattice.py --seed
python3 -IB tools/check_corner_area.py
```

The first command checks the six-point premise, the construction and the identities
of the 13 inputs. The second checks the area comparisons. Read the accompanying
proofs for the geometric arguments. No release download is required.

The [geometric proofs](certificates/geometry/README.md) give
[s△(5)](https://wand125.github.io/square-packing/lean-proofs.html#tn5) =
[s△(6)](https://wand125.github.io/square-packing/lean-proofs.html#tn6) = 2 + 4/√3
and [s△(9)](https://wand125.github.io/square-packing/lean-proofs.html#tn9) = 3 + 4/√3.

[Five and six](certificates/geometry/FIVE.md) use the same lower bound.
[Nine](certificates/geometry/NINE.md) uses the five-square theorem.
The direct proofs cover the angle ranges by inequalities and do not use
the earlier five-square table of 22,528 cases. The illustrated pages above
also give the corresponding Lean theorem statements and axiom lists.

For [ten squares](certificates/geometry/TEN-CORNERS.md) the bounds are

$$
2+5.744/\sqrt3\le s_\triangle(10)\le 2+2\sqrt3 .
$$

The [three-cut proof](certificates/geometry/TEN.md) uses the lower bounds
for five and seven squares. Requiring separation from the square at each
corner adds $.004/\sqrt3$ to the earlier bound of $2+5.74/\sqrt3$.
The improved bound exceeds the one obtained by deleting one square
by about 0.00689887. Friedman's four-plus-six construction gives the
upper bound. The two bounds leave a gap of $.256/\sqrt3$.

From this directory, the following commands check the constructions and
selected identities in the proofs, including the arithmetic for ten.

~~~sh
python3 -IB certificates/geometry/check.py
python3 -IB certificates/geometry/check_ten.py
python3 -IB certificates/geometry/check_corners.py
~~~

## Licence

MIT (see `LICENSE`). The packings shown in the October table are from Erich Friedman's Packing Center.
