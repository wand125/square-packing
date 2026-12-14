# Unit squares in a domino

Let s(n) be the smallest v such that n non-overlapping unit squares (any positions, any angles)
fit in a v × 2v rectangle. See [27 short sides and the width theorem](certificates/geometry/) and the [interactive proof for nine](https://wand125.github.io/square-packing/domino.html#dn9). The original certificate for four follows.

| n | s(n) | ≈ | optimal packing (upper bound) | lower-bound certificate |
|---|---|---|---|---|
| 4 | largest real root of 5x³ + 8x² − 32x − 4 | 1.9302833067 | Stenlund (2010): two axis-parallel squares in opposite corners, two tilted squares (β ≈ 40.52°) in the middle | 7 points of weight 1/2 (total 7/2) |

Upper bound: our packing certificate `certificates/n4/packing.json` (exact coordinates in the cubic
field Q(t), t = tan(β/2)), checked exactly by the two checkers in
[`tools/packing_check/`](../../tools/packing_check/); they also check that the short side is the
largest real root of 5x³ + 8x² − 32x − 4. The packing is the one listed in Erich Friedman's Packing
Center, "Squares in Dominoes" (https://erich-friedman.github.io/packing/squindom/), as "s = 1.930+,
found by Evert Stenlund in June 2010"; we claim no originality for it. The lower-bound certificate
shows that it is optimal.

The result is computer-assisted. It has been checked by two independent checkers. It has not been
peer reviewed.

## Novelty

On Friedman's page (as of 2026-10-01), the entries other than the "Trivial" ones give packings
only, with no proofs or lower bounds. We are not aware of a previous proof that s(4) = 1.930+.
If you know of one, please open an issue.

## The method

The lower bound is a finite weighted point set in the rectangle R_v = [0, 2v] × [0, v], at the
claimed value v = v4. The checkers prove two things:

1. **Capture.** Every closed unit square Q ⊆ R_v, at any position and any angle, contains points
   of total weight ≥ 1. A point on the boundary of Q counts. This is checked at the container
   itself, with margin zero.
2. **Budget.** The total weight is < n.

Then 4 squares do not fit in a rectangle of short side L < v4. Move their centres away from the
centre of the rectangle by the factor v4/L. The squares become pairwise disjoint closed squares in
R_{v4}, each capturing weight ≥ 1, so the total would be ≥ 4 > 7/2. Details are in
`certificates/n4/PROOF.md`.

**Exact numbers.** v4 is a cubic irrational. The cubic is irreducible over Q and has three real
roots, so v4 has no expression in real radicals. Both checkers work exactly in Q(v4) (elements a + b·v4 + c·v4²). Signs are
decided by refining a rational isolating interval of v4.

**The wedge lemma.** The extremal packing is not rigid to first order: the two tilted squares can
rotate together, with overlap only of order t². So near the extremal pose, a square captures
either a corner point or the centre, and which one switches.

- Checker 1 proves "corner or centre" with a Farkas combination of two side constraints and one
  wall. Its key inequality is exactly v ≤ s(β), the formula of the one-parameter family of
  packings, whose minimum is v4.
- Checker 2 does not use this lemma. It handles the contact as a critical angle of an exact
  angular sweep.

## Two independent checkers

- **`checker/`** subdivides pose space (centre box × angle bin, with u = tan(θ/2)).
  - Capture is checked at the vertices of the admissible polygon, with exact Bernstein bounds
    over Q(v4).
  - It uses the D2 symmetry of the rectangle and the wedge lemma.
  - Standard library only.
  - The soundness argument and the field are described in `checker/README.md`.
- **`checker2/`** is an exact angular sweep of a line arrangement.
  - It uses no symmetry, no wedges and no box subdivision.
  - Its field implementation was written from the specification in `checker/README.md` only,
    without reading checker 1's code.
  - See `checker2/README.md` for the method and the independence statement.

Both verify `certificates/n4/n4_cert.json` at L = v4 exactly, and both reject the control at
L = v4 + 10⁻⁶.

## Reproducing

```bash
# checker 1 (Python 3.10+, standard library)
python checker/check.py certificates/n4/n4_cert.json --n 4 --max-depth 30 --jobs 4 \
    --u-breaks "K[-21/37;-11/37;15/37]"                      # ~5 s, "verified", total 7/2
python checker/check.py certificates/n4/below/n4_L9651_5000.json --n 4 --max-depth 44 --jobs 4
python tools/make_cert.py | cmp - certificates/n4/n4_cert.json   # regenerates the certificate byte for byte
(cd certificates && sha256sum -c SHA256SUMS)                 # or: shasum -a 256 -c
cd checker && python -m pytest -q tests                      # needs pytest; about 1 minute

# checker 2 (needs gmpy2 and sympy)
cd checker2 && python sweep_k.py ../certificates/n4/n4_cert.json --n 4 --jobs 4   # ~5 min

# the packing (upper bound), from this directory; the second checker needs sympy
python ../../tools/packing_check/check_packing.py  certificates/n4/packing.json
python ../../tools/packing_check/check_packing2.py certificates/n4/packing.json
```

Each checker-1 run prints a JSON summary with `"status": "verified"`. The summary also contains
the certificate's sha256, the exact total weight and whether it is < n. The recorded runs are
`certificates/n4/check_record.json` and `certificates/n4/below/*.check_record.json`.

## Controls

`controls/` holds three certificates that must fail, with the recorded runs:

- the same 7 points at L = v4 + 10⁻³;
- the same 7 points at L = v4 + 10⁻⁶;
- the certificate at L = v4 without the wedges (checker 1 cannot certify the switching contact
  without the lemma).

All three fail as expected. Checker 2 rejects the L = v4 + 10⁻⁶ control with an explicit pose of
captured weight 1/2.

## Later geometric proofs

The [proof guide](certificates/geometry/) uses $D(n)$ for the same short side
as $s(n)$ above. It covers 27 counts including every $n$ from 1 to 10.

- [Nine squares](certificates/geometry/PROOF.md) require $D(9)=2+\sqrt2/3$,
  matching Evert Stenlund's 2010 construction. Section 5 classifies all
  minimisers. The same argument gives the minimum width at every height
  from $2$ to $4-\sqrt2$ for every positive count.
- [Staggered rows](certificates/geometry/STAGGER.md) give a rectangle bound
  and, together with the elementary cases, 25 short sides.
- The [second proof for four](certificates/geometry/FOUR.md) uses Evan
  Daniel's rectangle theorem. The seven-point certificate above remains
  independently reproducible.

The [Lean project](lean/) checks the full width range. Its classification
of optimal packings for odd counts of at least five covers
$1+\sqrt2<H\le5\sqrt2/2-1$, including the optimal domino for nine.
The written classification extends to $4-\sqrt2$.
See [sources and prior results](certificates/geometry/REFERENCES.md).

## Licence

MIT (see `LICENSE`). The packing shown in the table is from Erich Friedman's Packing Center.
