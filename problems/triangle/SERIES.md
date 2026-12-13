# The series n = T_{m−1} + 1 and the lattice certificate

For m ≥ 2 let v_m = m + 2/√3 and n_m = m(m − 1)/2 + 1 = T_{m−1} + 1.

The [direct geometric proof and its Lean sources](certificates/series11-23/lean/README.md)
establish s△(n_m) ≥ v_m for every such m. For squares of common side a > 0 the
bound scales to a v_m. This proof covers the mesh, sides and corners directly.
The independent certificate route is described below.

## Construction of the certificate

For m ≥ 3, `tools/make_lattice_cert.py m out.json` writes the certificate for side v_m:

- take the points of the unit triangular lattice that form an equilateral triangle of side m − 2,
  that is, T_{m−1} points of weight 1;
- place it so that its centroid is the centroid of the container.

The bottom row then lies at height 1/3 + √3/3 for every m, at x = 1 + 1/√3 + i. These are exactly
the shared vertical edges of a tight bottom row of m squares. All pairs at distance 1 are listed
for Lemma P. The certificate is invariant under the symmetry group of the triangle, and m = 3
gives the n = 4 certificate.

The total weight T_{m−1} is smaller than n_m. To prove s△(n_m) ≥ v_m one must
also show that every closed unit square in the triangle contains a lattice point.
For m = 3 see [the four-square proof](certificates/n4/PROOF.md).
For **every integer m ≥ 4**, the [six-point reduction](certificates/series11-23/README.md)
gives this capture statement using only the m = 4 check. The minimum for seven
squares alone would not suffice.

## Where it is sharp

Axis-parallel rows standing on the base fit floor(m − 2j/√3) squares at height j, for j = 0, 1, ….

- For 3 ≤ m ≤ 8 the rows hold exactly n_m squares, so s△(n_m) = v_m:

  | m | n | rows |
  |---|---|---|
  | 3 | 4 | 3 + 1 |
  | 4 | 7 | 4 + 2 + 1 |
  | 5 | 11 | 5 + 3 + 2 + 1 |
  | 6 | 16 | 6 + 4 + 3 + 2 + 1 |
  | 7 | 22 | 7 + 5 + 4 + 3 + 2 + 1 |
  | 8 | 29 | 8 + 6 + 5 + 4 + 3 + 2 + 1 |

- For m = 9 the rows hold only 9 + 7 + 6 + 5 + 4 + 3 + 2 = 36 squares. For n = 37 the certificate still gives
  the lower bound, and a different packing (`certificates/n37/upper/`) reaches side v_9, so s△(37) = v_9 as well.
- For m = 10 the rows hold only 10 + 8 + 7 + 6 + 5 + 4 + 3 + 1 = 44 squares. For n = 46 the certificate gives
  the lower bound, and Joshua Wolk's packing from Friedman's table (`certificates/n46/upper/`) reaches side
  v_10, so s△(46) = v_10.
- For m = 11, eleven squares in a tight bottom row and 45 above them reach v_11.
  The [exact coordinates](certificates/series11-23/n56.json) and the lattice bound
  together give **s△(56) = 11 + 2/√3**.

In general the lattice triangle has about m²/2 points. The number of squares that fit in the
triangle of side v_m grows only like its area, about (√3/4)m² ≈ 0.433m². So for large m the
lattice estimate eventually falls below the area bound. In particular,
[subtracting the empty corners](CORNER-AREA.md) gives a stronger bound at
n = 232 and 254. We do not claim equality for all m.

## Earlier direct checks

| n | m | statement | checker nodes | time |
|---|---|---|---|---|
| 7 | 4 | s△(7) = 4 + 2/√3 | 1080 | 8 s |
| 11 | 5 | s△(11) = 5 + 2/√3 | 1586 | 15 s |
| 16 | 6 | s△(16) = 6 + 2/√3 | 2706 | 25 s |
| 22 | 7 | s△(22) = 7 + 2/√3 | 4240 | 63 s |
| 29 | 8 | s△(29) = 8 + 2/√3 | 5770 | 91 s |
| 37 | 9 | s△(37) = 9 + 2/√3 (packing in `certificates/n37/upper/`) | 7668 | 171 s |
| 46 | 10 | s△(46) = 10 + 2/√3 (packing in `certificates/n46/upper/`) | 7296 | 338 s |

For n = 37 see `certificates/n37/PROOF.md` for the packing and the remarks on the value listed in Friedman's table.
For n = 46 see `certificates/n46/PROOF.md`.

## Additional direct checks and the general bound

The [records for m = 11 to 23](certificates/series11-23/README.md) report
13 historical subdivision checks and two independent sweeps (m = 11, 12).
For the short verification run
`python3 -IB certificates/series11-23/verify_lattice.py --seed` from
`problems/triangle/`. It checks the six-point premise once and regenerates
the 13 inputs. It also verifies the 56-square packing. The geometric reduction
works beyond this finite list. The [comparison table](https://wand125.github.io/square-packing/triangle-records.html#records)
shows the two area bounds alongside the lattice values.
