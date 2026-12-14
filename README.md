# square-packing

This repository collects exact packing certificates, independent checkers, geometric proofs, Lean
formalizations and tools for packing unit squares. The original material came from ten repositories.
Each links here (see "Moved from" below). All are archived except n11-optimality-lean, which stays active
until its current work is merged.

`INDEX.json` lists certificate claims, check commands and any release assets, as well as checkers,
tools and Lean projects. For files kept in git, follow the listed documents and `check_cwd`.

## Layout

| Folder | Contents |
|---|---|
| [`problems/square-deficiency/`](problems/square-deficiency/) | [Packing just below an integer side length](problems/square-deficiency/PAPER.md). For every integer K ≥ 2 the deficit is below 25 K^(3/8). Working draft with interval and coordinate certificates (release `square-deficiency-v1`). |
| `problems/square-lower-bounds/` | Lower bounds for s(n), n unit squares in the smallest square: point, rectangle-density and mixed certificates (n = 18 to 101) |
| `problems/n17/` | Sub-pattern branch-and-bound certificates for n = 17 (for jlevy/squares): receipts, SHA-256, node counts and provenance; the data are available on request |
| [`problems/triangle/`](problems/triangle/) | [Proofs for 5, 6, 9 and a lower bound for 10](problems/triangle/certificates/geometry/) in an equilateral triangle, plus [the minimum for 56 and lower bounds for 67 and beyond](problems/triangle/certificates/series11-23/) |
| [`problems/right-isosceles/`](problems/right-isosceles/) | Optimal packings in a right isosceles triangle for 2, 3, 4, [5](problems/right-isosceles/certificates/geometry/FIVE.md), 6, [9](problems/right-isosceles/certificates/geometry/NINE.md), 10, 15 and 21 squares |
| [problems/domino](problems/domino/) | [Nine squares and 26 other exact short sides](problems/domino/certificates/geometry/) for 2:1 rectangles, with [Lean proofs](problems/domino/lean/) and an [interactive figure](https://wand125.github.io/square-packing/domino.html#dn9) |
| `problems/hexagon/` | Unit squares in a regular hexagon |
| [problems/rectangles](problems/rectangles/) | Certified constructions along the edges F_k for k = 2 to 15, [minimum widths at heights from 2 to 4 − √2](problems/domino/certificates/geometry/PROOF.md) and [staggered-grid bounds](problems/domino/certificates/geometry/STAGGER.md) |
| `problems/rectangle-upper-bounds/` | Unit squares in a rectangle just below integer size: at most AB − 5 for integers A, B ≥ 8, computer-assisted with two independent checkers |
| `problems/rectangle-closed-form/` | Unit squares in a rectangle with real sides: ν(a, b) ≤ ab − 2S(δ_a) − 2S(δ_b) + 4E for sides from about 7 on, extending the closed form; seams and lemmas R1, R2 checked by two independent checkers (release `rectangle-closed-form-v1`) |
| `problems/closed-form/` | A closed-form lower bound a(N) on s(N) for every non-square N ≥ 49, certified on 34 intervals (release `closed-form-v1`) |
| `problems/cubes-in-cube/` | Unit cubes in a cube: s₃(9) = s₃(10) = 2 + 1/√2, by an 8-point lemma, and s₃(25) = s₃(26) = 3, by a closed counting measure (`closed-measure/`); each checked by two independent interval branch-and-bound checkers |
| `problems/cubes-n-dim/` | Two unit cubes in a cube: s₄(2) = 2 by hand near the axes and two interval branch-and-bound checkers (release `cubes-n-dim-v1`); in `spectral/`, s_n(2) = 2 for n = 3, 4, 5 by a spectral bound and short exact rational certificates, and for n = 6 in `spectral/n6/` (release `cubes-n-dim-v2`) |
| `checks/valid7/` | An independent exact check of Valid7 (evand/square-packing) |
| `tools/` | Solvers, verifiers and transfer tools (each tool folder has its own CI) |
| `lean/n11-optimality/` | Lean 4 formalization toward s(11) |
| `lean/triangle/` | Lean 4 proofs for the triangle results |
| `lean/rectangle-k2m4/` | Lean 4: Theorem 1 of `problems/rectangle-upper-bounds/` (at most AB − 5 for A, B ≥ 8), conditional on ValidTilt9; extends Evan Daniel's Lean proof (MIT), whose files are reused unchanged |
| `lean/closed-form-layer-a/` | Lean 4, layer A of `problems/closed-form/`: the bound follows from the local covers of the 34 intervals (conditional; the leaf check of the records, layer B, is not done) |
| `lean/valid7/` | Lean 4 kernel check of Valid7, version 2: s(k² − 3) = k for every k ≥ 6 (release `valid7-lean-v2`; version 1 is evand/square-packing PR #6) |

## Certificates in git and releases

The repository contains proof notes, checker code, metadata and check records. Some certificates also
need data from a release (weights, covers, trees or bundles). If `assets` is empty, use the files in git
and run `check` in `check_cwd` directly. A certificate with a release looks like this.

```json
{"id": "domino-v1:certificates/n4",
 "claim": "s(4) = v4, where v4 ≈ 1.93028330671426938847 is the largest real root of 5x³ + 8x² − 32x − 4.",
 "release_tag": "domino-v1",
 "assets": [{"asset": "certificates__n4.tar.gz", "size": 1630, "sha256": "eba36dac…"}],
 "unpack": "tar xzf certificates__n4.tar.gz -C problems/domino",
 "check": "python checker/check.py certificates/n4/n4_cert.json --n 4 --max-depth 30 --jobs 4 ...",
 "check_cwd": "problems/domino",
 "documents": ["problems/domino/certificates/n4/PROOF.md"]}
```

For release data, download the assets from `release_tag` and compare each SHA-256 with `ASSET.json`
or the release’s `SHA256SUMS`. Run `unpack` from the repository root to put the files back next to the
documents, then run `check` in `check_cwd`. Assets larger than 1.9 GiB are split into `.partNNN`
files. The `unpack` command joins them. `INDEX.json` lists each certificate’s claim and check command.

## Moved from

| Old repository | New place |
|---|---|
| wand125/square-packing-bounds | `problems/square-lower-bounds/` (certificates in release `square-lower-bounds-v1`) |
| wand125/square-packing-tools | `tools/` |
| wand125/n17-certificates | `problems/n17/b2-classes-20261005/` |
| wand125/n17-bb-verifier | `tools/n17_bb_verifier/` (a later version of the same verifier) |
| wand125/squares-in-triangle | `problems/triangle/`, `lean/triangle/` |
| wand125/squares-in-domino | `problems/domino/` |
| wand125/squares-in-hexagon | `problems/hexagon/` |
| wand125/valid7-independent-check | `checks/valid7/` |
| wand125/n11-optimality-lean | `lean/n11-optimality/` |
| wand125/square-packing-density-bounds | `problems/square-lower-bounds/history/density-bounds/` |

Each old repository keeps its full history and releases and has a `MOVED.json` mapping every old path to its new
path or release asset (with SHA-256); all except n11-optimality-lean are archived (read-only). Links to old
commits, files and release downloads keep working.

The n = 17 certificate data are not in a release. `problems/n17/manifest.json` records, for each class, the
claim, node count, SHA-256, verifier receipts and the tools that made it: certificate data are available on
request; they can be regenerated deterministically with the recorded tools and inputs and checked against the
SHA-256 listed there. The two classes already published (C1, C2) stay in the original release of
wand125/n17-certificates.

## Licenses

Each folder carries the license of its origin (`LICENSE`, and `UPSTREAM-LICENSE.txt` or
`THIRD_PARTY_NOTICES.md` where code from other authors is included). See `LICENSE.md`.

## Credits

Hiroaki Hosono (GitHub: wand125). Code and formats from other authors are credited in the folders that use them,
in particular Evan Daniel (evand/square-packing), tokoharu, and jlevy/squares.
