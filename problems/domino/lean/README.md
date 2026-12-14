# Exact square packings in rectangles and dominoes

The four Lean proofs below check lower bounds and matching constructions for
closed squares with arbitrary rotations. Their interiors must be disjoint.
Boundary contacts are allowed. The container is the closed rectangle
$[0,W] \times [0,H]$. In a domino, $W=2H$.

For a square of side $a>0$, the least short side of a domino holding nine
squares is **$a(2+\sqrt{2}/3)$**. For ten squares it is **$5a/2$**.
These two statements have no preliminary restriction on the short side.
The table links the precise Lean statements to their proof files.

| Directory | Main results | Modules | Explicit theorems and lemmas |
|---|---|---:|---:|
| [width](width/) | [Nine squares](width/DomFinal.lean), [ten squares](width/DomResult.lean) and [the least width for every positive count](width/DomAll.lean) | 58 | 269 |
| [equality](equality/) | [All optimal configurations at the specified heights](equality/EqClass.lean) and [centers for nine squares](equality/EqCoordinates.lean) | 67 | 299 |
| [four](four/) | [Four unit squares in a domino](four/D4Final.lean) | 10 | 120 |
| [stagger](stagger/) | [A bound for rectangular grids](stagger/MeshCount.lean), [sharp widths](stagger/MeshExact.lean) and [25 exact domino values](stagger/MeshSummary.lean) | 14 | 77 |

The ten-square case occurs in both `width` and `stagger`. Together the
four proofs cover 27 distinct domino values. Counts in the table are per
build. The two larger proofs share module names and use different
coefficients. Each runs in its own directory with its own import path.

## Run the verification

Use a POSIX system with Git, Python 3.10 or later and Lean 4 with Lake.
The verifier uses only the Python standard library. The pinned versions are

- [Lean 4.29.0-rc8](lean-toolchain), commit `513160ea59dfd60defec325636bbc5215a8a6e7e`
- [Mathlib and its dependencies](lake-manifest.json), Mathlib commit
  `698d2b68b870f1712040ab0c233d34372d4b56df`

From the repository root, with [Elan](https://github.com/leanprover/elan) on
the path, prepare the toolchain and dependency cache. This step uses the
network on a new machine. The manifest pins all nine Git revisions.

```sh
cd problems/domino/lean
elan toolchain install leanprover/lean4:v4.29.0-rc8
lake exe cache get
```

In the same directory run the offline check.

```sh
python3 -IB verify.py
```

It builds all four in sequence. Require exit status zero and the final line
`VERIFIED width equality four stagger`. The Lake configuration supplies
dependencies. The verifier compiles and checks the local proofs directly.
It creates a fresh temporary build for each proof and discards it afterwards.
No generated proof, release asset, private cache or precomputed certificate is
required.

For a single proof, choose one of the following commands.

```sh
python3 -IB verify.py width
python3 -IB verify.py equality
python3 -IB verify.py four
python3 -IB verify.py stagger
```

A single-proof run ends with `VERIFIED` followed by its directory name.
For CI, prepare the pinned dependencies first. Cache the dependency directory
with a key that includes the operating system, architecture, toolchain and
manifest. Each proof can then run as a separate job. Retain the original LF
line endings. An existing cache can be selected with `--packages` pointing
to the directory containing the nine Git checkouts, usually `.lake/packages`.
The verifier checks their HEAD revisions. With `--lean`, supply the pinned
toolchain's actual `bin/lean`. By default the verifier obtains its path from
`lean --print-prefix` in this directory.

Each Lean process uses one thread. The default per-process timeout is 55
seconds. A timed-out group is retried in smaller groups. A timeout on an
individual check is inconclusive. On a slower machine set, for example,
`--timeout 300`. No lock setup is needed. Shared hosts can opt into the
two-slot limit via `--locks` pointing to a directory containing the files
`lock0` and `lock1`. The optional environment variables `DOMINO_PACKAGES`
and `DOMINO_LOCKS` supply the corresponding defaults.

## What is checked

1. [verify.py](verify.py) compares the source tree with [SHA256SUMS](SHA256SUMS),
   checks the upstream Git blobs used for four squares and traverses the local
   imports from each selected root. It checks the pinned compiler and the
   package revisions. The compiler and prebuilt dependency libraries are
   trusted inputs. The checksums detect changes relative to the selected
   repository revision.
2. Each local module is compiled from source. The driver runs `#check` and
   `#print axioms` for each explicit theorem or lemma, including private ones.
   It rejects warnings and allows only `propext`, `Classical.choice` and
   `Quot.sound`. LeanChecker replays every local proof module.
3. For the primary statements the full text of `#check` and `#print axioms`
   must match the checked-in files byte for byte. Further Lean files restate
   the geometry and check that the theorems prove the indicated formulas.
4. [TraceProof.lean](TraceProof.lean) is a separate diagnostic. It follows
   constants through declaration types and bodies and checks the visited set
   and axioms against Lean's collector. It checks six minima in `width`, three
   classification results in `equality`, the cubic result in `four`, and the
   width and domino results in `stagger`. The proofs do not import this tool.

| Proof | Primary statements | Axioms | Independent statements |
|---|---|---|---|
| Width | [12 statements](width/expected/statement.txt) | [Output](width/expected/axioms.txt) | [Coordinates and six minima](width/checks/ExactType.lean) |
| Equality | [3 statements](equality/expected/statement.txt) | [Output](equality/expected/axioms.txt) | [Closed sets and permutations](equality/checks/ShapeType.lean), [widths in this version](equality/checks/ExactType.lean) |
| Four | [4 statements](four/expected/statement.txt) | [Output](four/expected/axioms.txt) | [Coordinates and cubic](four/checks/ExactType.lean) |
| Staggered grid | [4 statements](stagger/expected/statement.txt) | [Output](stagger/expected/axioms.txt) | [Capacity and the 25 cases](stagger/checks/ExactType.lean) |

The static option `python3 -IB verify.py --inputs-only` checks files and
imports without running Lean. It cannot produce a verification verdict.

## Scope of the proofs

### Width

Write $z=H/a$. For $2\le z\le 4-\sqrt{2}$, `Domino.all_minimum`
gives the following least $W/a$. The theorem `Domino.all_iff` states
feasibility at every width.

| Number of squares | Least normalized width |
|---|---|
| $1$ | $1$ |
| $3$ | $2$ |
| $2m$ with $m\ge1$ | $m$ |
| $2m+1$ with $m\ge2$ | $\min(m+1,m+2+\sqrt{2}-z)$ |

For the domino, `Domino.free_iff` and `Domino.free_minimum` give the
nine-square result. `Domino.ten_free_iff` and `Domino.ten_free_minimum`
give the ten-square result. See the [geometric proof](../certificates/geometry/PROOF.md).

### Equality

For $m\ge2$ and $1+\sqrt{2}<z\le 5\sqrt{2}/2-1$,
`Domino.Equal.classification_iff` characterizes the optimal arrangements of
$2m+1$ squares up to relabelling, as equalities of closed sets. Write
$g=2+\sqrt{2}-z$. In units of the tile side, the tilted square has center
$(k+g/2,z/2)$ and angle $45^\circ$ for an integer $1\le k<m$. The other
squares form two rows of $m$ axis-parallel squares. In each column adjacent
to the gap, the squares touch the bottom and top walls. Elsewhere the two
nonnegative vertical offsets in a column may sum to at most $z-2$.
`Domino.Equal.nine_iff` specializes this equivalence to nine squares.

The Lean classification stops at $5\sqrt{2}/2-1$. Between this endpoint
and $4-\sqrt{2}$ the classification is in the written proof only. The
minimum-width theorem in `width` includes the entire larger interval.

### Four and the staggered grid

For four unit squares `DominoFour.dn4` identifies the least domino height
with the largest real root of $5v^3+8v^2-32v-4=0$. The theorem includes
the strict rational bounds $1.930283306714<v<1.930283306715$.
See [four squares](../certificates/geometry/FOUR.md).

The grid proof includes `Stagger.grid_bound`, `Stagger.width_least` and
`Stagger.all_cases`. The latter proves a least domino height of $am/2$
for precisely the inputs listed in the hypothesis
[`Stagger.Cases`](stagger/MeshSummary.lean). This list gives sufficient
instances and makes no completeness claim about sharp values of that form.
See [the staggered grid](../certificates/geometry/STAGGER.md).

## Sources and license

The [references](../certificates/geometry/REFERENCES.md) discuss the earlier
constructions, chord bounds and separating-line argument. We make no claim
of priority for earlier values or methods. The four-square result also has
an [earlier certificate](../certificates/n4/PROOF.md) using a different proof.

The code by wand125 is covered by the [project MIT license](../LICENSE).
The `Tn5` modules in the first two directories supply elementary square
geometry from the same project. The staggered-grid proof adapts portions
of the [triangle grid proof](../../triangle/certificates/series11-23/lean/).
Lean and Mathlib are external dependencies.

The [Sqpack sources](four/Sqpack/) are adapted from
[Evan Daniel's rectangle proof](https://github.com/evand/square-packing/tree/d9f827b14804c6d5a673d00d898c116389ceb789/lean/Sqpack)
under the [upstream MIT license](four/LICENSE-upstream), copyright 2026
Evan Daniel. The port uses explicit imports, changes `Set.mem_ofPred_eq`
to `Set.mem_setOf_eq`, and splits the original `Rect4` before the
constructions, with a heartbeat setting for the second part. The driver
reverses those edits and compares the six original files and the license
with the [recorded Git blob IDs](four/upstream.json). The local proof uses
`SquarePacking.rect4_lower` and `SquarePacking.rect4_friedman` together
with the half-angle substitution and the factorization in
[D4Root.lean](four/D4Root.lean).
