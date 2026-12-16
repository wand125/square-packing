# Replaying the four-section proof

[Overview](README.md) · [日本語](REPLAY.ja.md) · [Exact final statements](Kit/audit/CheckFinal.lean)

If you received a ZIP, first compare its SHA-256 with a digest from a trusted distribution channel. File lists inside an archive cannot establish its origin.

Run these commands from the directory containing this file. Keep all output outside this directory. A release manifest checks for extra files as well as missing ones. Use a new directory for each independent build.

## 1. Check the package without Lean

Use macOS or Linux with Python 3.10 or later and its standard library for all seven commands below. The first check uses no platform-specific locking. The next two load `fcntl`, a Unix module. Use `-IB` for isolated mode with bytecode writes disabled. Leave assertions enabled.

~~~sh
python3 -IB check.py
python3 -IB Kit/verify.py --static
python3 -IB Kit/qa.py
python3 -IB Kit/sections.py
python3 -IB examples/sections.py
python3 -IB examples/priority.py
python3 -IB examples/windows.py
~~~

The first command checks [the release](SHA256SUMS) and the [proof kit](Kit/SHA256SUMS). It pins all [121 proof and audit inputs](evidence/inputs.tsv), each direct import, the dependency closure of `TriFinal`, the block boundaries and the published digest of the object hashes. The remaining commands check the kit by itself, test the checker's response to damaged examples and verify polynomial identities and interval estimates. [A window check](examples/windows.py) compares the eleven Section 5 rows in the English and Japanese texts, the worked example and the two Lean source tables. The [priority example](examples/priority.py) uses rational intervals to check the eight symmetries and the actual P1 end windows of [§11](PROOF.md#priority).

### Optional independent arithmetic

~~~sh
python3 -IB Kit/integers.py --trace
for part in 0 1 2 3 4 5
do
    python3 -IB Kit/integers.py --part "$part" || exit 1
    python3 -IB Kit/products.py --part "$part" || exit 1
done
~~~

[integers.py](Kit/integers.py) reads packed literals in the Lean sources. The trace pass checks the 3,662 candidates, the 28,242 updates, the intermediate boards and the coverage of 2,964,217 eligible pairs. Six further passes divide 157 blocks at indices 0, 25, 50, 75, 100, 125 and 157. Together they test 388,359 groups in 16 directions apiece. [products.py](Kit/products.py) checks the shortcut product comparisons and the fallback cuts in those same directions. Compare with the [ledger](Kit/ledger.json) and the [direction totals](Kit/directions.tsv). All commands so far are offline. The Lean proof takes no assumptions from Python or these tables.

## 2. Prepare a trusted dependency environment

The full replay uses macOS or Linux, Git, Python and an exact Lean installation. Use a local drive with hard links and advisory locks. Keep at least 20 GiB free on the work volume during replay, in addition to space for dependencies.

- [Lean 4.29.0-rc8](Kit/env/lean-toolchain), commit `513160ea59dfd60defec325636bbc5215a8a6e7e`. Its prefix must contain `bin/lean` and `lib/lean/LeanChecker.olean`.
- Mathlib at `698d2b68b870f1712040ab0c233d34372d4b56df`. All nine Git checkouts follow the [lockfile](Kit/env/lake-manifest.json). The packages directory contains `mathlib` and its eight siblings. Required objects belong in `.lake/build/lib/lean` within the checkouts.

You may use an existing environment with these versions. Alternatively, prepare a fresh copy of [the dependency project](Kit/env/) outside the release. The following example assumes a shell with the Lean toolchain manager and a working Mathlib cache. It may download dependencies. Keep the lockfile unchanged. If no cache is available, build the pinned dependencies in this separate project before proceeding.

~~~sh
mkdir ../p1-deps
cp Kit/env/lean-toolchain Kit/env/lakefile.toml Kit/env/lake-manifest.json ../p1-deps/
(cd ../p1-deps && lake exe cache get)
cmp Kit/env/lake-manifest.json ../p1-deps/lake-manifest.json
TOOLCHAIN=$(cd ../p1-deps && lean --print-prefix)
PACKAGES=$(cd ../p1-deps/.lake/packages && pwd)
~~~

The next commands use already prepared dependencies. `TOOLCHAIN` and `PACKAGES` are absolute directory names. With an existing environment set them to the corresponding paths instead. The offline driver checks the compiler version and commit, checks the Git revisions and fingerprints the executable and installed library files. A Git commit alone cannot authenticate precompiled libraries. Use trusted, unmodified dependencies.

## 3. Build, replay, audit

~~~sh
mkdir -p ../p1-locks
LOCKDIR=$(cd ../p1-locks && pwd)
WORK=../p1-build
verify_four_sections() {
    python3 -IB Kit/verify.py --run --sysroot "$TOOLCHAIN" --packages "$PACKAGES" \
      --work "$WORK" --locks "$LOCKDIR" --seats 1 --timeout 340 "$@"
}
verify_four_sections
python3 -IB Kit/verify.py --receipt --work "$WORK"
~~~

A successful full run ends with `status` equal to `all-records`, `count` and `total` equal to 114, `axioms_checked` equal to 32 and the five public names in `claims`. [verify.py](Kit/verify.py) runs a low-priority, one-thread process per step. When several jobs share a host, use the same lock directory to coordinate them. The example uses one seat. The driver also checks disk space and load. Set `--timeout` for each process, not for the whole build. A slower system may need more than 340 seconds per process. The supported range is 1–600 seconds.

For a first test, use `verify_four_sections --target TriNat` after defining the function. Other useful targets are `TriGate58P0`, `Run0` and `TriResolved`. Each includes its prerequisites. Run `verify_four_sections` with no arguments for the complete proof. If interrupted, rerun the same command with the same directories. Reuse requires valid records for the same sources, dependencies and environment. A changed or damaged work directory can be left intact while you restart in another empty directory. Only a complete run counts as a proof check.

The [ordered module list](Kit/ORDER.tsv) is the build plan. Each module is compiled with `-j1`. A new Lean process then reads `import LeanChecker` and an invocation of `replayFromImports` for that module. Seven modules have an additional audit input. Those inputs check 21 types and ask for the axioms of 32 declarations. [CheckFinal.lean](Kit/audit/CheckFinal.lean) states the five final contracts from [TriFinal](Kit/src/TriFinal.lean) with the localization hypothesis discharged. The permitted axiom set is `propext`, `Classical.choice` and `Quot.sound`. The `--receipt` command checks the reader’s saved records and objects without starting a new proof.

## 4. What was reproduced

The first check established the full dependency closure on the final inputs. The second used the same inputs extracted from the archived first check in a new work directory. No proof objects were copied into that directory. The two builds used the same dependency environment. Their corresponding 114 objects had equal SHA-256 digests. Both replayed all modules and passed every audit. Both reported a harmless `ring_nf` tactic suggestion in `BridgeSymm`. The sums of accepted compilation, replay and audit times were about 3 hours 20 minutes in each build. Scheduling and setup are outside these totals.

- [builds.tsv](evidence/builds.tsv) records each source digest, local parents, optional audit digest and the two pairs of digests for objects and text output. The pass fields are common to both builds. A dash denotes an absent audit. The output hash covers the process output strings for the module’s compilation, replay and applicable audit. It excludes timestamps and elapsed times.
- [axioms.tsv](evidence/axioms.tsv) records the equal answers, ordered by module and query. The original comparison also found the same compiler, replay and audit output in both checks.
- The public package preserves the Lean bytes of both runs. It omits raw logs, local environment records and binaries. The public Python driver exposes the ordinary Git-based dependency check and has a new manifest. The checks of the release packaging were static. The two full proof checks concerned the identical Lean inputs.
- The recorded digests compare these two executions. Alternative dependency builds can produce different object bytes. For another computer, the mathematical test is successful compilation, replay and audit of all inputs.

To reproduce the source ZIP, use `python3 -IB check.py --zip ../n11-four-sections.zip` with a new output path. The archive stores files in sorted order with fixed metadata and no compression. The archived root is `n11-four-sections/`.
