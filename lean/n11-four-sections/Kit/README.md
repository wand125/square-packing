# P1 Clip r9 · proof inputs

The root [reader’s guide](../README.md) links the proof and the [replay instructions](../REPLAY.md). For a source-only check in this directory, run `python3 -IB verify.py --static`. For a comparison with both previous builds, run `python3 -IB check.py` from the parent directory. Keep build outputs outside the package.

- [Dependency order](ORDER.tsv) covers all 114 modules in [src](src/).
- [CheckFinal.lean](audit/CheckFinal.lean) states the five final contracts. [audit](audit/) contains seven inputs.
- [The ledger](ledger.json) links integer checks to the [work units](workload.tsv) and [projection counts](directions.tsv).
- [The manifest](SHA256SUMS) covers every other file in this directory.

[日本語の案内](../README.ja.md)と[再現手順](../REPLAY.ja.md)も利用できます。本体と照合用の Lean ソースは、2回の検証で同一のものを使用しました。[数値台帳](ledger.json)は補助検査に使います。Lean の証明はこの台帳を読み込みません。
