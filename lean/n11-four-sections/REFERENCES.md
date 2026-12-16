# Sources and scope · 出典と帰属

[English guide](README.md) · [日本語の案内](README.ja.md)

## The result

**Construction.** Walter Trump found the arrangement in 1979. David Ellsworth later reconstructed it and gave exact formulas. See the [Squares Project exposition](https://squaremath.org/papers/n11-optimality-review.html) for the history and the distinction between the construction and a proof of optimality.

**Optimality.** Manasseh Ahmed’s [original argument A1](https://github.com/Queuingtheorydotcom/11SquaresOptimal/blob/f9e0de713a0949d1bc6a0fa6b59d96edf6c3d65c/PROOF.md) is the September 2026 proof. [Result T-060](https://squaremath.org/result/t-060.html) places it after earlier work by Joshua Levy and Marc Leonard Overbeck. The [exposition](https://squaremath.org/papers/n11-optimality-review.html) distinguishes the earlier contributions, including the local isolation method and the $31/8$ lower bound.

**Earlier Lean proof.** In the collaborative Lean development 11SquaresFormalized, [ElevenSquare.optimality](https://github.com/Queuingtheorydotcom/11SquaresFormalized/blob/cdc746ed907d258057c283aeb6d077cb2c27e349/ElevenSquare/Optimality.lean) states that eleven unit squares fit at the same minimum side length and cannot fit in a smaller box. [Its statement](https://github.com/Queuingtheorydotcom/11SquaresFormalized/blob/cdc746ed907d258057c283aeb6d077cb2c27e349/ElevenSquare/Foundations.lean#L13) does not classify the optimal layouts.

**Classification.** The Squares Project credits Joshua Levy with deriving the classification from Ahmed’s proof. [Result T-112](https://squaremath.org/result/t-112.html) explicitly gives both counts. Ignoring tile labels leaves eight optimal layouts in a fixed box. Identifying rotations and reflections of the box leaves one.

## Methods

**Point coverage.** Walter Stromquist, [“Packing 10 or 11 Unit Squares in a Square”](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r8/pdf/#page=2), *Electronic Journal of Combinatorics* 10 (2003), R8, §1, Lemmas 1–2, p. 2. Stromquist credits earlier lemmas to Erich Friedman. [Section 2](PROOF.md#opening) supplies the strict interior versions used here.

**Revision A2.** [“Eleven squares: owners, support chains, and angle penalties”](https://github.com/Queuingtheorydotcom/11SquaresOptimal/blob/4262f07c7723428c1725bb757ed06d0c4d28be1a/paper/eleven-squares-synthesis.tex), 8 October 2026, made public by Manasseh Ahmed. The author field is blank. The [accompanying source notes](https://github.com/Queuingtheorydotcom/11SquaresOptimal/blob/4262f07c7723428c1725bb757ed06d0c4d28be1a/paper/README.md) and the manuscript’s bibliography acknowledge anonymously contributed geometry and certificates. That contribution includes the global marking framework. The revision uses a twelve-point covering, changes to marks, analysis of assignments and estimates for independently rotated tiles. Its geometric reduction differs from A1. See [§10](PROOF.md#sources) for the scaling convention.

**This presentation.** P1 specifies twelve fixed marks, prioritizes their assignment and uses a finite proof of the necessary bounds. Four sections then control the five tilted tiles. The Lean inputs give an end-to-end proof with all arithmetic witnesses present in source form. The figures here are drawn from the formulas and tables in the manuscript. The bounds, attribution and scope of earlier results do not depend on an assertion of priority for this presentation.

## 日本語

**達成配置と最適性。** 1979年の配置は Walter Trump による。David Ellsworth が配置を復元し、厳密な式を与えた。[解説](https://squaremath.org/papers/n11-optimality-review.html)と[最適性の記録 T-060](https://squaremath.org/result/t-060.html)は、Joshua Levy と Marc Leonard Overbeck の先行研究を踏まえた Manasseh Ahmed の最適性証明を記録している。

**先行する Lean 版。** 共同開発の 11SquaresFormalized の定理 [ElevenSquare.optimality](https://github.com/Queuingtheorydotcom/11SquaresFormalized/blob/cdc746ed907d258057c283aeb6d077cb2c27e349/ElevenSquare/Optimality.lean) は、単位正方形11枚を同じ最小辺長で配置でき、それより小さい箱には入らないと述べる。[定理の結論](https://github.com/Queuingtheorydotcom/11SquaresFormalized/blob/cdc746ed907d258057c283aeb6d077cb2c27e349/ElevenSquare/Foundations.lean#L13)に等号配置の分類は含まれない。

**配置の分類。** [The Squares Project の記録 T-112](https://squaremath.org/result/t-112.html) は、Ahmed の証明から Joshua Levy が導いた系として、二つの数を既に明記している。駒の番号だけを忘れると固定した外枠で8通り、外枠の回転と鏡映も同じとみなすと1通りになる。

**方法の出典。** 長方形と三角形の頂点を使う補題は上記 Stromquist の第1節にあり、Erich Friedman への言及もある。必要な内部版を[本稿第2節](PROOF.ja.md#opening)に示す。2026年9月の初稿 A1 と、同年10月8日付で Ahmed が公開した改訂稿 A2 を区別する。改訂稿の著者欄は空欄である。十二点を使う全体構成を含む匿名提供の寄与について、上記の改訂稿の出典欄と参考文献を参照。動く印や担当の分析、駒の独立な回転を許す評価が既にある。辺長の正規化については[第10節](PROOF.ja.md#sources)を参照。

**この資料。** 固定した十二点への担当の優先順位から有限の絞り込みを行い、斜めの5枚を四断面で比較する。Lean の証明本体は数値を含めて同梱した。図は本文の式と表に基づいて描いた。

## Reused software · 再利用したソフトウェア

Parts of the coordinate model and separation arguments, including [Tn5Width](Kit/src/Tn5Width.lean) and [WallModel](Kit/src/WallModel.lean), incorporate material from the earlier *Steps* Lean development. Its [MIT copyright and permission notice](UPSTREAM-LICENSE.txt) is retained for those parts. This notice does not set the license of the new material. The external [Lean and Mathlib dependencies](Kit/env/) are identified by version and are distributed separately.

座標モデルや分離の議論の一部は先行する *Steps* の Lean ソースを引き継いだ。その部分について[元の MIT 許諾表示](UPSTREAM-LICENSE.txt)を保持した。この表示は新規部分へのライセンス指定を兼ねない。Lean と Mathlib などの外部依存物は版を指定し、別途用意する。
