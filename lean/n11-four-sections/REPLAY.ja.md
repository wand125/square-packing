# 四断面版の再検査

[概要](README.ja.md) · [English](REPLAY.md) · [最終の型](Kit/audit/CheckFinal.lean)

ZIP で受け取った場合は、先に信頼できる配布元の SHA-256 と照らし合わせる。書庫内の目録だけで発信元を確かめることはできない。

この文書のあるディレクトリで実行する。配布物の目録は追加ファイルも検出するので、出力は全て外部に置く。最初から作り直すときは新しい作業先を使う。

## 1. Lean を使わない照合

以下の7コマンドは macOS または Linux で Python 3.10 以降の標準ライブラリを使う。最初の確認には OS 固有のロック機能は不要だが、続く2コマンドは Unix 用の `fcntl` を読み込む。利用するローカルモジュールを限定し、バイトコードを書き込まないために `-IB` を指定する。アサーションを有効にしたまま実行する。

~~~sh
python3 -IB check.py
python3 -IB Kit/verify.py --static
python3 -IB Kit/qa.py
python3 -IB Kit/sections.py
python3 -IB examples/sections.py
python3 -IB examples/priority.py
python3 -IB examples/windows.py
~~~

先頭のコマンドは[配布物全体](SHA256SUMS)と[証明キット](Kit/SHA256SUMS)の目録を調べる。[本体と監査の121入力](evidence/inputs.tsv)、直接の依存、`TriFinal` からたどれる全モジュール、処理単位の境界と2回の生成物ハッシュを照合する。続くコマンドはキット単体の点検、破損例の拒否、多項式の恒等式や区間評価を検算する。[終端の照合](examples/windows.py)は、第5節の全11行を日英の原稿、具体例と2個の Lean の表で比較する。[第11節の具体例](PROOF.ja.md#priority)に対する[補助検査](examples/priority.py)は、8対称と P1 の終端の範囲を有理数の区間で調べる。

### 数値を別計算する場合

~~~sh
python3 -IB Kit/integers.py --trace
for part in 0 1 2 3 4 5
do
    python3 -IB Kit/integers.py --part "$part" || exit 1
    python3 -IB Kit/products.py --part "$part" || exit 1
done
~~~

[integers.py](Kit/integers.py) は Lean ソースの整数列を読む。最初の走査では3,662候補、28,242更新、途中の状態、両立する2,964,217対の被覆を確かめる。続く6回は157区間を0、25、50、75、100、125、157で区切り、全388,359群の各16方向を調べる。[products.py](Kit/products.py) は同じ方向について、積による判定と、必要な場合の切断を検算する。[数値台帳](Kit/ledger.json)と[方向の集計](Kit/directions.tsv)も参照。ここまで全てオフラインで実行できる。Lean は Python の計算結果やこれらの表を仮定に用いない。

## 2. 依存ライブラリを準備する

本検査には macOS または Linux、Git、Python、指定版の Lean を用いる。作業先はハードリンクとファイルロックを使えるローカルディスクを選ぶ。依存物のほかに、検査中も作業先に20 GiB 以上の空き容量を確保する。

- [Lean 4.29.0-rc8](Kit/env/lean-toolchain) のコミットは `513160ea59dfd60defec325636bbc5215a8a6e7e`。`bin/lean` と `lib/lean/LeanChecker.olean` を含む親ディレクトリを使う。
- Mathlib のコミットは `698d2b68b870f1712040ab0c233d34372d4b56df`。関連8個を含めた9リポジトリの版は[依存物の目録](Kit/env/lake-manifest.json)に従う。`mathlib` などの親をパッケージのディレクトリとする。各リポジトリの `.lake/build/lib/lean` に必要な生成物を用意する。

既に同じ環境があればそれを使える。新規に準備するときは[依存プロジェクト](Kit/env/)を配布物の外に複製する。次は Lean のツールチェーン管理機能と Mathlib キャッシュが使える場合の例である。依存物の取得にはネットワークが必要になる場合がある。版の指定は変えない。キャッシュを利用できないときは、この別プロジェクトで依存物を構築してから先へ進む。

~~~sh
mkdir ../p1-deps
cp Kit/env/lean-toolchain Kit/env/lakefile.toml Kit/env/lake-manifest.json ../p1-deps/
(cd ../p1-deps && lake exe cache get)
cmp Kit/env/lake-manifest.json ../p1-deps/lake-manifest.json
TOOLCHAIN=$(cd ../p1-deps && lean --print-prefix)
PACKAGES=$(cd ../p1-deps/.lake/packages && pwd)
~~~

ここからは準備済みの依存物を使う。既存の環境を使うときは `TOOLCHAIN` と `PACKAGES` に該当する絶対パスを指定する。検査器はコンパイラの版とコミット、依存物の Git リビジョンを確認し、実行ファイルとライブラリのハッシュを計算する。Git の版だけではビルド済みファイルの由来を確かめられないため、信頼できる変更のない環境を使う。

## 3. 構築・再生・監査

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

全件成功したときは末尾の `status` が `all-records`、`count` と `total` が114、`axioms_checked` が32となり、`claims` に最終5命題が並ぶ。[検査器](Kit/verify.py)は各工程を低優先度の1スレッドで実行する。例では1席を使う。同じ計算機で枠を共用するときは同じロック用ディレクトリを使う。空き容量と負荷も確認する。`--timeout` は1プロセスごとの秒数で、指定範囲は1〜600。機械によっては340秒を超えることがある。

部分確認では関数を定義したあと `verify_four_sections --target TriNat` を実行できる。ほかに `TriGate58P0`、`Run0`、`TriResolved` も指定でき、必要な依存先を先に構築する。全件は引数のない `verify_four_sections` で実行する。中断後は同じ作業先とコマンドで再開できる。再利用には同じ入力・依存・環境の有効な記録が必要となる。入力を変えた場合や記録が壊れた場合、以前の作業先を残したまま別の空の場所で始められる。部分的に終えた状態は全体の検証に数えない。

[依存順](Kit/ORDER.tsv)に沿い、各モジュールを `-j1` でコンパイルする。別の Lean プロセスに `import LeanChecker` とそのモジュールの `replayFromImports` を渡す。7本の追加監査で21件の型と32件の依存公理を確認する。[CheckFinal.lean](Kit/audit/CheckFinal.lean) が照らすのは、局所化の仮定を解消した [TriFinal](Kit/src/TriFinal.lean) の5命題である。許す公理は `propext`、`Classical.choice`、`Quot.sound` の3個。`--receipt` は手元の記録と生成物を読み直し、新しい証明の実行は行わない。

## 4. 再現できた範囲

初回は確定した証明の入力とその全依存を検査した。追試は初回の書庫から入力を取り出して空の作業先に置き、証明本体の生成物を持ち込まずに構築した。依存環境は同じである。114本全てで双方の生成物の SHA-256 が一致し、両回とも全モジュールの再生と監査が通った。いずれも `BridgeSymm` に `ring_nf` の使用提案が1件あった。成功したコンパイル・再生・監査の処理時間を足すと、両回とも約3時間20分である。準備や待ち時間は含まない。

- [builds.tsv](evidence/builds.tsv) には、入力と監査のハッシュ、直接依存する自作モジュール、各回の生成物と出力テキストのハッシュを載せた。合格の表示は2回に共通である。横線は当該監査なしを表す。テキストのハッシュにはコンパイルと再生、該当すれば監査の出力を用いた。日時と所要時間は含めない。
- [axioms.tsv](evidence/axioms.tsv) には両回で一致した公理の回答を、モジュール順・照会順に記した。元の記録でコンパイル、再生、監査の出力も両回で照合した。
- 配布物に含む Lean ファイルは両回の実入力とバイト単位で同じである。生ログ、固有の環境記録、バイナリは省いた。配布用 Python 検査器は Git の版を調べる通常の手順を残し、目録を作り直した。配布用の体裁は静的に点検した。2回の全件検証は同じ Lean 入力に対するものである。
- 生成物のハッシュ一致はこの2回の間で確かめた。依存物のビルドの違いで生成物のバイト列は変わり得る。他の環境での再検証では、全入力のコンパイル・再生・監査の成否を確認する。

配布用ソース ZIP の再作成は出力先を新しくし、`python3 -IB check.py --zip ../n11-four-sections.zip` を使う。固定した書庫情報とファイル順を使い、無圧縮で格納する。書庫内の最上位は `n11-four-sections/` である。
