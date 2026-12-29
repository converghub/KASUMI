# KASUMI 研究論文と形式証明

三次元の固気液混相流を扱うための研究資料です。各稿は英語で執筆した査読前の研究原稿です。導出・実装・証明・執筆にAIを利用しました。証明した範囲、実験で観測した範囲、先行研究と照合中の主張を分けています。**世界初という優先権は確定していません。** 第15〜20稿では、実際の計算コードから読み戻した値も検査します。各証明の仮定と検査対象は論文ごとに示しています。

## 論文

はじめて読む場合は、日本語の案内ページ [output/guide/index.html](output/guide/index.html) をブラウザーで開いてください。左の一覧から1本を選ぶと、その問い、答え、日本語の説明を書き込んだ図、要点、あてはまる範囲が大きく出ます。「くわしい解説」では、数式を組んだ日本語の解説を読めます。KASUMI CAE では、左のメニューの「論文を読む」から同じページが開きます。

| 番号 | 研究上の問い | 原稿と証明 |
|---|---|---|
| 01 | 衝撃波加熱と誤差を同時に推定するとき、収支と実現可能性を保つために精度をどれだけ譲る必要があるか | [英語論文](output/pdf/pressure.pdf) · [編集用原稿](papers/pressure.typ) · [日本語要旨](records/pressure/README.md) · [圧力帯ごとの最良定数](proofs/formal/BoxUniversal.lean) · [六成分の定理](proofs/formal/BoxSix.lean) · [数値例を実行](records/ledger/README.md) |
| 02 | どの圧力測定を残せばよいか。5次と6次の境界と、実現できる報告に限るときの最適誤差を求める | [英語論文](output/pdf/condition.pdf) · [編集用原稿](papers/condition.typ) · [日本語要旨と実行例](records/condition/README.md) · [Lean の対応表](records/condition/claims.tsv) · [観測と両立する圧力列を要求する場合](records/centers/README.md) |
| 03 | 圧力計に許す誤差幅をどこまで広げられるか。任意次数のモニック多項式で最良となる範囲と境界を求める | [英語論文](output/pdf/finite-width.pdf) · [編集用原稿](papers/finite-width.typ) · [日本語要旨と実行例](records/finite-width/README.md) · [Lean の対応表](records/finite-width/claims.tsv) |
| 04 | 渦度が変わる衝撃波を二つの積分量で観測するとき、校正の不確かさで最小誤差がなぜ跳ぶか | [英語論文](output/pdf/interaction.pdf) · [編集用原稿](papers/interaction.typ) · [日本語要旨と実行例](records/interaction/README.md) · [Lean の対応表](records/interaction/claims.tsv) · [校正幅を動かす図](examples/interaction/cascade_interaction_demo.html) |
| 05 | 圧力計の読値が許す両端を使って、べき和の最悪誤差をどこまで下げられるか | [英語論文](output/pdf/endpoint-response.pdf) · [編集用原稿](papers/endpoint-response.typ) · [日本語要旨と実行例](records/endpoint-response/README.md) · [Lean の対応表](records/endpoint-response/claims.tsv) |
| 06 | 同じ観測・同じ正次数で、空間離散後のエネルギー増分の計算区間をどれだけ狭められるか | [英語論文](output/pdf/hybrid.pdf) · [編集用原稿](papers/hybrid.typ) · [日本語要旨と実行例](records/hybrid/README.md) · [Lean の対応表](records/hybrid/claims.tsv) |
| 07 | 三次のべき和を復元するとき、どの読取誤差幅でも最適な低次補正を選べるか | [英語論文](output/pdf/cubic-window.pdf) · [編集用原稿](papers/cubic-window.typ) · [日本語要旨と実行例](records/cubic-window/README.md) · [Lean の対応表](records/cubic-window/claims.tsv) |
| 08 | 圧力計と区画の対応を失ったとき、整合する圧力列すべてを元の順位条件いくつで保存できるか | [英語論文](output/pdf/raw-rank.pdf) · [編集用原稿](papers/raw-rank.typ) · [日本語要旨と実行例](records/raw-rank/README.md) · [Lean の対応表](records/raw-rank/claims.tsv) |
| 09 | 三つの圧力の和と二乗和が正確なら、中央値一つだけで三次モーメントの最小最大誤差に届くか | [英語論文](output/pdf/median.pdf) · [編集用原稿](papers/median.typ) · [日本語要旨と実行例](records/median/README.md) · [Lean の対応表](records/median/claims.tsv) |
| 10 | 三つの圧力読値または中央値だけから、六成分の保証に必要な計器精度を測定前に決められるか | [英語論文](output/pdf/median-heat.pdf) · [編集用原稿](papers/median-heat.typ) · [日本語要旨と実行例](records/median-heat/README.md) · [Lean の対応表](records/median-heat/claims.tsv) |
| 11 | 連続の式を満たす面流束から、保存された圧力仕事の誤差の向きまで判定できるか | [英語論文](output/pdf/pressure-correction.pdf) · [編集用原稿](papers/pressure-correction.typ) · [日本語要旨と実行例](records/pressure-correction/README.md) · [Lean の対応表](records/pressure-correction/claims.tsv) · [速度予測との連成](records/face-fusion/README.md) · [三次元格子の検算](examples/pressure-correction/README.md) |
| 12 | 対応の分からない圧力区間で、実現可能な積は何か所で途切れるか | [英語論文](output/pdf/window.pdf) · [編集用原稿](papers/window.typ) · [日本語要旨と実行例](records/window/README.md) · [Lean の対応表](records/window/claims.tsv) |
| 13 | 最初の N−1 個のべき和が正確なとき、どの順位の圧力を残せばあらゆる対称な判断ができるか | [英語論文](output/pdf/interior-rank.pdf) · [編集用原稿](papers/interior-rank.typ) · [日本語要旨と実行例](records/interior-rank/README.md) · [Lean の対応表](records/interior-rank/claims.tsv) |
| 14 | 正定値でも圧力補正が止まる条件と、共通のクリロフ解法 | [英語論文](output/pdf/scaled-pressure.pdf) · [編集用原稿](papers/scaled-pressure.typ) · [日本語要旨と実行例](records/scaled-pressure/README.md) · [Lean の対応表](records/scaled-pressure/claims.tsv) · [再現試験](examples/scaled-pressure/README.md) |
| 15 | 規則配置した27,648個の固定物体を、各点につき一つの候補だけで判定できるか | [英語論文](output/pdf/folded-wall.pdf) · [編集用原稿](papers/folded-wall.typ) · [日本語要旨と実行例](records/folded-wall/README.md) · [Lean の対応表](records/folded-wall/claims.tsv) |
| 16 | 固定壁のある格子で、保存後の速度と運動エネルギーの誤差を一緒に囲めるか | [英語論文](output/pdf/wall-ledger.pdf) · [編集用原稿](papers/wall-ledger.typ) · [日本語要旨と実行例](records/wall-ledger/README.md) · [Lean の対応表](records/wall-ledger/claims.tsv) · [検査器](examples/wall-ledger) |
| 17 | 気液の体積率の切り詰めで最大いくら水が失われるか。100万体と209万体で何を検査したか | [英語論文](output/pdf/many-body.pdf) · [編集用原稿](papers/many-body.typ) · [日本語要旨と実行例](records/many-body/README.md) · [Lean の対応表](records/many-body/claims.tsv) |
| 18 | 丸め後の力積をどの支持点で受け入れるか。共役勾配法の終了回数と速度誤差の上限はどう決まるか | [英語論文](output/pdf/marker-rule.pdf) · [編集用原稿](papers/marker-rule.typ) · [日本語要旨と実行例](records/marker-rule/README.md) · [Lean の対応表](records/marker-rule/claims.tsv) · [三次元有理数例](examples/marker-rule) |
| 19 | 流量誤差も残差の偏りも改善したのに、なぜ抗力の一項の最終丸めを失うか | [英語論文](output/pdf/force-write.pdf) · [編集用原稿](papers/force-write.typ) · [日本語要旨と実行例](records/force-write/README.md) · [Lean の対応表](records/force-write/claims.tsv) · [先行研究](records/force-write/prior-art.md) |
| 20 | 曲面格子の輸送速度を補正すると、反力と出口逆流量はどこまで変わるか | [英語論文](output/pdf/simplex.pdf) · [編集用原稿](papers/simplex.typ) · [日本語要旨と実行例](records/simplex/README.md) · [Lean の対応表](records/simplex/claims.tsv) · [逆流量の検算](../kasumi-cae/solvers/outlet_projection.py) |
| 21 | 三相の初期状態と全エネルギーを知っても摩擦熱が決まらないとき、速度差の測定でどこまで誤差を縮められるか | [英語論文](output/pdf/continuum.pdf) · [編集用原稿](papers/continuum.typ) · [日本語要旨と計算例](records/continuum/README.md) · [衝撃波を含む主定理](proofs/formal/BridgeMain.lean#L40) · [Lean の対応表](records/continuum/claims.tsv) |
| 22 | 摩擦熱の予測に必要な測定は何回か。観測が1回足りないとき、全予測時刻に共通する最悪の2解を構成する | [英語論文](output/pdf/thermal.pdf) · [編集用原稿](papers/thermal.typ) · [日本語要旨と検証手順](records/thermal/README.md) · [日英デモ](examples/thermal.html) · [Lean の対応表](records/thermal/claims.tsv) |
| 23 | 緩和率もモード数も不明なとき、どこまで先の摩擦熱を予測できるか | [英語論文](output/pdf/free.pdf) · [編集用原稿](papers/free.typ) · [日本語解説と計算例](records/free/README.md) · [65相のデモ](examples/free.html) · [観測値からの予測](examples/heat_interval.py) · [65相の反例](examples/late_pair.lean#L94) · [Lean の対応表](records/free/claims.tsv) |
| 24 | 5種類の積算熱と衝撃面の発熱率から渦度は決まるか。全相が熱交換する解と、温度計1点の最良誤差 | [英語論文](output/pdf/coupled.pdf) · [編集用原稿](papers/coupled.typ) · [日本語解説と実行例](records/coupled/README.md) · [日英デモ](examples/coupled.html) · [連成解の構成](proofs/formal/CoupledExchange.lean) · [8項の誤差保証](examples/coupled_certificate.lean) · [Lean の対応表](records/coupled/claims.tsv) |

## 証明を調べる

各原稿の末尾に主要定理とファイルの対応を記載しています。[形式化のソース](proofs/formal)を共通に使い、[記録](records)の単位ごとに `roots.txt` からローカル依存をたどります。Lean の環境は 4.19.0、mathlib は `c44e0c8ee63ca166450922a373c7409c5d26b00b` です。Python 3.10 以上、Git、Lean のツールチェインと Lake を使用します。

初回の依存取得にはネットワークが必要です。取得済みの同じリビジョンのプロジェクトを環境変数 `MATHLIB_PROJECT` に指定すれば、取得を省けます。

```sh
cd research
(cd proofs && lake update && lake exe cache get)
python3 verify.py pressure --list
python3 verify.py pressure
python3 verify.py ledger --keep
python3 -B check_records.py
python3 examples/check_ledger.py build/ledger-cases
```

`--keep` は再検査済みのコンパイル結果を数値例用に保持します。`check_records.py` は保存した証明ファイルの指紋と定理名を照合します。`python3 verify.py all` でこのディレクトリに収めた全形式化をまとめて再検査します。各回の詳細なログは `build/` 内の新しいディレクトリに保存されます。`--list` は検査対象とソース指紋の確認用です。`--record` はカーネル再検査との一致を確認した後に検査結果の要約を保存します。既存の検査記録と照合する際は、対象ファイルと監査プログラムから再計算した指紋を確認してください。

既定の検査はローカルのコンパイル結果を用いず、`--trust=0 -DwarningAsError=true` で作り直します。定理の依存公理には `propext`、`Classical.choice`、`Quot.sound` だけを認めます。明示的に命名した定理・補題の数と、コンパイラが生成したものを含むカーネル内の定理数は異なります。実行専用の宣言は再検査の対象外です。定理の省略、再検査と監査の件数不一致、ローカルで追加した公理があれば検査は失敗します。

検査済みの依存ファイルを使う場合は任意で `--reuse` を加えます。自分の環境で `--keep` を付けて正常終了した記録から、ソースとコンパイル結果の指紋が確認できるものだけを使います。全定理の公理検査と全モジュールのカーネル再検査は毎回行います。`audit.txt` 末尾に再利用数と検査プログラムの指紋を併記します。第三者から取得したビルドディレクトリでこのオプションを使わず、初回は通常の検査を実行してください。

### 全体を照合する

[全体の監査記録](records/all/audit.txt)では、`proofs/formal` の全 1,960 モジュールを対象に検査しました。検査済みの1,959モジュールのコンパイル結果を再利用し、残る1モジュールをビルドした上で、全体をカーネルで再検査しました。ソースで命名した定理・補題は 11,259 件、コンパイラ生成分を含めたカーネルの検査対象は 20,828 件です。同じ定理が複数のモジュールで生成された場合は、型と証明項などの一致を確かめ、重複する 130 件を除いています。第24稿では18モジュールに384件の命名済み定理・補題を追加し、依存先を含む42モジュールを別途クリーンビルドで検査しました。[8項の個別証明](records/coupled/README.md#機械検査と研究上の位置付け)は別集計です。各稿でファイルを共有するため、論文別の定理数の単純な合計とは異なります。

`check_records.py` は論文別の監査記録 28 組がカバーするファイルの和集合と全ソースが一致することを確認し、全体の指紋、明示した定理名の数、依存公理、監査とカーネルの件数を照合します。ファイルの照合だけでは証明を再実行しません。

```sh
cd research
python3 -B check_records.py
python3 -B -m unittest test_records
python3 -B verify.py all --keep
python3 -B verify.py all --reuse
```

最初の全体検査はローカルモジュールを作り直します。次の検査は検証済みのコンパイル結果を利用し、全件をもう一度カーネルで調べます。全体検査では 1 万件を超える名前を一度に扱うときのスタック不足を避けるため、検査中の Lean に限って `-s65536` を指定します。衝撃波の [別の検査](../kasumi-cae/docs/shock.md) はここでの集計に含みません。

## 原稿を組み直す

```sh
cd research
uv run --no-project --with typst==0.15.2 python typeset.py
```

出力は `output/pdf/` です。引数で `pressure` のように原稿の名前を指定できます。版面・数式・グラフはテキスト原稿に含めており、コンパイラの内蔵フォントだけを使います。原稿、図、実行時間、入力の解釈や先行研究の判断まで Lean の証明が検証するわけではありません。

### 日本語の案内ページを作り直す

```sh
cd research
uv run --no-project --python 3.12 --with pymupdf==2.3 --with markdown-it-py==4.4.0 \
  --with latex2mathml==3.81.1 --with budoux==0.11.0 python guide/build.py
```

要点の文章は [guide/papers.toml](guide/papers.toml)、図は `output/pdf/` の PDF、くわしい解説は `records/*/README.md` から取ります。どれかを直したら作り直してください。末尾に `--check` を付けると、書き込まずに、`output/guide/` が最新かどうかだけを調べます。読めない数式や切れたリンクがあると、エラーで止まります。
