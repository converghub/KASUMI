# 11　圧力補正を再現する

[英語論文](../../output/pdf/pressure-correction.pdf) · [日本語要旨](../../records/pressure-correction/README.md) · [予測段の補足](../../records/face-fusion/README.md) · [Lean の入出力](../pressure-correction.lean) · [6 問の例](demo.txt)

**保存済みの表は Python の標準ライブラリだけで検査できます。** 任意の有限グラフについて貯留を変えたときの最大仕事誤差を判定するには Lean を使います。三次元格子で圧力を計算して一時点の誤差上限を得るには、別の C++・Python 実装を使います。二つの計算は、対象も演算方式も異なります。

以下はリポジトリの `research` ディレクトリで実行します。シェルは macOS の zsh または bash を想定しています。`x` と `out` を同じシェルで使います。`out` は実行ごとの新しい出力先です。Lean の試験と有理数の計算は `build/pressure-correction/` 配下の同名の試験結果を更新します。

## 表と反例を調べる

```sh
x=examples/pressure-correction
out=$(mktemp -d)
python3 -B "$x"/check.py
python3 -B "$x"/check_predictor.py --test
python3 -B "$x"/check_projection.py > "$out"/projection.csv
python3 -B "$x"/check.py --projection "$out"/projection.csv
```

- `check.py` は、記録した数値・順序・符号区間・反復上限・不合格例・手法どうしの入力の一致を検査して、合計時間、比の中央値、上限などを再集計します。既定では新しい圧力場を計算しません。
- `check_predictor.py` は、[速度予測と圧力を途中停止した場合](../../records/face-fusion/README.md)の上限を有理数で検査します。`predictor.json` が最小例です。
- `check_projection.py` は、第 12 節の二次元ベクトルの反例と三次元 5 格子の有理数による直接消去を実行します。320 列全てで左から射影した等式を確認します。射影を省いた等式は 192 列で破れます。35 個の試行場のうち 21 個では最終射影を落とすと残差が違います。FFT も C++ も使いません。

## 有理数のしきい値と比べる

[共通の環境設定](../../README.md)に従い Lean 4.19.0 と固定した mathlib を用意します。初回の依存取得にはネットワークが必要です。既に同じ版があれば `MATHLIB_PROJECT` にそのプロジェクトを指定して依存取得を省けます。`--keep` で監査済みのコンパイル結果を残します。

```sh
(cd proofs && lake update && lake exe cache get)
python3 -B verify.py pressure-correction --keep
python3 -B verify.py face-fusion
python3 -B check_records.py
python3 -B run.py pressure-correction < "$x"/demo.txt
```

### 入力は一問一行

```text
id n m threshold   (s0 s1 p) × n   (src dst w u f) × m
```

- 空白かタブで区切ります。かっこと `×` は記入しません。空行は読み飛ばします。識別名に空白と `@mode` は使わないでください。セル数 `n`、面数 `m` とセル番号は非負整数で、番号は 0 始まりです。
- `threshold` 以後の有理数には `0`、`-2`、`3/7` のように整数か正の分母の分数を使います。小数表記と先頭の `+` は使いません。
- セルの貯留は $s(t)=(1-t)s_0+ts_1$、$0\le t\le1$ です。両端点は非負です。`p` は保存した圧力です。
- 面は `src` から `dst` に向けます。`w` は正の面重み、`u` は予測流束、`f` は保存した流束です。貯留以外は全区間で固定します。多重辺、自己ループ、孤立点、非連結な系も扱えます。

例えば、[冒頭の図](../../output/pdf/pressure-correction.pdf)は次の一行です。

```text
missed 2 1 0 0 2 -2/3 0 2 2/3 0 1 1 2 1/2
```

$F(0)=-1/8$、$F(1)=-1/72$ ですが、$F(1/2)=7/72$ です。区間全体の最大値はしきい値 0 を上回るので、結果は `gt` です。`lt` は下回る、`eq` は等しいことを意味します。`gt` は区間全体で正という意味ではありません。

### 探索と証拠の検査

```sh
{ printf '%s\n' '@mode --scheduled'; cat "$x"/demo.txt; } |
  python3 -B run.py pressure-correction
{ printf '%s\n' '@mode --scheduled-certificate'; cat "$x"/demo.txt; } |
  python3 -B run.py pressure-correction > "$out"/packets.txt
{ printf '%s\n' '@mode --check'; cat "$out"/packets.txt; } |
  python3 -B run.py pressure-correction
```

モードは空行を除く最初の行に一度だけ指定します。

|モード|計算内容|
|---|---|
|省略|連結成分で基準圧力を調整し、各段階で必要なら追加候補を調べる|
|`--block`|端点の基準調整に二倍のブロック系を使う比較用の実装|
|`--scheduled`|深さに 1 を足すと平方数になる段だけ追加候補を調べる|
|`--certificate`、`--scheduled-certificate`|それぞれの探索結果から第三者が検査できる有理数の証拠を出力|
|`--check`|証拠に含まれる入力について、探索せずに圧力方程式と上下の不等式を検査|

探索の出力は `id tag depth low high at lower upper slope` です。`low high` は最終探索区間、`at` は評価点、`lower upper` は最大仕事誤差の上下限、`slope` は支持直線の傾きです。`--scheduled` では末尾に圧力の評価回数が加わります。証拠の生成で追加する計算は含みません。

証拠は入力全体に `tag t z[0] … z[n-1] y[0] … y[n-1]` を加えた行です。`z` で $A_tz=Bu$、`y` で端点の上限を検査します。別の人から受け取ったときは、入力部分が手元の問題と一致することも確認してください。`--check` は行に書かれた問題を検査します。出力は次のとおりです。

```text
peak accepted eq
missed accepted gt
activation accepted eq
circulation-down accepted gt
circulation-up accepted lt
irrational accepted lt
```

型や長さの誤りは `malformed`、負の貯留または正でない面重みは `domain`、形式が正しくても証拠の条件を満たさない場合は `rejected` です。一括処理するときは各行の応答を確認してください。

### 第 17・18 節の再実行

```sh
python3 -B "$x"/exact/cascade_pressure_exact_test.py --compare-block
python3 -B "$x"/exact/cascade_pressure_exact_volume.py
python3 -B "$x"/check.py --exact
```

最初のスクリプトは独立した消去、行列式の補間と Sturm 列で 323 問を照合し、不正入力 7 件と改変例を検査します。両方式の証拠を各 323 件検査します。`--compare-block` はさらにブロック系を実行し、出力全体を比較します。二本目は三次元 5 系の計 15 問です。最終行では生成した入出力の指紋と、時間を除いた記録を照合します。出力先は `build/pressure-correction/exact/` です。

## 有理数の補助実験

```sh
python3 -B "$x"/exact/cascade_pressure_work_test.py
python3 -B "$x"/exact/cascade_pressure_work.py
python3 -B "$x"/exact/cascade_pressure_work_cg.py
python3 -B "$x"/exact/cascade_pressure_work_sweep.py
python3 -B "$x"/check.py --bounds --cg --sweep
```

この部分も Python の標準ライブラリだけを使います。第 18 節の共役勾配法の測定には Python 3.12.14 を使用しました。多倍長整数の計算を含み、数分かかることがあります。保存先は `build/pressure-correction/bounds/` です。

- `--bounds` は第 15 節の記録済みの集計値に対する上限の再計算です。格子での計測時間とは分けています。
- `--cg` は分数を成分ごとに扱う実装と分母を共有する実装を比べます。途中の 96 件、ゼロ残差の 4 件と 5 条件 × 4 往復の実測を扱います。4 組の経過時間比から中央値と最小値を再計算します。
- `--sweep` は補足実験です。二セル 84 件と三次元 72 件について、回数を制限して停止した試行圧力から最大値を囲みます。三次元では保存圧力の一部の符号だけを反転した対照を設けています。対角貯留のため仕事関数は不変ですが、試行圧力の初期値が変わります。1 回の CG で符号を確定できたのは元の 12 件中 8 件、対照では 0 件でした。セル数まで許すと両方で 8 件です。残る 4 件は最大値がゼロです。ここでは厳密な正負だけを判定し、有限回で等号も判定する Lean 版とは区別しています。

## 三次元格子での計算と保存データの再検査

[記録した実行条件](data/configuration.json)は Apple M4 Max、macOS 27.2.1、Apple clang 21、Accelerate の vDSP、Python 3.12.14、NumPy 2.5.5、SciPy 1.18.1 です。C++17、128 ビット整数、マルチスレッド、全試験ではアドレスと未定義動作のサニタイザが必要です。以下は `uv` を使う一例です。初回に依存を取得することがあります。

```sh
pressure_python() {
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
    uv run --no-project --python 3.12.14 --with numpy==2.5.5 \
      --with scipy==1.18.1 python -B "$@"
}
pressure_python "$x"/run_grid.py --out "$out"/short
pressure_python "$x"/crosscheck.py --test
```

短い試験は小格子の厳密解照合、入力の拒否、単独保存と再検査、小規模な比較を含みます。格子コードは `grid/` から出力先へ複写してビルドします。ソースの照合には生成当時のバイト列を使用します。出力先のディレクトリ名には未作成のものを指定してください。完全な一致を試すには次を使います。

```sh
pressure_python "$x"/run_grid.py --full --out "$out"/grid
pressure_python "$x"/repeat_grid.py "$out"/grid/run
pressure_python "$x"/crosscheck.py --out "$out"/delta
python3 -B "$x"/check.py --grid "$out"/grid/run \
  --times "$out"/grid/repetitions/times.csv \
  --crosscheck "$out"/delta/crosscheck.csv
```

1. `--full` は旧比較の反復上限到達 32 件、サニタイザ、開発 85 入力と追加 26 入力の計 578 組、保存整数と仕事の再検査を実行します。全セルに戻して調べる検査を含みます。新しい試験のログ・配列・CSV は `grid/run/` に残ります。
2. `repeat_grid.py` は 1 回目の記録を使い、測定順だけを変えた 4 回を追加します。乱数の種は 59138 から 59142 です。全 2,890 組で時間と測定順以外を照合します。
3. `crosscheck.py` は標準の FFT と同梱の基数 2 の FFT で同じ入力を解き、任意精度整数で保存エネルギーの差を直接求めます。二乗する前に元の二進値を正確に整数へ変換できることを検査します。比較時間には含めません。
4. `check.py` は新しい記録と元の表を照合します。54 ファイルの指紋は、その実行で作られた一覧と照合します。実行環境が違えば処理時間のほか最終ビットも変わり得ます。履歴との不一致と、個々の格子での収支検査の失敗は分けて扱ってください。

### 自分の格子を使う

短い試験で生成した `continuous.npz` を使うと次の手順を試せます。

```sh
source_npz="$out/short/run/validation/continuous.npz"
pressure_python "$x"/grid/cascade_adaptive_certify.py "$out"/standalone \
  --input "$source_npz" --width 4 --save "$out"/own.npz
pressure_python "$x"/grid/cascade_adaptive_certify.py "$out"/standalone \
  --verify "$out"/own.npz --original "$source_npz" --workers 1 --controls
```

元の入力は NumPy の NPZ ファイルで、次の 3 配列をすべて `float64` で格納します。`rho` は密度、`storage` は貯留、`u` は正方向の予測面流束です。

|配列|形状と条件|
|---|---|
|`rho`|`(nx, ny, nz)`。正の有限値。一般密度の整数検査では $2^{-12}$ 以上 $10^{12}$ 以下|
|`storage`|`(nx, ny, nz)`。非負の有限値で $10^{12}$ 以下|
|`u`|`(3, nx, ny, nz)`。有限値。`u[0,-1,:,:]` はゼロ|

$x$ 方向は壁、$y,z$ 方向は周期です。`nx` は 4〜4,096、`ny,nz` は 4〜2,048 の 2 の冪で、総セル数は 32,000,000 以下です。`--first a --width w` で帯を `[a,a+w)` に指定します。`a` は 0 始まりで省略時は `(nx-w)//2` です。`a≥1`、`w≥2`、`a+w<nx` とします。帯外では密度と貯留のそれぞれを断面内で一定にします。帯の両端の断面も一定で、左端の密度は 1、右端の密度は 1 以上、両端の貯留は等しいものを使います。整数の桁数や係数の範囲に収まらない入力、未収束、保存後の収支検査の不合格は拒否されます。上記の形状条件だけで成功は保証されません。

`--verify` は保存した圧力・流束・補助量と申告した数値を再検査します。`--original` は元の三配列との一致を調べます。`--controls` は試験用に補助量・予測流束・申告値を変えた三例が拒否されることも検査します。元の実験に合わせて、生成・検査用のワーカー数は既定で 8、再検査例では 1 です。

|出力|解釈|
|---|---|
|`equation_upper`|セルごとの圧力残差の最大絶対値に対する上限|
|`blended_pressure_upper`|圧力誤差のエネルギー半ノルムの上限|
|`blended_flux_upper`|保存した面流束の重み付き誤差ノルムの上限|
|`signed_error_lower`、`signed_error_upper`|その保存状態の符号付き仕事誤差の区間|
|`sign`|`positive` は過大、`negative` は過小、`undetermined` は厳密な正負を確定しない|

## どの表を読むか

|論文の箇所|主なファイル|
|---|---|
|第 12 節の射影|[直接消去の対照](data/replay/projection.csv)|
|表 1〜5|[全組合せ](data/adaptive.csv)、[測定順を変えた 5 回](data/replay/times.csv)、[旧比較](data/band.csv)、[上限到達](data/failure_audit.csv)|
|第 15 節の上限|[正の貯留 65 件](data/blends.csv)、[後処理](data/bounds.csv)、[過去の証拠](data/historical.csv)|
|表 6|[vDSP](data/native.csv)、[基数 2](data/portable.csv)、[仕事差](data/replay/crosscheck.csv)、[検査出力](data/replay/validation.txt)|
|表 7|[判定と候補回数](data/test.json)、[再実行](data/replay/test.json)、[三次元例](data/replay/volume.json)|
|表 8|[最初の計測](data/cg_trials.csv)、[再計測](data/replay/cg_trials.csv)|
|表 9|[本稿との対応](../../records/pressure-correction/claims.tsv)、[補足との対応](../../records/face-fusion/claims.tsv)|

格子の計時には一つの圧力補正、必要な準備、整数検査、NumPy での再計算を含めています。速度予測、移流、界面追跡、圧縮性の時間積分や I/O の全体は含みません。C-ISMAC や C-HSMAC の著者のプログラムとの速度比較も含みません。実験で使う浮動小数点と整数の実装や各スクリプト自体は Lean の証明対象外です。
