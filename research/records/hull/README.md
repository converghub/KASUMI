# 第40稿　差がほぼゼロでも、時間離散化による加熱を見分けられるか

**3回の計算の増分を同じ物理状態に対応させると、合計がほぼゼロでも時間項が正と分かる例があります。** [入力例](../../../kasumi-cae/examples/arc-noisy.csv)の時間項の最悪絶対誤差について、どの推定法にも残る下限と、保存した推定値に対する保証上限を求めました。

| 判定する量 | 無次元の値 |
|---|---:|
| 各測定に許す絶対誤差 | 0.001 |
| 報告された数値3項の合計 | 約 $1.08\times10^{-21}$ |
| 時間項が入る範囲を外側に丸めたもの | 0.00045604 〜 0.00052586 |
| 達成可能な最小の誤差半径の下限 | 0.00003490602183750752 |
| 保存した時間項の誤差半径の上限 | 0.00003490602183750757 |

上下限の差は $5\times10^{-20}$ です。物理条件を課さず、全ての読値の組合せを[第36稿](../survey/README.md)の線形逆写像に入れると、その範囲を覆う半径は少なくとも0.004になります。この例の保証上限はその **1/114未満** です。計算速度や実験精度の倍率を表す数値ではありません。

[英語論文](../../output/pdf/hull.pdf) · [原稿](../../papers/hull.typ) · [宣言対応表](claims.tsv) · [起点](roots.txt) · [検査結果](audit.txt) · [上表の比較定理](../../proofs/formal/ImpactHullGain.lean)

## 判定に使う情報

衝撃波、相間抵抗、液相粘性、固相粘性、滑りに対応する熱量を順に $H,D,F,S,L$ とします。[第34稿](../realization/README.md)の実現可能条件を使い、$u=2S-7F\ge0$ と $v=7F-S>0$ を導入すると、未知量は $z=(H,D,u,v,L)$ で、$u$ 以外は正です。$F=(u+2v)/7$ と $S=u+v$ が成り立ちます。

- [第38稿](../gridbox/README.md)の係数区間で各測定を囲みます。$z$ の各成分が非負なので、上端係数と下端係数を使い分けて、整合する状態の集合を内外から挟めます。
- [第39稿](../price/README.md)の有理数の検査で、外側の集合の端点と、その値を超えないことを示す重みを照合します。内側には実現に使える厳密な符号の点と、二つの極限状態を用意します。後者に近い両方の試行を同じ測定からは区別できません。
- 熱積分5件、または熱積分2件と比較計算3件なら5種類の加熱と空間・時間・反復の3項を同時に扱えます。上記のように計算3件だけなら報告対象は数値3項です。個別区間の中心を足した値が必ず収支を満たすという保証はありません。
- 観測前に必要な精度と測定数を決める場合は[第41稿](../adaptive/README.md)を使います。

## 手元で確認する

[CAE の準備](../../../kasumi-cae/README.md)を確認し、リポジトリ直下から実行します。出力先は新規に作ります。

```sh
cd kasumi-cae
make setup
P=build/runtime/bin/python
D=$(mktemp -d build/joint.XXXXXX)
"$P" cae.py survey --table examples/arc-noisy.csv --out "$D/data"
"$P" cae.py verify-survey "$D/data"
cat "$D/data/joint.csv"
cmp "$D/data/Proof.lean" ../research/proofs/formal/ImpactHullNoisy.lean
PYTHONPATH=. "$P" -B -W error tests/encode_hull.py
file=$(cd "$D/data" && pwd)/Proof.lean
cd ../research
python3 -B verify.py hull --keep
```

[実装](../../../kasumi-cae/solvers/survey_hull.py)と[生成試験](../../../kasumi-cae/tests/encode_hull.py)では、上の例、[不整合例](../../../kasumi-cae/examples/arc-reject.csv)、熱積分、混合、判定保留、極短時間、長時間の計7例を再生成します。出力の読み方は次のとおりです。

| 出力 | 意味 |
|---|---|
| `compatible` | 内側の点から実現可能。下限と上限が使える |
| `excluded` | 許された物理状態がない。推定値は採用しない |
| `undetermined` | 実現可能性が未確定。上限が出ても、整合する試行が存在する場合に限る |
| `joint.csv` | 中心、保証上限、最小最悪誤差の下限、区間と丸め前の最適性。下限の空欄と0は意味が異なる |
| `joint.json` と `Proof.lean` | 有理数の証拠と実際の検査命題。元のCSVを含めて全8ファイルを保存する |

`verify-survey` は再生成したファイルとのバイト一致を調べます。任意の新しい入力では、生成された `Proof.lean` 自体を別に検査します。直前の `verify.py` が `Audit logs` に出したパスを `run` に設定し、同じシェルで実行できます。

```sh
(
run=build/hull-XXXXXXXX
out=$(cd "$run/olean" && pwd) || exit 1
lib="$PWD/build/mathlib-c44e0c8ee63ca166450922a373c7409c5d26b00b"
cd "${MATHLIB_PROJECT:-$PWD/proofs}" || exit 1
lake env sh -c '
  export LEAN_PATH="$1:$2:$LEAN_PATH"
  exec lean --trust=0 -DwarningAsError=true --stdin
' check "$out" "$lib" < "$file"
)
```

証明対象は生成したデータの数学的な関係です。入力の単位・測定精度・実験との対応、装置がこの解族に従うかは別途確認が必要です。任意形状の三次元場の総誤差や、物性を固定した別の装置での下限は保証していません。
