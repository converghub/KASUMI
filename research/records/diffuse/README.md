# 第28稿　弾性固体の渦度から衝撃波加熱はどこまで分かるか

**入射する渦度とその流束から横波を復元できても、衝撃波による発熱量が一意に決まらない場合があります。** 一方、同じ圧縮率で材料を別途試験できれば、正確な温度測定466点をまとめた一つの表で、衝撃面の全地点と任意の帯の発熱量に対して相対誤差1%未満を保証できます。対象は熱成層を持つ一つの弾性固体です。

[英語論文（14ページ）](../../output/pdf/diffuse.pdf) · [編集用原稿](../../papers/diffuse.typ) · [Leanの入口](../../proofs/formal/ImpactDiffuseFrontShear.lean) · [論文と宣言の対応表](claims.tsv) · [監査記録](audit.txt)

## 何を測ると何が分かるか

| 与える情報 | 証明したこと |
|---|---|
| 衝撃面に入る渦度とその符号付き流束の連続な時間履歴、ある時刻の傾きと接線速度 | [この解族の二つの横波を一意に復元](../../proofs/formal/ImpactDiffuseFrontShear.lean#L25)できる。流束には移流と弾性応力の寄与を含む。 |
| 渦度に加えて、エントロピー勾配で重み付けした渦度の面生成量を積分した履歴 | 幅と奥行きが正の窓で、基準時刻からの積分を時間微分して[流束と横波を復元](../../proofs/formal/ImpactDiffuseFrontShearReconstruction.lean#L62)できる。初期値は上と同じ。微分時のノイズへの耐性は未保証。 |
| 実際に通過する状態の場と、過去の結果に応じて選べる有限個の熱積分・材料の局所情報 | [ほかの熱積分が厳密に決まる条件](../../proofs/formal/ImpactDiffuseFrontShearCriterion.lean#L62)を導いた。一点の発熱率を決めるには、この観測方式では[比較用の状態の材料情報](../../proofs/formal/ImpactDiffuseFrontShearPoint.lean#L40)が必要になる。 |
| 下流と同じ比体積で、指定したエントロピーごとに測った温度 | [発熱率の誤差上限](../../proofs/formal/ImpactDiffuseFrontShearTable.lean#L42)と[帯の積分値の誤差上限](../../proofs/formal/ImpactDiffuseFrontShearBandEstimate.lean#L48)を、流れの参照解を使わずに求められる。 |

## 5と25の違いを追う

[論文第7節の厳密例](../../proofs/formal/ImpactDiffuseFrontShearSpecimen.lean#L21)では、無次元で衝撃波に対する上流法線マッハ数は $5/3$、実験室から見た遭遇時の上流マッハ数は0です。動く衝撃面を横波が通過すると、渦度が1から2に増えます。渦度の流束は移流の5に弾性応力の寄与 $-1$ を足した4です。[横波が追加で運ぶ機械的なエネルギー](../../proofs/formal/ImpactDiffuseFrontShearEnergy.lean#L67)は両側とも $5/8$ で、差はゼロです。

時間・幅・奥行きを各1に取ると、[通過質量は5、熱的内部エネルギーの増加は25](../../proofs/formal/ImpactDiffuseFrontShearSpecimen.lean#L48)です。基準の材料則では、同じ下流比体積まで等エントロピーで圧縮するのに20、残る衝撃波加熱に5を割り当てます。弾性エネルギーは別に計上します。

比較に使った「下流の比体積と上流のエントロピーを組み合わせた状態」は、衝撃波を通る物質点が飛び越える状態です。この状態の比エネルギーを微小量 $\delta$ だけ増やすと、[圧縮仕事は $20+5\delta$、加熱は $5-5\delta$](../../proofs/formal/ImpactDiffuseFrontShearReading.lean#L49) になります。合計25、衝撃面の両側の温度、応力、速度、渦度は同じです。ここで変えたのは未観測の領域での材料則です。材料則を完全に指定した初期値問題の非一意性は主張していません。

## 正確な識別ができない条件

材料の比エネルギーは比体積とエントロピーの滑らかな関数で、温度と圧力が正、ヘッセ行列が正定値とします。さらに、論文第9節の較正領域の各点の近傍で基準の関数と一致させます。

- 基準の材料で得た観測記録を固定します。1回の試験で二つの重み付き加熱積分の差を一つ得るか、熱力学的な一点の近傍で材料則そのものを知るかを選択できます。前者は圧縮仕事を含む熱収支より強い観測を仮定しています。
- 目標の熱積分が決まるのは、未測定領域上でその符号付き測度が同じ衝撃波相対マッハ数での観測測度の線形結合になるとき、かつそのときに限ります。各マッハ数で互いに交わらない正の幅の閉区間を選ぶと、すべての積分を特定するには[区間の総数以上の試験](../../proofs/formal/ImpactDiffuseFrontShearCost.lean#L59)が必要で、[各区間を直接測れば達成](../../proofs/formal/ImpactDiffuseFrontShearAttainment.lean#L52)できます。
- 任意の有限の観測の後でも、指定した超音速域のどこかに正の長さの部分区間が残り、[その区間全体で共通の二つの材料則](../../proofs/formal/ImpactDiffuseFrontShear.lean#L67)を構成できます。観測記録と比較状態での[1階以上のすべての導関数](../../proofs/formal/ImpactDiffuseFrontShearJets.lean#L35)が一致し、発熱率は異なります。二つの候補に絞ると、質量流束 $m$ と片側のエネルギー差 $\delta>0$ に対して[最良の最大絶対誤差は $m\delta$](../../proofs/formal/ImpactDiffuseFrontShearRisk.lean#L34)です。材料則全体に対しては下限で、$\delta$ は観測計画に依存します。

## 1%未満を保証する温度表

上流法線マッハ数 $M>1$、材料定数 $c,B>0$ に対し、圧縮比を $r=(3M-1)/2$、温度上昇幅を $g=2c^2(r-1)^3/r$ とします。比体積を $1/r$ に固定し、エントロピー $s_*=\log(g/B)$ を基準に、$s_*-\log 4$ から $s_*$ までを $n+1$ 等分して内点 $n$ 個の温度を測ります。これは比較用の状態を準備する材料試験で、流れの中に置いた温度計の個数とは異なります。

| 1点ごとの温度の絶対誤差 | 内点の数 $n$ | 帯を積分するときの分割数 | 保証する発熱量の相対誤差 |
|---|---:|---:|---:|
| 0 | 466 | 467 | [1%未満](../../proofs/formal/ImpactDiffuseFrontShearPercent.lean#L45) |
| $g/1000$ 以下 | 1,047 | 1,048 | [1%未満](../../proofs/formal/ImpactDiffuseFrontShearPercent.lean#L51) |

表は同じ圧縮率の全地点で再利用します。温度を $g$ で割った読値の誤差上限を $\eta$ とすると、[発熱量の相対誤差上限](../../proofs/formal/ImpactDiffuseFrontShearBandCount.lean#L39)は、帯を $n+1$ 等分したとき

$$
\frac{2(\log 4+1/4+\log 2)}{n+1}+4\eta\log 4 .
$$

[温度の単調性を使って区間ごとのエネルギー差を挟み](../../proofs/formal/ImpactDiffuseFrontShearClipped.lean#L60)、横方向には[発熱率の変動を別の増加関数で抑えます](../../proofs/formal/ImpactDiffuseFrontShearVariation.lean#L38)。上の点数は十分条件です。圧縮仕事には加熱と同じ絶対誤差を保証します。$M$ が1に近づくと許される温度の絶対誤差も小さくなります。測定位置のずれ、材料定数の同定誤差、浮動小数点の丸め、流れの離散化・反復誤差は含みません。

## 証明の範囲と再検査

- [衝撃面の両側の方程式と分布の意味での収支](../../proofs/formal/ImpactDiffuseFrontShearExperiment.lean#L80)、[同一の物質運動が速度・変形勾配を与え、各点が一度だけ衝撃波を通ること](../../proofs/formal/ImpactDiffuseFrontShearMotionLaw.lean#L53)、[法線方向の特性速度の順序](../../proofs/formal/ImpactDiffuseFrontShearOrdering.lean#L50)を検査しました。相対法線マッハ数は $M>1$、指定した遭遇時刻での実験室系マッハ数は任意の $L\ge0$ です。
- 空間は三次元ですが、平面衝撃に対し法線方向に進む横波と、面に沿う一方向の熱成層を使います。奥行き方向に場の変化はありません。5種類の加熱のうち、相間抵抗、流体粘性、固体粘性、界面すべりはすべてゼロです。一般の渦・曲面衝撃波・自由界面・変形固体を含む固気液連成系の解の存在や、CAEの数値加熱の上限は未証明です。
- [非熱弾性体の衝撃安定性](https://arxiv.org/pdf/2011.06140)、[圧縮性固体の有限振幅波](https://arxiv.org/pdf/1304.6265)、[渦度の跳び](https://doi.org/10.1017/S0022112097005752)、[等エントロピー圧縮との差による加熱評価](https://arxiv.org/pdf/astro-ph/0305164#page=9)などに先行研究があります。論文では明示解、観測限界、温度表による誤差保証を組み合わせた構成を扱います。査読前で優先権は未確認です。調査、実装、証明、執筆にAIを利用しました。

[研究資料の環境構築手順](../../README.md#証明を調べる)に従い、`research/` で実行します。組版にはPythonの `typst==0.15.2` を使います。

```sh
python3 -B verify.py diffuse --list
python3 -B verify.py diffuse --keep
python3 -B check_records.py
python3 -B typeset.py diffuse
```

Lean 4.19.0で、`ImpactDiffuseFront` 系130モジュールの命名された定理・補題782件を論文の節と対応付けました。依存先を含めると、[監査記録](audit.txt)は382モジュール、命名された2,969件、生成分を含む定理4,994件です。ローカルのビルド結果252モジュール分を再利用した後も、全モジュールで監査とカーネル再検査の件数が一致しました。公理は `propext`、`Quot.sound`、`Classical.choice` です。保存した記録との照合には `check_records.py`、証明の再検査には `verify.py` を使います。
