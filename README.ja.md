# KASUMI · 霞

[English](README.md) · [煙と圧力補正](kasumi-vector/README.md) · [水滴の衝突](kasumi-crown/README.md) · [着水前の空気膜](kasumi-crown-air/README.md) · [CAE](kasumi-cae/README.md) · [研究論文とLean証明](research/README.md)

ガラス槽の底で熱源を動かすと、先に放出した煙と新しい噴流の間に渦が生まれます。水滴のデモでは、着水直前の空気の扱いを変えながら、薄い水膜から王冠が立ち上がる様子をコマ送りで観察できます。

![Prismで描画したガラス槽と琥珀色の熱源から立ち上る青い煙](docs/prism.jpg)

*煙の画質比較の基準に使った Prism の描画例です。*

## 物体に働く力や熱量を調べる

Apple Silicon 搭載の Mac、Xcode、Metal コンパイラ、uv がある環境で `make cae`、続けて `open output/Kasumi-CAE.app` を実行します。[KASUMI CAE](kasumi-cae/README.md) は断面や単一の立体を読み込み、流体力・配管・伝熱・自由水面・衝撃波・気液固・曲面連成を用途別のモデルで計算します。曲面連成や加熱の上下限は「精密解析」から開けます。両画面で計算履歴を共有します。格子を変えた比較、場の書出し、圧力補正の再検査ができます。[第19稿](research/records/force-write/README.md)では、面流量の誤差を小さくしても抗力の一項の最終丸めが悪化する例を扱います。[第20稿](research/records/simplex/README.md)では、圧力補正を解き切った場合の出口の逆流量に上下限を与えます。対象は固定した離散問題で、格子や物理モデルの総誤差は未保証です。

## 実際の加熱と数値計算の誤差を分ける

[計算から省いた変形の影響を8条件で比べる](research/records/spatial_result/spatial.html)。マッハ2の例で、収支のずれが10⁻¹²以下でも、速度勾配の誤差は9.03 × 10⁻¹⁰を超えました。[第117〜128節](research/output/pdf/free_result.pdf#page=117)では、材料モデルの正則解が存在する区間で、有限次元近似が状態と時間微分の両方で一様に収束することを証明しました。[数値計算との接続と保証範囲](research/records/spatial_result/README.md)を確認できます。

[三次元の変形と熱量の誤差を調べる](research/records/free_result/affine.html)。気体と水と弾性体を含む立方体で、共通の誤差上限では区別できない固体とすべりの加熱を、成分別の上限で区別しました。標準例の終点では5成分の全10組で大小が確定します。[第105〜116節](research/output/pdf/free_result.pdf#page=105)に、[材料運動を継続できる必要十分条件](research/examples/free_result.lean#L702)と、9自由度のアフィン変形での検証をまとめました。HTMLは保存して開けます。[四面体データで試す手順](kasumi-cae/README.md#三次元の材料変形と熱量の誤差を調べる)もあります。

[二つの熱量が一致する時刻から圧縮率を逆算する](research/records/free_result/rebound.html)。外圧を運動に合わせた円筒では、気体のセル数によらず一つの時刻で圧縮率が決まります。一方、一定の発熱率を持つ粒子が別々の時刻に膨張へ移る例では、初期を除く一致回数は [粒子数 $n$ に対して最大 $2n-1$ 回](research/examples/medium_rv_capacity.lean#L9)です。[第93〜104節](research/output/pdf/free_result.pdf#page=93)に適用条件と証明があります。HTMLを保存してブラウザで開くと、接点が二つの零点に分かれる例も確認できます。

[気体の発熱を状態から逆算すると、誤差の符号が途中で変わります](research/records/free_result/README.md#発熱の履歴と時刻補間の誤差)。[時刻ごとの誤差を比較する](research/records/free_result/feedback.html)画面と、[任意の時刻を区間で照会する機能](kasumi-cae/README.md#保存時刻の間を区間で照会する)を追加しました。対象は標準8セルの加圧と減圧です。

[外圧を変えて気液面と内部圧力を比較する](research/records/free_result/feedback.html)。気体を半径方向に分割し、連続体の液層と弾性体に接続しました。正の任意の有限セル数と連続微分可能な外圧で、[状態軌道の全時刻での存在と一意性](research/examples/free_result.lean#L555)を証明しました。[第74〜80節](research/output/pdf/free_result.pdf#page=74)では指定のパルスに対し、参照解なしで半径と5種類の累積熱を囲えます。ここでの気体発熱は体積粘性によるものです。[条件を変えて試す](kasumi-cae/README.md#外圧を変えて気液面を動かす)。

[円筒状の衝撃波と変形する固体を調べる](research/records/free_result/annulus.html)。圧力や渦度、固体の応力をたどり、5種類の加熱を分けて計測する位置を比較できます。相対マッハ2の例で、保存した5発熱率の絶対誤差の和が5.6×10⁻¹²以下と[Leanで証明](research/examples/free_result.lean#L533)しました。[統合論文 第64〜73節](research/output/pdf/free_result.pdf#page=64)で円筒対称な運動、荷重、計測条件を示します。

[加速する衝撃波・液層・変形する棒を動かす](research/records/free_result/driven.html)。相対法線マッハ数が1を超える任意の入射条件に対し、気体の平面相似解と整合する液層・棒を構成しました。[第55〜63節](research/output/pdf/free_result.pdf#page=55)では、マッハ2の保存値に対して液面位置の絶対誤差が $8.1×10^{-10}$ 以下と証明しました。5項は衝撃加熱と係数を指定した棒の4散逸です。[誤差保証の範囲](research/records/free_result/README.md#加速する衝撃波と変形する棒) · [再現手順](kasumi-cae/README.md#加速する衝撃波と棒を調べる)

[局所圧縮を含む水槽と5項の加熱](research/records/free_result/swell.html)を65時刻で表示できます。全体の体積を保ちながら各点で圧縮・膨張するモデルで、初期マッハ2のとき全時刻で体積比が0.566987以上になることを証明しました。[第46〜54節](research/output/pdf/free_result.pdf#page=46)では、終端の変位・速度・熱の粗い誤差上限と、別の定速衝撃波での渦度の伝達も扱います。[再現手順](kasumi-cae/README.md#局所圧縮を含む水槽を調べる)

[流体の横運動が圧縮と加熱に及ぼす影響](research/records/free_result/mixed.html)を17時刻で比較できます。初期圧縮マッハ数2の例では、終端の衝撃加熱が対照より4.0497〜4.0499%低下しました。[統合論文の第36〜45節](research/output/pdf/free_result.pdf#page=36)では無限次元で追加慣性を外せる荷重条件と、位置・速度・勾配の誤差上限を証明しました。体積を保存する物質写像と入口の圧縮則を用います。[三次元データの再現手順](kasumi-cae/README.md#無限個の横変形が入口の圧縮に与える影響)も用意しました。

[追加慣性と水面の動きを比較](research/records/free_result/duo.html)できます。並進とせん断を許すと、通常の質量だけでは水面の中央が上がり、両端が下がります。追加慣性がある値を超えると中央も下がります。[証明と再現手順](research/records/free_result/README.md#追加慣性を外せる条件と水面の反転)では、解の存在条件と、4条件・64観測での5項の区間評価を扱います。

[水中の球と水面の応答](research/records/free_result/medium.html)では、球の剛性だけを変えて水面を比較できます。[第23〜28節](research/records/free_result/README.md#正則化した連続体の加速と継続)で、正則化した連続体の解が続く条件を証明しました。実証例では変形を1つの振幅に制限し、時間を512分割した計算を独立に検査しています。

[三次元の水槽で固体の反作用を見る](research/records/free_result/sweep.html)と、固体の剛性や初期渦を変えたときの水面変位、5種類の発熱、計算誤差と時間刻みの影響を比較できます。[証明と再現手順](research/records/free_result/README.md#共有四面体格子で固体を加速させる)は更新順を固定した四面体格子を対象にしています。

[熱で駆動する固体と衝撃波の断面](research/records/reaction_result/echo.html)では、内側の応力を切り替えると、水面までの到達時刻と5種類の発熱がどう変わるかを比較できます。[証明と数値例](research/records/reaction_result/README.md#固体からの波が衝撃波を動かす)は平面三層の連成モデルを対象にしています。

[水面の読みから波の候補を調べる](research/records/reaction_result/thermal.html#order)実験を追加しました。平面三層のモデルでは、熱を圧力仕事に変えると直接波と分裂波で水面の高低が逆転します。[証明の範囲と5項の発熱の誤差評価](research/records/reaction_result/README.md#圧力仕事で水面の高低が逆転する)を掲載しています。

[曲面連成の例題](kasumi-cae/README.md#三相衝撃と測定の復元)では、せん断のある流れと衝撃波、表面張力、固体の変形を扱います。熱積分2件と比較計算3件を保存し、観測表だけから5種類の加熱と空間・時間・反復の誤差を復元できます。[第40稿](research/records/hull/README.md)では保存した値の誤差上限と、同じ測定では区別できない解から求まる下限を示します。[第41稿](research/records/adaptive/README.md)では、全格子の出力を知った場合と同じ最悪誤差に5回の測定で届く条件を証明しました。対象は[所定の解族](research/records/realization/README.md)です。読み込んだ任意の形状に対する場全体の誤差は未保証です。

[第42稿](research/records/general/README.md)では、[複数の移動面を含む成分別の弱形式](research/examples/general_mask.lean#L980)を証明しました。[全11成分を軸方向の抗力で結んだ解](research/examples/general_link.lean#L754)でも、合算流束が時空全体で一致したまま流体と固体の発熱配分が変わります。[日英デモ](research/examples/general.html)で測定点の位置や精度を変えると、区別できない二つの解と最良の誤差上限が分かります。[復元ツール](research/examples/general_report.py)は入力区間と総和の不確かさを使い、合計を守る推定値と誤差上限のLean証明を生成します。

[第43稿](research/records/evolve/README.md)では、三成分の熱交換モデルで同じ初期値と境界値から複数の解が生じる例と、解が一意になる必要十分条件を示しました。[格子計算ツール](research/examples/evolve.py)と[検査コマンド](research/verify_evolve.py)で、せん断する領域の全点について熱エネルギーと交換率の誤差上限を確認できます。[界面に応じて速度が変わる別の運動則](research/examples/evolve_feedback.lean#L596)では、所定の初期境界の族に対し、位置・速度・界面の誤差を無次元で1/2000以内に抑えました。一般のCAE出力には別の検証が必要です。

[第44稿](research/records/kinetic/README.md)では、体積ゼロの点を一つ加えるだけで、境界との距離から決まる力が変わり、同じ初期状態から異なる運動が生じる例を示しました。三次元の無圧モデルで、物質のある領域の境界を使うと[形状と速度が一意に決まります](research/examples/kinetic.lean#L547)。[箱の照会ツール](research/examples/kinetic.py)は位置と速度の誤差上限を1/23,000,000とし、内外を保証できない点では判定を保留します。

[第45稿](research/records/euler/README.md)は、三次元の無圧せん断流で質量・運動量の収支とエネルギー不等式から各相の運動を復元し、領域のずれを含む運動量の誤差を評価します。[第46稿](research/records/exchange/README.md)は、力学を固定した三相の51式で、同じ熱交換則と初期・壁条件を満たす二解を構成します。指定した交換則の範囲で、全候補に共通するエネルギーと交換率の限界を証明しました。[計算例](research/examples/exchange.py)では残差と誤差を有理数で比べられます。

[第47稿](research/records/validation/README.md)では、参照解を使わずに、計算した場の近くに解が一つだけあることを保証する[十分条件](research/examples/validation.lean#L1060)を証明しました。衝撃波の位置ずれを体積で見積もり、場の誤差と5種類の加熱、空間・時間・反復停止の誤差を同じ解について評価します。適用には、更新の安定性と各方程式の残差などを候補の範囲全体で確かめる必要があります。

[第48稿](research/records/onset/README.md)では、同じ初期・側面データ、正の温度とエントロピー生成、5種類の加熱がそろっても、固体から液体へ移る熱量を一意に決められない例を証明しました。力学を指定したこの解族では、終端のエントロピー密度を空間全体で測れば過去の各相を復元でき、観測誤差に応じた[最小の最悪誤差](research/examples/onset.lean#L370)も求まります。

[第49稿](research/records/drive_report/README.md)では、平面衝撃波の読みから、波の強さと加熱量を同時に推定します。三次元の箱で圧力分布を推定する例では、流れとして実現できる一つの解を選ぶと、最小の最悪二乗誤差が14/3から49/8に増えます。[有理数で計算](research/examples/drive_window.py)し、上下限を検査できます。

[第50稿](research/records/transport_report/README.md)では、移動衝撃波を含む流れで、液体と固体のエネルギー・熱移動率を一つの物理解でどこまで再現できるかを証明しました。熱交換則が特異な場合、残差ゼロでも数値セル境界に残る角のため、誤差ゼロを保証できません。[有理数の判定器](research/examples/transport.py)で、指定した許容値が両方とも十分かを検査できます。

[第51稿](research/records/selection_report/README.md)では、力学場を固定した移動衝撃波の中で、連続な温度をもつ分布解をすべて分類しました。熱交換則を少しずつ変え、各段階で解を一意にしても、極限ではその全てが現れます。第50稿で滑らかな解が再現できなかった角も、この極限に含まれます。

[第52稿](research/records/power_report/README.md)では、移動衝撃波を含む流れの終端のエントロピー場から、途中の熱移動率と比内部エネルギーの誤差をどこまで抑えられるかを証明しました。観測と一致する一つの解を返すには、個別に推定した場合のちょうど2倍の許容値が必要です。[判定器](research/examples/power.py)は終端だけの検査で足りるかを調べ、不十分なら見落とす時刻を返します。

[第53稿](research/records/wave_report/README.md)では、三次元の移動衝撃波の強度を一つの信号から復元し、熱収支8項と11成分の状態場に同時に誤差上限を与えました。衝撃波の前後を取り違える時空体積の最小値も求め、実験室マッハ数が0なら調和平均の強度が最適になることを示しました。[有理数の計算器](research/examples/wave.py)で各時刻の上限も計算できます。

[第54稿](research/records/quad_report/README.md)の[計算器](research/examples/quad.py)は、移動衝撃波の観測から5種類の加熱と3つの差の積分値を求め、波の強度を含めた合計誤差と、各時刻の場の誤差を保証します。非負の発熱量を保つ丸め方と、別の積分法で動く界面の位置誤差を計上する方法も示しました。

## 5種類の熱を測れば、渦の強さが分かるか

[第24稿](research/records/coupled/README.md)では、5種類の積算熱も有限個の測定点での衝撃波加熱も一致するのに、中央の上流渦度を任意に変えられる解を[Leanで構成](research/proofs/formal/CoupledExchange.lean#L286)しました。[日英デモ](research/examples/coupled.html)を保存してブラウザで開き、波数を変える、温度計を加える、6相間の熱交換を強める、の三つを試せます。[計算ツール](research/examples/coupled.py)と[証明の生成ツール](research/examples/coupled_certificate.py)は、与えた総和と上下限のもとでの最良誤差を求めます。個々のCAE計算で上下限を保証できるかは別途確かめる必要があります。

## 測定回数と摩擦熱の予測誤差を調べる

[第23稿](research/records/free/README.md)では、緩和率の候補を事前に与えずに摩擦熱の予測誤差を評価します。[長期予測の必要十分条件](research/examples/accumulation.lean#L310)は、許される正の緩和率が飛び飛びでも成立します。[65相の例](research/examples/late_pair.lean#L94)では、2回の正確な熱測定と各相の全エネルギーの履歴が一致しても、その後の長い期間に熱量差が初期エネルギーの99.98%を超えます。[日英デモ](research/examples/free.html)で二つの流れを比較できます。[測定計画の評価](research/examples/free_heat.py)と、[不等間隔の実測値から予測区間を求めるツール](research/examples/heat_interval.py)を用意しました。

[第22稿のデモ](research/examples/thermal.html)を保存してブラウザで開くと、初期の速さと全エネルギーの履歴が同じ2つの流れを比較できます。測定時刻を変えてから「測定を1回追加」を試してください。既知の緩和率をもつせん断流で予測に必要な測定回数を[Leanで証明](research/proofs/formal/ThermalMain.lean)しました。[日本語解説と検証手順](research/records/thermal/README.md)に適用条件を示します。CAEアプリから独立して動く研究用の計算例です。

## 物体を置いて試す

リポジトリを取得したら `make objects`、続いて `open output/Kasumi-Objects.app` を実行します。熱源の上にV字の整流板と球が現れます。**O** で物体パネルを開閉し、ドラッグで物体を移動できます。OBJ・STLをウィンドウに落とすと、その形を煙の計算に取り込みます。

![固定物体の配置画面。中央の隙間を抜けた煙が球を回り込む](docs/objects.jpg)

「実験を選ぶ」から球を27,648個並べた配置も選べます。物体は固定壁で、配置を編集したときに格子を作り直します。[動かし方・ファイルの仕様・検証と制限](kasumi-vector/OBJECTS.md) も参照してください。

## 煙を動かす

Apple Silicon 搭載の Mac、macOS 14 以降、Metal コンパイラを含む Xcode を使います。`xcrun -sdk macosx -find metal` でコンパイラを確認できます。Dual は uv と Python 3.12 を使い、初回に必要なパッケージを取得して約 85 MB の随伴表を生成します。アプリはローカルで署名します。

```sh
git clone https://github.com/converghub/KASUMI.git
cd KASUMI
make dual
open output/Kasumi-Dual.app
```

**D** で20秒のカメラ移動が始まります。左ドラッグで熱源を動かし、**B** で煙を出してから **スペース** で止めます。右ドラッグで視点を回すと、渦の重なりが見えます。**Q** で光学計算の精度を切り替え、**⌘S** で8K静止画を保存できます。

残差ノルムが同じくらいでも、圧力誤差が噴流に与える影響は方向によって変わります。Dual は事前に求めた2方向を使って、熱源の真上の流れに効く誤差を補正します。[同じ右辺での比較](kasumi-vector/replay.md)に精度と追加の計算時間を記録しています。

## 水滴の衝突をコマ送りで見る

![Crownで描画した水の王冠と飛沫](docs/crown.jpg)

*Crown で突起と飛沫の演出を有効にした例です。A で演出を外して、軸対称計算から得た回転面を確認できます。*

水滴のデモでは、コマンドラインから使える FFmpeg と Metal レイトレーシング対応の GPU も必要です。

```sh
make crown-air
open kasumi-crown-air/build/Kasumi-Crown-Air.app
```

**スペース** で一時停止、**右矢印** で1コマ進みます。**G** で圧縮性空気、密度一定、気体荷重なしを切り替え、**1・2・3** で水膜の厚さを選びます。空気膜の縮約モデルが推定するのは接触前の圧力です。突起と飛沫は描画上の演出で、液体の計算には戻しません。実験との定量的な照合は今後の課題です。

## アプリの一覧

| ビルド | 内容 | 生成先 |
| --- | --- | --- |
| `make cae` | [工学計算と誤差の検査](kasumi-cae/README.md) | `output/Kasumi-CAE.app` |
| `make chamber` | [初代の煙の実験槽](kasumi/README.md) | `output/Kasumi.app` |
| `make prism` | [高精度の光学計算と静止画](kasumi-prism/README.md) | `output/Kasumi-Prism.app` |
| `make live` | [実時間描画と画面への提示間隔](kasumi-live/README.md) | `output/Kasumi-Live.app` |
| `make vector` | [1方向の圧力補正](kasumi-vector/pressure-audit.md) | `output/Kasumi-Vector.app` |
| `make objects` | [固定物体と煙](kasumi-vector/OBJECTS.md) | `output/Kasumi-Objects.app` |
| `make dual` | [2方向の圧力補正](kasumi-vector/README.md) | `output/Kasumi-Dual.app` |
| `make crown` | [水滴と水膜の衝突](kasumi-crown/README.md) | `kasumi-crown/build/Kasumi-Crown.app` |
| `make crown-air` | [圧縮性空気と液面の応答](kasumi-crown-air/README.md) | `kasumi-crown-air/build/Kasumi-Crown-Air.app` |

## 検証する

```sh
make verify-data               # 保存した水滴・空気膜の数値を検算し、HTMLを生成
MTL_DEBUG_LAYER=1 make check   # Macで煙と着水の各アプリの動作を検査
make cae-check                 # CAEの各解法、保存データ、圧力補正と丸めを検査
make fluid-check               # 煙の流体計算とトレーサーのテスト
```

保存データの検算は Python 3 と Make だけで実行できます。生成した `kasumi-crown-air/build/Kasumi-Crown-Air.html` をブラウザーで開くと、空気膜の4条件を比較できます。

掲載した測定値は Apple M4 Max で取得しました。4K・60 fps で書き出した映像と、実際に画面へ提示できたフレームの記録は分けています。[画面提示の測定](kasumi-vector/presentation-method.md)と[画質比較](kasumi-vector/quality-method.md)で測定条件や取りこぼしを確認できます。

各実験の解説に登場するアプリ、動画、生の流体場、生成済みの随伴表は公開ソースに含みません。Vector と Dual の全項目を照合する場合は、[実行と再現](kasumi-vector/RUN.md)の手順で必要なデータを生成します。計測用スクリプトの一部は同名の測定結果を更新するので、再計測には別の作業コピーを使ってください。
