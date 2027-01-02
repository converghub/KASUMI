# KASUMI CAE

流路に置いた物体の抗力を求め、格子を変えたときの差と、同じ格子で圧力を解き直したときに動き得る量を調べる。後者の一部には参照解を使わない上限がある。配管、伝熱、水槽、衝撃波についても、量ごとに根拠と限界を表示する。

![円柱を過ぎる流れ。上に答えの文、中央に煙と流速の立体の図、下に押す力、圧力差、抗力係数、揚力係数](docs/window.png)

## 最初の計算

Apple Silicon 搭載の Mac、macOS 14 以降、Metal コンパイラを含む Xcode、uv を使う。リポジトリ直下で実行する。初回は Python 3.12.14 と[依存パッケージ](requirements.txt)を取得する。ビルドはローカル署名で、アプリはこの作業ツリー内の計算コードと仮想環境を参照する。単体で移動させることはできない。

```sh
xcrun -sdk macosx -find metal
make cae
open output/Kasumi-CAE.app
```

1. 最初の画面の左で「流れが物を押す力」、右の下の帯で「丸い棒を流れが押す」を選び、「計算して見る」を押す（例題名は「円柱の基準試験 · Re 20」）。計算する前に条件を変えるときは「条件を決めてから」を押す。高さ 0.41 m の流路に直径 0.1 m の円柱を置き、入口の平均速度を 0.2 m/s とする。例題名の Re 20 は円柱直径が基準で、物理量一覧の Re 164 は流路の水力直径 0.82 m が基準。計算中は進み具合を表示する。
2. 図の上の文に、計算した力を身近な重さに直した説明が出る。右上の「条件を変える」で条件の欄を開く。「かんたん」では形、流体、速さ、大きさ、細かさを動かし、「くわしい」では全項目を数値で入力する。「この条件で計算」を押すと別の記録が増え、元の結果は残る。
3. 結果の「検査」で抗力係数・揚力係数・前後の圧力差を[DFG の基準値](https://wwwold.mathematik.tu-dortmund.de/~featflow/en/benchmarks/cfdbenchmarking/flow/dfg_benchmark1_re20.html)と比べる。「誤差保証」では圧力補正に由来する分だけを調べる。格子・境界・モデルを変更しても同じ保証が使えるかは、各量の定義による。
4. 「格子を3段階で比較」を選び、同じ形状・流体条件で量ごとの変化を見る。途中で計算規模の上限に達した場合は分割数や局所細分を下げる。格子間の差は連続解までの誤差上限にはならない。
5. 左のメニューの「履歴」から以前の計算を開ける。「保存する」の「結果一式」で入力、指標・検査の CSV、場の配列、計算記録を保存できる。形状ファイルも含むため、配布前には中身を確認する。

計算は端末内で実行する。通常の保存先は `~/Library/Application Support/KASUMI CAE/Runs`。`make -C kasumi-cae run` ではローカルサーバーをブラウザーで開き、`kasumi-cae/build/runs` に保存する。アプリを閉じた後も保存データが残る。履歴から消した記録は、保存先の `Removed` に移るだけで、ファイルは消えない。

左のメニューの「論文」で、[研究論文の日本語の案内](../research/README.md)が別のウインドウに開く。24本の要点と図、日本語の解説、英語の PDF を読める。前のページへは ⌘[ で戻る。

## 図の読み方

「見どころ」を押すと、カメラが動きながら、その結果で見る所を短い文で順に説明する。15〜25秒で終わり、図に触れるか Esc で途中でも止まる。文に出る数値は結果の値から作り、後ろの渦のように結果にない物の文は出さない。「写す」から、説明の文つきの動画として保存できる。

形・色・動きは、保存した場か、同じ入力の計算し直しから作る。光・影・映り込みは描画で加えたもので、しぶきや泡は描き足していない。描画のための補間や再生は、力や検査の値に使わない。

| 表示 | 計算から取るもの | 見やすさのために加えたもの |
|---|---|---|
| 立体（物体のまわり） | 煙の筋は保存した速度をたどった線。間隔と濃さは流れで広がった分だけ変わる。物体のすぐそばは、有限要素の解を細かい格子で取り直した値を使う。赤紫は物体の後ろで回り続ける流れの範囲で、たどった線が流体の中だけで輪に閉じたときに描く。矢印は横向きも合わせた力の向きで、先は力の線が表面に当たる点 | 煙の濃さ。二次元の計算では奥行き方向に同じ流れを並べる。矢印の長さは一定 |
| 立体（管・板の間） | 染料の層は、入口に同時に入れた染料が一定の時間ごとに着く所 | 薄い層は実際より薄く描く |
| 立体（くさび） | 光る面の位置と角度、両側の圧力 | 奥行き |
| 立体（管を走る波） | 計算の全時刻から等間隔に取り出した値。白い輪は気体と一緒に動く | 管の太さ |
| 立体（気液固） | 式を細かい点で計算し直した値。保存した状態との差を `tests/test_screen.py` で確かめる。白い線は物と一緒に動く | 板の厚み |
| 立体（曲面の衝撃） | 波の前後の分布を細かい点で計算し直した値。保存した状態との差は値の範囲の 0.2% 未満。目印の線は、波面を通る瞬間にまっすぐになるように引く | 塊の手前の切り口の位置 |
| 水面 | 同じ入力で水槽を計算し直し、液体の割合を短い間隔で記録した動画。最後のコマが保存した場と 1.5/255 以内で一致しなければ表示しない。再生の速さは画面に示す | 水の濃さ、机と水槽の縁 |
| 平面・断面 | 標本点の値を通る三次補間。隣り合う四つの標本の範囲を超えない。筋は流れの向きに沿い、速い所ほど長い | 筋の濃淡。色の目盛りは筋を消した面に合わせてある |
| 起伏 | 平面の値を高さにした図。渦と衝撃波では計算の全時刻から等間隔に取り出した値を再生する | 高さは値の範囲に合わせて伸ばし、格子の段は等値線に沿ってならす |
| 粒子・流線 | 保存した速度を二次のルンゲ・クッタ法でたどる。粒子の速さの比は流速の比に等しい | 絶対の速さは見やすい倍率に直してある |
| 比べる | 二つの結果を同じ縮尺・色の範囲・視点で上下に並べる。大きさが4倍以上違うときだけ縮尺を分け、下の図に「縮尺は上と別」と書く | — |

配色は明るさが一様に増え、正負のある量だけ二色に分ける。断面、背景、グラフの色は照明を受けず、目盛りの色と同じになる。

拡大は ⌘ とスクロール、移動や回転はドラッグ。⌘K で例題、履歴、操作を探せる。図は PNG、動きは MP4、数値は CSV で保存できる。例題の絵も計算結果で、`tools/pictures.py` で描き直せる。

## 精密解析と履歴

左の「精密解析」から、三相連成、観測値の照合、加熱の上下限を調べる画面を開ける。最初の画面で「三相連成」を検索して直接条件を選ぶこともできる。精密解析の左上の「はじめの画面」で戻る。画面を移ると、まだ計算していない入力は失われる。

同じアプリ内では両画面が計算履歴を共有する。「最近の計算」や「履歴」で三相連成の記録を選ぶと、その記録を精密解析で開く。再計算は行わない。加熱円柱の例題は最初の画面で分割数 5・1 段階、精密解析とコマンドで分割数 10 が初期値なので、計算結果を比べるときは格子条件も揃える。

## 物性表から加熱を絞る

最初の画面の「測定値から加熱を絞る」を開き、体積・エントロピー・エネルギー・圧力・温度の測定点を CSV で入れると、それらと矛盾しない全ての材料について、衝撃による加熱が入る範囲を求める。分数と根号のまま計算し、表示する桁では外側に丸める。測定点と条件が両立しなければ、範囲を返さずにそう表示する。「結果と証明を保存」には入力、証明書、範囲の表と Lean の検査用ファイルが入る。例は [examples](examples) の `thermo-*.csv`。

## 自分の物体を置く

「流れが物を押す力」の「自分の輪郭で」または「自分の立体で」を選ぶ。まず [lens.csv](examples/lens.csv) か [bevel.obj](examples/bevel.obj) で試せる。ファイルの座標は比率として使う。**回転前の外接箱の最長辺**を `size` でメートル指定し、中心・角度・三次元では奥行方向の位置と傾きも設定する。入口や壁に接しないように置く。角のある物体では表面と稜線の分割を独立に変更できる。

| 形式 | 読み込める範囲 |
|---|---|
| CSV / TXT / DAT | 外周順の x, y 二列、3〜500 点、128 KiB まで。最初の点を最後に再掲可。自己交差・穴・複数輪郭は対象外 |
| STEP / STP | 外部参照や密閉した空洞を含まない一つのソリッド、5,000 面以下、24 MiB まで |
| STL / OBJ | 単一の閉じた立体。向きのそろった三角形 4〜3,000 枚、24 MiB まで |

細い隙間、薄い形状、微小な辺は格子生成に失敗する場合がある。CAD アセンブリ、可動部品の接触や任意の乱流外部流はこの計算の対象外である。

## 未達の条件を再計算する

定常流・配管・伝熱・衝撃波・水槽には、CLI の `run --refine` がある。物性、物体形状、測定位置、出力時刻、合格基準を保ち、分割や数値解法を変える。例えば `kasumi-cae` で次を実行する。保存先は新しいディレクトリを指定する。

```sh
make all
build/runtime/bin/python cae.py run aero --set levels=0 --refine --out build/dfg-retry
build/runtime/bin/python cae.py verify build/dfg-retry
```

`attempt-00` が初回計算。各試行に入力、結果、検査記録を残す。`refinement.json` の `final` が最後の試行、`passed` が合否を示す。全候補が未達なら終了コード 1、解析不能や記録の不整合は 2。初回から合格すれば再計算しない。指定しない場合は従来どおり一つの条件を計算する。

三次元の物体まわりでは格子数を超えた場合に限り、表面から離れた場所で要素寸法を速く変えて再生成する。24,000 要素の上限は維持する。水槽の `substeps` は出力の間を最低何分割するかを指定する値で、1、2、4、8、16 から選ぶ。古い入力は 1 として読み込む。[117 件の判定と限界](evidence/refined/README.md)を参照。

## 結果をどう使うか

| 解析 | モデルと主な量 | 確かめること |
|---|---|---|
| 流体力 `aero` | 二・三次元、定常・非圧縮の層流。圧力と粘性による力、係数、圧力差 | 弱形式の反力と表面応力の積分の差、[逆流](docs/outlet.md)、[補正量の丸め](docs/moment-check.md) |
| 配管 `pipe` | 円管、平行平板、正方形ダクト、同心二重管。圧力損失と水動力 | 発達した層流の理論値との差、流量の保存。ポンプ効率は含めない |
| 伝熱 `thermal` | 定常速度場を使った移流拡散。加熱壁、熱流束、粘性発熱 | 熱収支、二次要素内の極値、既知の分布との差。温度による流れの変化は扱わない |
| 自由水面 `water` | KASUMI Transport による三次元の密閉水槽と漂流体。水位、右壁荷重・作用高さ | [圧力補正とセル内の液体配置の不確かさ](docs/water.md)、静水・定在波・水柱崩壊との比較 |
| 気液固 `impact` | 気体・液体・固体の層を通り抜ける衝撃。加熱の内訳と、センサー値からの逆算 | 五つの加熱項の収支と区間演算による上限。値は無次元 |
| 曲面の衝撃 `arc` | 曲がった気液界面と、固体との滑り面を横切る衝撃。加熱の合計が取り得る範囲 | 同じ圧力・温度・流れを与える材料の間で、加熱だけが変わる幅。固体の安定性を保証できる時間。値は無次元 |
| 衝撃波 `shock` | 理想気体。くさび、衝撃波管、渦との干渉。圧力、荷重、等エントロピー圧縮からの超過 | [対照計算と格子依存性](docs/shock.md)。渦の熱量差は細分で符号が変わり、増減の判定を保留 |
| 気液固 `impact` | 有限厚の液層と変形固体。波の伝播と二つの界面での反射、五つの加熱 | [同じ圧力で異なる発熱が可能な条件](../research/records/impact/README.md)、滑り面で追加測定する効果 |
| 曲面連成 `arc` | 円筒面を横切る衝撃波と移動観測域。表面張力の仕事、渦、固体のせん断 | [許される熱量の組合せ](../research/records/realization/README.md)、比較計算の空間・時間・反復誤差 |

流体力・配管・伝熱の流れには二次速度・一次圧力要素を使う。線形系の自動選択では二次元に連立直接法、三次元に圧力 Schur 補行列の GMRES を使う。二次元は GMRES にも切り替えられる。三次元はメモリ使用量を抑えるため連立直接法を選べない。保存した面流量と、二次要素を厳密に積分した面流量を区別し、重み付き射影と反力への寄与を再検査する。[第19稿](../research/records/force-write/README.md)の例では、流量の誤差を小さくしても抗力の対流項が正しい丸めから外れる。

各モデルの全検査を通った場合も、保証は表示された量と仮定に限る。全マッハ数の固気液連成問題を一つの系として解く機能、格子や物性を含む総誤差の一括保証、実機での設計認証には達していない。[検証データと未達条件](evidence/README.md)を参照。

## 省略した変形の誤差を調べる

[次数と刻みの比較画面](../research/records/spatial_result/spatial.html)を保存して開くと、8条件で保持成分と省略方向の残差、5熱、体積比、渦度、水面の曲がりを確認できます。せん断の最高次数が低いと、時間刻みを細かくしても誤差を十分に抑えられない場合があります。

`kasumi-cae` で次を実行します。全条件の再生成、個別条件の実行、保存済みの全補間区間に対する上限の再計算を順に行います。単独の計算にMetalは不要です。

```sh
make setup
build/runtime/bin/python -B -m solvers.spatial_run --study --out build/spatial
build/runtime/bin/python -B -m solvers.spatial_run --degree 15 --steps 32 --mach 2 --end 1/32 --out build/spatial-single
build/runtime/bin/python -B -m solvers.spatial_run --verify build/spatial/spatial.json
open build/spatial/spatial.html
```

`--degree` は3以上、`--steps` は1以上です。`--mach` は入口の初期衝撃マッハ数で1以上、`--end` は正の無次元時間で、ともに分数表記を使えます。上限を確認できない条件はエラーになります。空間の次数、時間の分割、終了時刻を別々に変えてください。

各相が共通の変形をする無限次元のせん断・伸縮モデルが対象です。5熱は指定した散逸経路と入口の法則に基づきます。[第117〜128節の証明と計算の境界](../research/records/spatial_result/README.md)に、付加慣性、区間演算、内部衝撃波や各相の独立運動への制約を記載しました。

## 三次元の材料変形と熱量の誤差を調べる

[計算済みの画面](../research/records/free_result/affine.html)を保存して開くと、材料断面、時刻、視点と8条件を切り替えられます。中央の固体と水面の例では、最終時刻の固体とすべりの加熱量の差は約 $1.10\times10^{-6}$ です。状態全体の共通上限では大小を決められません。熱の式ごとに上限を計算すると、最も近いこの2成分も区別できます。

この計算はコマンドラインから実行します。下記は `kasumi-cae` での手順です。Arb の区間演算を使い、この例だけなら Metal は不要です。

```sh
make setup
build/runtime/bin/python -B -m solvers.material_run --study --out build/affine
open build/affine/affine.html
build/runtime/bin/python -B -m solvers.material_run --strength 0 --steps 64 --out build/ordinary
```

### 自分の形状で試す

入力は `[相名, 四つの頂点]` を並べた JSON 配列です。相名は `gas`、`liquid`、`solid`。頂点ごとに座標3個を整数または `"1/2"` のような有理数文字列で指定します。各四面体の体積と慣性積分は有理数で計算し、体積ゼロの要素と正の体積で重なる要素を拒否します。面や辺だけの接触は許されます。

```sh
build/runtime/bin/python -B - <<'PY'
import json
from pathlib import Path
from solvers.material_domain import skew_cells
from solvers.material_run import reference_mesh
Path("build/mesh.json").write_text(json.dumps(reference_mesh(skew_cells())))
PY
build/runtime/bin/python -B -m solvers.material_run --mesh build/mesh.json --wind 3/2 --end 1/8 --steps 64 --strength 1/16384 --radius 1/1024 --out build/custom
```

変形は全相で共有する $F(t)X$ です。形状を変えると慣性行列、体積、物質の配置が変わります。四面体を増やしても速度の自由度は9です。相の密度は気体1、液体2、固体3で、圧力係数は1/8、剛性は1です。速度勾配には初期回転があり、入口の相対速度は初期に風速から1/2を引いた値です。風速3/2で初期衝撃マッハ数2になります。入口が離れる側では衝撃加熱が止まります。内部を伝わる衝撃波の計算は含みません。

[数値記録](../research/records/free_result/affine.json)の `knots` は状態と傾きを $2^{48}$ 倍した整数です。各状態は行優先の変形勾配9成分、時間微分9成分、抗力・流体・固体・すべり・入口衝撃の積算値、可逆圧縮、供給の順です。`certificate` の誤差・体積比・渦度・率上限と `balances` の区間端点は $10^{-12}$ 単位です。`common_unresolved` と `unresolved` は共通上限・成分別上限で区間が重なる組の添字です。収支は元の式の差、補助蓄積、補助分を含めた差の順です。

計算の成否は初期条件と各区間の判定に依存します。行列式の下限、凸包での評価、許容半径への収まりを確かめられない場合は例外で停止します。これは物理的な破綻の証明にはなりません。保証対象と実装の対応は[検証記録](../research/records/free_result/README.md#三次元の変形を継続できる条件)を参照してください。

## 圧縮率を逆算し、複数の一致時刻を調べる

[加熱を比較する画面](../research/records/free_result/rebound.html)を保存して開きます。断熱変化を差し引いた内部エネルギーを $J$、累積発熱を $Q$ とします。符号が変わるのは差 $J-Q$ です。

1. 円筒では初期を除く一致時刻と計測誤差を入力します。セル数を変えると圧力の最大絶対誤差が変わります。体積の減少率は同じです。比熱比2、半径の二乗が $1+c(t-1)^2$、外圧が運動と整合する解に限ります。
2. 加圧と減圧を切り替えると、8〜256セルの反転時刻と5項の累積熱を比較できます。この実験の外圧は円筒の逆算式と異なります。8セル以外は時間刻みの比較までです。
3. 折り返し時刻を変えた粒子群では、一致しても符号の変わらない接点が現れます。例の「9粒子」を切り替えると、接点の分裂と消失を比較できます。

リポジトリ直下から次のコマンドで再現できます。

```sh
cd kasumi-cae
make setup build/pulse-refine.dylib
build/runtime/bin/python -m solvers.rebound --time 1.687807240304805 --error 0.0001 --cells 64
build/runtime/bin/python -m solvers.parcel_zeros 1 12 --width 1e-12
build/runtime/bin/python -m solvers.parcel_zeros 2 2 2 2 2 11 11 11 11
build/runtime/bin/python -m solvers.pulse_refine > build/pulse_refine.json
build/runtime/bin/python -m solvers.rebound_view > build/rebound.html
```

逆算には実現可能な時刻と測定区間の共通部分を使います。出力の端点は有理数です。測定区間が実現可能域から外れると停止します。下端の時刻1.5に達すると係数と圧力誤差に有限の上限がなく、上端を `null` とします。有限範囲の確定に通常の64ビットの二分法では足りない場合、最大512ビットまで細分し、符号または境界を判定できない場合は停止します。

粒子計算は等質量、共通の単位発熱率、比体積 $1+(t-s)^2$ を使います。各引数は正の折り返し時刻 $s$ です。初期を除く全零点を有理数の区間で返し、符号反転を `crossing`、接点を `touch` と区別します。単粒子の熱力学を使う例で、粒子間の運動量の交換は計算しません。画面の外圧試験には[保存した計算結果](../research/records/free_result/pulse_refine.json)を使用します。

## 外圧を変えて気液面を動かす

[断面と時系列を開く](../research/records/free_result/feedback.html)には HTML を保存してブラウザで開きます。**加圧**と**減圧**を切り替え、時刻1で外圧が元に戻った後の中心圧と液面を比較できます。断面を押すとセルの熱力学圧力、粘性を含む有効圧、体積を表示します。絶対誤差は同じ8セルの解を区間計算で囲った上限です。外圧から得る先験評価も画面下部に残しています。

`kasumi-cae` で `make setup` を実行してから、次のように再現できます。

```sh
build/runtime/bin/python -m solvers.feedback
build/runtime/bin/python -m solvers.feedback_certificate < build/feedback/feedback.json > build/feedback/limits.json
build/runtime/bin/python -m solvers.feedback_view
open build/feedback/index.html
```

### 保存時刻の間を区間で照会する

`solvers.feedback_view` は高精度で解き直した2ケースの係数と誤差上限を `build/feedback` に保存します。最初の生成に時間がかかります。以下はその後の照会で、積分の再実行はありません。

```sh
build/runtime/bin/python -m solvers.feedback_verified --out build/feedback --at 35/32
```

- `--at` は時刻0〜2の分数または有限小数です。出力の `interval` は整数の下限と上限で、どちらも `ticks`（10²⁰）で割った値を使います。`Q,H,K,p,P` は軸側から各8セル、`radius` は気液面半径、`bulk,drag,liquid,solid,slip` は5種類の累積熱です。
- 加圧時の中心セルの `p` は時刻35/32に [2.35486690615252563732, 2.35486690615252563742] に入ります。33時点をつないだ直線との差は0.0268788以上です。画面では保存値・直線補間・区間多項式の上限を別々に示します。
- 区間ごとの有理係数は `feedback_polynomials.json`、振幅と係数と上限の照合に使うダイジェストは `feedback_verified.json` にあります。前者はローカルで再生成します。時刻照会にはPythonの有理数演算を使います。
- 標準の8セルで外圧振幅が3/5と−3/10の場合に限定します。区間伝播の定理はLeanで証明済みです。係数生成と各区間の数値検査はPythonとArbを信頼します。[数表の条件と限界](../research/records/free_result/README.md#発熱の履歴と時刻補間の誤差)も参照してください。

### 任意の時刻歴と初期状態で走らせる

外圧だけを指定すれば内圧も運動に応じて変わります。以下は3層の気体と連続体の液体・弾性固体を使う例です。量は無次元で、仕事と熱量は単位角・単位軸長当たりです。

```python
from math import cos, sqrt
from solvers.feedback import Model

model = Model(cells=3, interior_masses=(0.2, 0.08), kappa=(0, 0.02, 0.015))
initial = ((0.5, 0.8, 1.1), (0.03, -0.07, 0.12), (0.05, 0.02, 0.025))
steps, rows = model.refined(
    pressure=lambda t: 0.1 - 0.4*cos(1.3*t),
    initial=initial, duration=0.5, steps=128,
)
print(steps, sqrt(rows[-1]["Q"][-1]), rows[-1]["heat"])
```

- `initial=(Q,H,K)` の各列は内側から順に並べます。各層の外半径を $r_i$ として $Q_i=r_i^2$、$H_i=r_i\dot r_i$、$K_i=p_i V_i^2$ です。軸の $Q_0=0$ を省き、$V_i=(Q_i-Q_{i-1})/2$ とします。全体積と各 $K_i$ は正で、$Q_i$ は正の狭義増加列にします。省略時は等体積・圧力1・静止です。
- `kappa` は気体の体積粘性係数で、一つの値またはセルごとの組を使います。`interior_masses` は気体内点の質量です。最外面には液体と固体の慣性が作用します。材質は `tube=Tube(...)` で変更できます。
- `pressure` は時刻から有限な外圧を返す関数です。全時刻の証明には連続微分可能性が必要です。例の負の外圧は外向きに引く荷重を表します。気体熱力学圧力は正です。指定の正弦二乗パルスは `model.run(0.6)` でも呼べます。
- `run` は固定刻みです。物理量の正値と有限性に加え、33観測時点の3収支を調べ、いずれかの残差がその収支のエネルギー尺度の $10^{-8}$ を超えると停止します。`refined` は刻みを半減し、連続する二つの成功した計算で観測時点の状態・圧力・仕事・熱などが許容差内に入るまで比較します。既定値は $|x-y|\le 10^{-7}\max(1,|x|,|y|)$、最大6回の再分割です。急変する入力には十分細かい初期刻みが必要です。
- これらは数値上の診断です。[統合定理と限界](../research/records/free_result/README.md#外圧と気体の相互作用)のうち、誤差上限の計算ファイルと操作画面は標準の8層・2条件専用です。形状を自由に変えた CAD 解析や気体の連続極限の保証は含みません。

## 円筒衝撃波と計測位置を調べる

[円筒の断面と5熱を見る](../research/records/free_result/annulus.html)。オフラインのHTMLで気体・液体・固体を切り替え、半径に沿った圧力や渦度、応力、発熱密度を調べられます。「最適位置」を押すと、液体の抵抗熱と粘性熱を応力差だけから分離する場合の最悪誤差が最小になる位置に移ります。上段は等面積の計測点で実際に復元した値、位置を動かす欄は公称形状に対する測定設計の比較です。

`kasumi-cae` で以下を実行します。単位角・単位軸長あたりの無次元量です。

```sh
make setup
build/runtime/bin/python -B -m solvers.annulus --mach 2 --time 1.25 --steps 512 --out build/annulus
build/runtime/bin/python -B -m solvers.annulus_view --out build/annulus
build/runtime/bin/python -B -m solvers.annulus_certificate < build/annulus/annulus.json
open build/annulus/index.html
```

相対法線マッハ数は1超、時刻は正、分割数は正の32の倍数を使います。区間の包含を確認できない場合はエラーで停止します。独立検算の `annulus_certificate` は上記の既定例用です。[証明と限界](../research/records/free_result/README.md#円筒衝撃波と加熱の識別)では、既定の保存値を直接保証する証明、センサー誤差の評価、数値積分の検査を区別しています。軸方向に一様な同心円の研究例で、CADで読み込んだ任意形状には適用できません。

### 任意の圧力差で液体と固体を動かす

`solvers.annulus_load.Tube` は正の内半径から半径方向の運動を解きます。入力は気体圧と外筒の符号付き法線応力の和です。引張を正に取ります。時刻、内半径の二乗 `Q`、内半径とその時間微分の積 `H` から荷重を返す関数を指定できます。

```python
from math import cos
from solvers.annulus_load import Tube

tube = Tube(reference=0.31, liquid_area=0.24, solid_area=0.09,
            liquid_density=1.5, solid_density=2.4, drag=0.8,
            liquid_viscosity=0.05, modulus=1.2, solid_viscosity=0.01)
def pressure(t, Q, H):
    return 0.13*cos(7*t) + 0.1*(0.3**2/Q)**2 - 0.15*H

rows = tube.evolve(pressure, [i/16 for i in range(17)], q0=0.30, speed=-0.08)
print(rows[-1])
```

`q` と `speed` は気液面の半径と速度、`energy` は半径方向の運動・弾性エネルギーです。外部仕事 `work` と3つの散逸 `drag, liquid, solid` は初期時刻からの積算値です。残差 `residual` はエネルギーの変化に積算散逸を加えて仕事を引いた値です。滑らかな圧力差で局所解と運動の一意性を証明した液固モデルを、浮動小数点で数値積分します。変更後の気体場は再計算せず、残差を解の保証誤差とはみなしません。

## 加速する衝撃波と棒を調べる

[保存した計算を操作する](../research/records/free_result/driven.html)場合は、HTMLを保存してブラウザで開きます。最上段で接触中の時刻を動かすと、衝撃波・気液面・液固面の位置と5項の積算熱が変わります。下のグラフと表は指定した終端の値です。圧力や渦度などの表示量を選び、衝撃波直後から気液面までの33点を調べられます。

`kasumi-cae` から次を実行します。計算コードと表示は単独で利用でき、デスクトップアプリのビルドは不要です。

```sh
make setup
build/runtime/bin/python -B -m solvers.driven --mach 2 --time 1 --steps 512 --out build/driven
build/runtime/bin/python -B -m solvers.driven_view < build/driven/driven.json > build/driven/index.html
build/runtime/bin/python -B -m solvers.driven_certificate < build/driven/driven.json
open build/driven/index.html
```

- 計算器のマッハ数は衝撃波から見た上流の法線速度と音速の比で、1より大きい値です。分割数は32の正の倍数にします。区間検査が成立しない場合は計算を止めます。
- 液厚は1/8、棒の基準長は1です。液圧や棒の体積比が正と確かめられないときは固液の解釈を保留します。弾性率、初期応力と4つの散逸係数は相似解に合わせて定めます。棒の係数比は1対2対3対4です。
- [Leanの証明と保存値の対応](../research/records/free_result/README.md#加速する衝撃波と変形する棒)を確認する `driven_certificate` は上記の既定例専用です。画面の値は表示丸めを含めた区間演算による評価です。証明した厳密多項式との照合と保存値7個の直接保証は別に記録します。

## 局所圧縮を含む水槽を調べる

[保存した65時刻の立体表示](../research/records/free_result/swell.html)では、視点を回転して水面と水中の球を追い、5項の累積加熱・可逆圧縮・収支残差を比較できます。下のコマンドは `kasumi-cae` で実行します。

```sh
make setup
build/runtime/bin/python -B -m solvers.swell --mach 2 --time 2 --steps 4096 --out build/swell
build/runtime/bin/python -B -m solvers.swell_view < build/swell/swell.json > build/swell/index.html
open build/swell/index.html
build/runtime/bin/python -B -m solvers.swell_gain --upstream 1 1 --downstream 1.99 2.01
build/runtime/bin/python -B -W error -m unittest tests.test_swell tests.test_swell_gain tests.test_swell_view
```

- 初期の相対法線マッハ数は1超で指定します。段数は64の正の倍数です。数値積分は固定刻みで、全段の端点で体積比と移動座標系のエネルギー上限を検査します。大きい刻みで失敗した場合は段数を増やします。
- [第46〜54節の証明](../research/records/free_result/README.md#局所圧縮と5種類の加熱)は局所的な圧縮・せん断・流体の横運動を含む指定の変形族を対象にします。マッハ2・時刻2の規定例で小数6桁に丸めた終端11成分について、場と熱の誤差上限をLeanで検査しました。上限は粗く、表示用の近似や任意の設定での数値精度は含みません。
- `swell_gain` は定速平面衝撃波を挟む渦度成分の下限・上限を両側で受け取ります。比熱比2、上流密度・音速1を仮定し、整数平方根で外向きに丸めます。上流がゼロを含む場合や、比の区間全体が1超3未満に収まらない場合は推定を拒否します。
- 画面下段は各時刻の入口速度を固定した気体の解析解です。水槽内を衝撃波が進む三次元非定常計算は含みません。

## 無限個の横変形が入口の圧縮に与える影響

[17時刻の比較画面](../research/records/free_result/mixed.html)から、水中の弾性球、自由界面、5種の累積加熱、誤差上限を確認できます。下のコマンドは `kasumi-cae` で実行します。

```sh
make setup
build/runtime/bin/python -B -m solvers.mixed --out build/mixed
build/runtime/bin/python -B -m tests.check_mixed build/mixed
build/runtime/bin/python -B -m solvers.mixed_view < build/mixed/mixed.json > build/mixed/index.html
build/runtime/bin/python -B -m solvers.mixed_grid build/mixed --out build/mixed/lake.vtk --frame 16 --cells 32
open build/mixed/index.html
```

既定値は初期相対圧縮マッハ数2、終端時刻1/32、512区間、表示5項です。`--mach 3/2 --time 1/48 --steps 128 --modes 4` のように変えられます。マッハ数は1超の有理数、区間数は16の正の倍数です。相対速度が圧縮側に保たれることを確認できないときは、区間を細かくするか、終端時刻を短くしてください。解が存在しても区間評価が広がりすぎることがあります。

- `mixed.json` は横運動を連成した計算と、横荷重とその測定を外した対照の両方を含みます。数値は小数部112ビットの整数端点です。`panels.jsonl` は全時間区間での検算用で、両方を一緒に保存します。独立検算は小数部192ビットです。
- `lake.vtk` は横運動を含む側の指定時刻の三次元格子です。`--frame` は0から16で、16が終端です。ParaViewで `phase` を選ぶと気体0、液体1、固体2が区別できます。格子点間の補間や描画誤差は節点の誤差上限に含みません。熱量は全体系の累積値です。
- 横方向の無限個の係数は、今回の入射で共通の振幅を持ちます。表示項数は観測場の打ち切りにのみ使い、入口の圧縮には全モードの質量を使います。体積保存の物質写像と入口での圧縮を扱う専用の実証例です。[モデル・証明・保証範囲](../research/records/free_result/README.md#追加慣性なしで無限個の流体モードを動かす)を参照してください。

## 追加慣性による水面の反転を調べる

[時刻と追加慣性を切り替えて比較する](../research/records/free_result/duo.html)と、二自由度の水槽で中央と端が逆向きに動く条件と、5項の区間と収支差を確認できます。表示は無次元です。[証明の対象と検証方法](../research/records/free_result/README.md#追加慣性を外せる条件と水面の反転)に、通常の物質質量だけを使える条件を記載しました。

```sh
make setup
build/runtime/bin/python -B -W error -m solvers.duo --alpha 0 --panels 512 --out build/duo
build/runtime/bin/python -B -W error -m solvers.duo_precision build/duo
build/runtime/bin/python -B -W error -m tests.check_duo_precision build/duo
make check-records
```

出力先には専用のフォルダを指定してください。最初のコマンドで計算した `duo.json` と `panels.jsonl` を使って全ステップを囲み、`precision.json` で三次までの端点評価を行います。圧縮側にあることを証明できない計算では三次評価を停止します。`make check-records` は追加慣性0、1、4、5の4条件を独立に検査し、比較用のJSONとHTMLを再現します。4だけ1,024分割、ほかは512分割です。三次元の固気液に共通の変形を与える研究例です。

## 連続時間で球の弾性と水面の動きを比べる

[水中の球の断面を開く](../research/records/free_result/medium.html)と、時刻と奥行きを変えられます。初めから変形のある水槽について、剛性があるときとないときで中央の水面の高さを比較します。局所的な圧縮による加熱と4つのモデル散逸、可逆圧縮、供給仕事、収支差を表示します。

```sh
make setup
build/runtime/bin/python -B -m solvers.medium --out build/lake
build/runtime/bin/python -B -m tests.check_medium build/lake
open build/lake/medium.html
```

`medium.json` に整数単位の区間、`panels.jsonl` に512ステップの区間と終点を保存します。独立検査には後者も必要です。出力先は専用のフォルダを指定してください。既存の同名ファイルを更新します。

この研究用CLIは三次元物質領域の変形を1つの振幅に制限します。[正則化した連続体の定理と検証範囲](../research/records/free_result/README.md#正則化した連続体の加速と継続)を参照してください。四面体計算とは異なる実証例です。表示した幅にはこのモデルを選んだことによる誤差を含みません。

## 四面体で固体の反作用を調べる

[三次元の実行例](../research/records/free_result/sweep.html)を手元で開くか、次を `kasumi-cae` で実行する。出力先には新しいフォルダ名を指定する。

```sh
make setup
build/runtime/bin/python -B -m solvers.sweep --out build/tank-sweep --controls --refine
open build/tank-sweep/sweep.html
build/runtime/bin/python -B -m solvers.sweep --case examples/receiver --speed 2 --steps 2 --denominator 128 --out build/tank-fast
```

* `--case` は既存の `coupled` の入力フォルダか `case.json`。球、回転した直方体、検査済みの単一立体ファイルを扱う。STEP、閉じたSTL・OBJは保存時の名前とハッシュを照合し、セル中心で相を決める。薄い部分、接触、分裂・合体を解像できない。規定の格子は高さ方向に4分割で球指定が8セルの立方体になる。
* 形状、格子、密度、剛性、抵抗、初期渦を読み込む。物性と初期渦の十進数は有理数に変換する。圧縮の入力は `--speed` で与える上流音速に対する入射速度で、局所的な衝撃波マッハ数とは異なる。時間刻みは `--denominator` の逆数、回数は `--steps`、全域の発熱による減衰の変化は `--gain` で指定する。従来の `shock_mach`、`bend`、`load_rule` と反復制御は使わない。
* `--controls` ではせん断剛性、初期渦、熱の帰還、入射速度を一つずつゼロにする。`--refine` では時間刻みだけを半減して終時刻をそろえる。どちらも任意指定で、同時使用できる。
* `sweep.json` は収支・上限・比較点、`fields.json` は終時刻の全変位・速度・体積比の上下端を含む。各整数端点を $2^{112}$ で割る。HTML は表示用で、各発熱源を対象材料の隣接要素に配分している。精度を検査するときは整数端点を使う。

[Leanで証明した範囲と再現手順](../research/records/free_result/README.md#共有四面体格子で固体を加速させる)を参照。これはCLIから使う研究用ソルバーで、誤差は同じ格子・手順の厳密な離散解との比較。気体の入口に局所的な圧縮波を置き、内部の衝撃面や界面の破断は追わない。

## 材料則の安定性とセル内の誤差を調べる

[4つの試験を図で操作する](../research/records/free_result/material.html) · [数式と先行研究の比較](../research/records/free_result/README.md#伸長による不安定化と誤差保証)

既存の材料則の検査と、候補の材料則での誤差保証を別のコマンドで実行する。いずれも研究用で、通常の流体解析に用いる材料則は変わらない。実行場所は `kasumi-cae` で、`make setup` の後に使える。

```sh
build/runtime/bin/python -m solvers.material --axial 6 --lateral 1 --step 1/8 --probe 1/16 --noise 4/9
build/runtime/bin/python -m solvers.material_cells
```

* `material` の `minimum` が正なら軸対称伸長で強楕円性がある。軸方向が横の2倍でゼロになり、超えると負になる。軸伸長と横伸長、剛性と圧力係数が入力に従うのは `material` 欄。法線力差は単純せん断の較正値である。`benchmark` 欄は固定の材料と予伸長を使い、格子幅・測定条件・周波数を変えられる。上の条件では二つの測定区間が一点で接し、識別できない。
* `material_cells` は改良した4次同次の弾性則を使い、セル内の速度・変形勾配・体積比の重み付き二乗誤差積分を評価する。`lower` はエネルギー積分の下限、`error_bound` が誤差積分の上限である。観測条件の矛盾を二つの必要条件で検査する。通過しても場の存在は保証しない。
* 既定例の `demo.samples` は比較用の既知データ。自分の格子では、[各項目の定義](solvers/material_cells.py)に合わせたJSON配列を `--stdin` で渡す。各数値は文字列で、`W,A,J` は速度3成分・変形勾配9成分・行列式の積分。平均値を使う場合は基準体積 `m` を掛ける。基準勾配 `F` は正の有理数 `j` で `j³ = det F` を満たすものに限る。Lean の一般定理は実数を扱う。
* 測定された積分値と全エネルギー上界が実際に正しいことを前提とする。数値解だけから真の積分値が得られるとは限らない。計算値をそのまま真値の観測として流用すると連続体の保証にはならない。

次の手順は、規定例から入力ファイルを取り出して再計算し、同じ入力からLeanの定理を生成する。

```sh
build/runtime/bin/python -m solvers.material_cells |
  build/runtime/bin/python -c 'import json,sys; print(json.dumps([c["input"] for c in json.load(sys.stdin)["cells"]]))' > build/material-input.json
build/runtime/bin/python -m solvers.material_cells --stdin < build/material-input.json
build/runtime/bin/python -m solvers.material_cells_lean --stdin < build/material-input.json |
  cmp - ../research/examples/material_measurements.lean
build/runtime/bin/python -m solvers.material |
  build/runtime/bin/python -m solvers.material_lean | cmp - ../research/examples/material_record.lean
```

任意入力を監査する場合は、生成した出力を `research/examples` に既存ファイルと重ならない新しい名前で保存する。例えば `my_cells.lean` なら `research` から `python3 -B verify_example.py my_cells` を実行する。入力を変えた結果で既定のLeanファイルを上書きすると、固定の試験条件に対する統合証明が成立しなくなる。生成だけでは検証は終わらない。統合監査の対象はリポジトリ内の規定例である。

## 三相の接触時刻と水面の位置誤差を調べる

[手元で開く解析画面](../research/records/free_result/horizon.html)では、時刻と断面を変えて、二方向にせん断を受ける水面と固体の膨張を確認できる。初期座標 $(0,1/16,1/16)$ の水面上の点が、速度誤差上限 $1/256$ と位置誤差上限 $1/512$ の両方に達する。

```sh
make setup
build/runtime/bin/python -m solvers.horizon_shear --rate 1 --time 1/2 --cells 16 --vtk shear.vtu
build/runtime/bin/python -m solvers.horizon --mach 3 --sound 1 --time 1/4 --vtk boxes.vtu
build/runtime/bin/python -m solvers.horizon --mach 3 --sound 1 --time 1/3
```

二箱の初速は指定したマッハ数と基準速度の積。例では液体の初期音速を使う。速さ3では時刻 $1/3$ に接触するため、速度を一つに限る条件はそこで破れる。表面の接触だけを許す場合はその時刻を含められる。接触を越えて続ける候補については、両面の中心で時空間の連続微分可能性を仮定した。衝突後の応答は計算しない。

[証明の条件と再生成手順](../research/records/free_result/README.md)に従って、二重せん断の JSON を `python -m solvers.horizon_lean` に渡すと Lean の検査対象を生成できる。`make check-records` が規定例と解析画面を再生成して照合する。Lean のカーネルによる検査は `research` で `python3 -B verify_example.py free_result` を実行する。誤差保証は物質座標での実数補間に対するもの。VTU の丸めは対象外で、既存の出力ファイルは上書きしない。

## 固体のせん断弾性が水面と衝撃波入口に及ぼす影響

[実証例](examples/receiver/case.json)は水面をまたぐ弾性球と気体渦を置き、右壁の受け面の速度から圧力と衝撃熱を決める。固体の弾性、流体、気液界面を一緒に解き、5種類の不可逆発熱を次段の減衰に戻す。既存の三相モデルと同じ形状データを使う独立した研究用CLI。水槽内部の移動衝撃面や、自由表面の分裂・合体を扱う機能はない。

```sh
cd kasumi-cae
make setup
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d build/receiver.XXXXXXXX)
build/runtime/bin/python -B -m solvers.receiver "$out/run" --compare
build/runtime/bin/python -B -m solvers.reaction_history "$out/run" --case examples/receiver
build/runtime/bin/python -B -m solvers.reaction_refinement "$out/run" --bits 96 --edges-only
build/runtime/bin/python -B -W error -m solvers.reaction_orbit "$out/run" --case examples/receiver
```

`fields.vtk` は ParaView などで開ける。基準セル中心の速度、圧力、水面変位、5種類の累積熱、最終1段の速度誤差上限を含む。`summary.json` に全段の総エネルギー上限と、同じ状態から1段だけ剛性を変えたときの差の下限を保存する。再検算は `trajectory.gz` と比較用の `witness.npz` を読む。初期状態から別々に走らせた4つの対照計算は参考値である。

`--case` は `coupled` の入力ディレクトリを指定できる。外部CADを使う場合は元の入力ディレクトリを再検算にも渡す。時間刻みの追加比較は球と直方体に限る。`--periods` は無次元時間0.5の区間数、`--gain` は熱による減衰の増加係数。移動受け面では既存の照射条件 `bend` と `load_rule` を使わず、反復は独自の停止判定を使うため `digits` も適用しない。`iterations` は各 Newton 反復内の CG 上限となる。

[計算値と保証範囲](../research/records/reaction_result/README.md) · [論文](../research/output/pdf/reaction_result.pdf)

`reaction_orbit` は初期状態から同じ格子と時間刻みの厳密離散解に対する誤差を各段で伝播し、5種類の累積発熱をそれぞれ区間として返す。[36段の保存結果](../research/records/reaction_result/orbit.json)では各面の速度・変位、セル熱の誤差、体積比、水面の法線変位、流体圧力、気体渦度、入口の衝撃圧を確認できる。空間・時間の離散化誤差は含まない。

## 固体から衝撃波への反作用を計算する

[駆動あり・なしを断面で比較](../research/records/reaction_result/echo.html) · [誤差上限と前提](../research/records/reaction_result/README.md#固体からの波が衝撃波を動かす) · [変形格子](../research/records/reaction_result/echo.vtk)

固体内部の応力源を熱で駆動し、水面、衝撃波、固体の接触面が動く様子を比較します。入射波は時間とともに変化する折れ線で、既定値は 2 から 9/4 まで増加します。初期の固体は圧縮され、水と気体は法線方向に静止し、水に横速度を与えます。衝撃波は一つで、三層の境界は平面です。以下を `kasumi-cae` 内で実行します。

```sh
make setup
build/runtime/bin/python -B -W error -m solvers.elastic_echo --cells 400 --gain 1 --beta 1 > build/echo.json
build/runtime/bin/python -B -W error ../research/records/reaction_result/echo_view.py build/echo.json > build/echo.html
build/runtime/bin/python -B -W error -m solvers.elastic_vtk --cells 400 --step 400 --gain 1 --beta 1 > build/echo.vtk
open build/echo.html
```

- `--wave '3,2,3,2'` のように2〜3の有理数をコンマで区切ると、時刻0〜1の等分点での入射条件を変えられます。両端の外は一定に保ちます。格子点と折れ点が一致する必要はありません。JSONとVTKの両コマンドに同じ条件を渡してください。非常に長い分数を組み合わせると区間演算の整数桁数上限に達して計算が停止する場合があります。
- `--gain` は熱を応力源に戻す強さ、`--beta` は温度がせん断緩和を変える強さです。0〜1の数または分数を渡せます。比較側は常に駆動率0で、熱結合係数を共有します。
- `--cells` は10〜2040の10の倍数です。時間刻みと各相のせん断特性線の格子幅はともに分割数の逆数です。VTKの `--step` は1から分割数までの整数で、既定は最終時刻です。
- `--cells 30 --wave '3,2,3,2'` では、駆動による波が衝撃波に追いつく時刻は0.74、場所は気体中です。表示の「04B」では、同じ計算の衝撃発熱差に[定理39](../research/examples/echo_gain.lean)を適用した結果を確認できます。元の直接差は「05」に残しています。
- `frames` は時刻ごとの位置・発熱・駆動仕事・残留熱、`change` は終端の符号付き差の区間、`reconstruction` は時刻間も含む復元誤差の上限です。`front` は質量座標で、実位置は水中でそのまま、気体内で `2*front-0.5` です。各ステップ末尾の `thermalSlab` は直前の1ステップを覆います。
- ParaViewで `echo.vtk` を開くと、層方向の解を押し出した六面体格子を表示できます。法線速度・圧力・横速度はセル中心の標本です。衝撃波をまたぐ可能性がある標本では両側を含む区間を出します。任意形状の三次元流れにこの誤差評価を適用することはできません。

## 圧力仕事と水面の高低を調べる

[水面の読みを入力する](../research/records/reaction_result/thermal.html#order)と、圧力仕事を含む計算で直接波・分裂波のどちらが候補として残るかを確かめられます。値と絶対誤差は無次元です。どちらも除外される場合や両候補が残る場合も表示します。画面を使うにはHTMLを手元に保存し、ブラウザーで開いてください。

```sh
make setup
PY=build/runtime/bin/python
"$PY" -B -W error -m solvers.thermal_order --cells 400 --surface-reading -0.53045 0.00009
"$PY" -B -W error -m solvers.thermal_piston --cells 400 --point 1/2 1/3 --profile 1/16
"$PY" -B -W error -m solvers.thermal_piston --cells 400 --gain 2/3 --intermediate 0.6005 --point 1/7 1/2
"$PY" -B -W error -m solvers.thermal_vtk --cells 400 --piston > piston.vtk
```

- `thermal_order` は中間伸びの全域と、分岐ごとに異なってよい熱帰還係数の全域を扱います。例では `measurement.not_excluded` に `direct` だけが残ります。実現可能性は別途確認が必要です。
- `thermal_piston` の `--gain` は0〜1で、既定値は1です。`--intermediate` は省略すると直接波、0.600〜0.601を指定すると分裂波です。どちらにも `all` を指定でき、端点と内部を合わせた区間を計算します。分割数は2〜2048です。
- `history` は各格子時刻の追加運動と5項の累積熱、`time_radius` は時間区間ごとの上下限の中点を使う場合の全時間での誤差上限です。`--point` と `--profile` には `meters` と `time_interval` が付き、格子外の時刻も指定できます。時刻が境界と一致した場合、`meters` は先に終わる区間を採用します。時刻0では最初の区間を使います。
- [三次元格子](../research/records/reaction_result/piston.vtk)は直接波、係数1、時刻1/16の表示用です。単位面積の両端面に相対運動を追加した平面三層モデルで、基準の衝撃波は固定しています。[収支・証明・誤差上限](../research/records/reaction_result/README.md#圧力仕事で水面の高低が逆転する)を参照してください。

## 熱帰還による渦度と加熱の変化を調べる

[解析画面](../research/records/reaction_result/thermal.html)はブラウザーだけで開けます。気体・水・固体の三層で熱帰還を有効にした場合と緩和率を固定した場合を比べます。「差」を選ぶと、衝撃波の上流・下流の渦度差、各層の横速度とせん断応力、時刻1までの5項の加熱差を読めます。

```sh
make setup
build/runtime/bin/python -B -W error -m solvers.thermal_rays --cells 400 --point 1/2 1/3 --profile 1/16
build/runtime/bin/python -B -W error -m solvers.thermal_vtk --cells 400 > thermal.vtk
```

- `--cells` は2〜2048。各層の長さと時間を同じ分割数で刻みます。`--point` は時刻・各層の左端からの正規化座標、`--profile` は断面の時刻です。いずれも0〜1の有理数です。
- `curl` は指定した断面にかかわらず時刻1/16の水中の衝撃波で計算します。格子の5点と緩和率の履歴から求めた二通りの上流渦度を `stencil` と `memory` に記録し、共通部分を圧縮後の伸長比で割って下流へ移します。
- [変形後の三次元格子](../research/records/reaction_result/thermal.vtk)は時刻1/16に合わせて16の倍数の分割数で出力します。両界面の横ずれと誤差半径を記録します。`vorticity_z_secant` はセル両端からの差分で、衝撃波の左右の渦度は全域の `omega_upstream` と `omega_downstream` です。
- この比較では追加の圧力仕事を止め、熱帰還によるせん断応力の緩和を調べます。[仮定・保証範囲・再現手順](../research/records/reaction_result/README.md#加熱は渦度をどう変えるか)を参照してください。

## 衝撃波と渦度を同じ格子で調べる

`kasumi-cae` から実行する。初期の水の横速度を3次エルミート補間し、せん断応力による固体の加速、反射、すべりと5種類の散逸を調べる。

```sh
build/runtime/bin/python -B -W error -m solvers.antiplane --cells 128 --point 1/2 -1/15 --grid-only
build/runtime/bin/python -B -W error -m solvers.antiplane_vtk --cells 128 --time 1/16 > antiplane.vtk
```

- `--cells` は初期波の分割数（2〜4096）。`--point` は時刻と物質座標。液固界面の座標0では両側の値を返す。`--grid-only` は指定格子のみで検査する。省略すると連続パルスの値と8〜128分割の比較も出力する。
- `grid.heat_enclosure` は格子誤差を含む各項の区間。`direct_minus_split` の区間がゼロを含まなければ、直接波と分裂波全域で差の向きが決まる。今回の128分割では全項で判定可能。支持体抵抗と2層の応力緩和を含む異方性モデルで、水槽の気液間抵抗とは異なる。
- [保存したVTK](../research/records/reaction_result/antiplane.vtk)をParaViewで開き、`vorticity_z` に着色すると水中の渦度が見える。表示時刻は $0<t\le1/2$。セル値は物質中心の標本、面上の散逸と時刻1の積算量は全域データに収録。横2方向に一様な層の直接波を表示する。補間誤差は固定した法線解に対するもので、表示用の直線近似や浮動小数点変換は含まない。

[ブラウザー用の三次元表示](../research/records/reaction_result/antiplane.html) · [計算結果](../research/records/reaction_result/antiplane.json) · [理論と保証範囲](../research/records/reaction_result/README.md#衝撃波が渦度を横切るときの5項の収支)

## 水面の観測から固体の波を識別する例

`kasumi-cae` から実行する。長さ・時刻・誤差はすべて無次元で、指定する読みは時刻1の水面の座標。

```sh
build/runtime/bin/python -B -W error -m solvers.release --point 2.05
build/runtime/bin/python -B -W error -m solvers.release --intermediate 0.6005 --surface-reading -0.52895 0.0000085
```

- `direct` は直接波、`split` は分裂波の例、`split_family` は中間伸び0.600〜0.601全域の区間。水深1の `--point` は物質座標を指定し、波面に重なると両側の候補を返す。
- `thin_layer` は水深0.5での到達時刻、気体衝撃波、希薄波、水面位置と積算散逸。`thin_surface` は全候補への予測値と誤差上限。`--intermediate` で例示を絞っても保証範囲は保つ。
- `--surface-reading` は水深0.5の水面位置と絶対誤差上限を受け取る。`measurement.not_excluded` は区間で排除できない候補。空なら両方に矛盾する。真の解がこの解族に含まれ、誤差が0.0000085以下と保証できるときに限り、`pattern_if_model_holds` で波の種類を判定する。上の例では `direct` となる。

[モデルと保証範囲](../research/records/reaction_result/README.md#圧縮固体の波と水面からの判定) · [保存済みの比較結果](../research/records/reaction_result/release.json)

## 平面衝撃波が水を通って固体に当たる例

```sh
build/runtime/bin/python -B -W error -m solvers.transmission --pressure 4
build/runtime/bin/python -B -W error -m solvers.transmission_fields
build/runtime/bin/python -B -W error -m solvers.transmission_fields --point 2 1/2 3/4
```

`kasumi-cae` から実行する。[平面問題の解説と数値](../research/records/reaction_result/README.md#固体に当たって戻る衝撃波)に物性と初期状態を記した。第1コマンドは1を超える入射圧力を受け取り、反射と透過を有理数の区間で解く。後の2コマンドは入射圧力4専用。点の指定は順に通過区間（1は固体到達前、2は水面への帰着まで）、区間内の進行率、物質座標。波面位置が確定しないときは、取り得る複数の状態を含む区間を返す。平面解の散逸と、三次元水槽で求める5種類の熱は別の量である。

## 固体の初速度を検査する

[三相立方体の初期適合条件](../research/records/reaction_result/README.md#界面の初速度から分かること)に対して、4つの速度測定からせん断微分の和の厳密な区間を求める。対象は共通物質写像と外圧を用いる連続体モデルで、固液界面か固体底面を選べる。

```sh
build/runtime/bin/python -B -W error -m solvers.traction_check examples/traction/start.json
```

[入力](examples/traction/start.json)は整数、小数、分数を文字列で指定する。各値の誤差と速度勾配の変化の上限は別途与える。例の `signed_interval` は `["31/32", "41/32"]` でゼロを含まず、初期配置を短時間でも時空間の C² 関数に延長できる解を排除する。ゼロを含む場合は `inconclusive` と表示し、解の存在は未判定となる。固定壁や別の粘性則にはこの判定を適用できない。

## 三相衝撃と測定の復元

「曲面連成」で「円弧と滑り面を横切る衝撃」を計算し、「八項の復元」を開く。**衝撃、成分間の抵抗、液体と固体それぞれの粘性、界面の滑り**による熱の5項に、比較計算の空間・時間・反復の符号付き誤差を加えた収支を調べられる。「気液固」と「曲面連成」は無次元で、形状と材料則を指定した別々の解族を使う。読み込んだ立体にこの証明をそのまま適用することはできない。

| 読みの組合せ | 復元結果 | 観測後に変えられるもの |
|---|---|---|
| 熱積分 2 ＋ 計算 3 | 8項 | 比較計算の層数、時間分割数、反復回数 |
| 熱積分 5 | 8項 | 同上。熱積分に使う5種類の観測域は固定 |
| 計算 3 | 数値3項 | 復元先は `target` 行で決まる。物理的な加熱5項はこの表だけでは決まらない |

「観測値と復元先を変更する」から[相殺の例](examples/arc-noisy.csv)を読み込む。対象の層数4、時間分割数8、反復回数2を指定し、「この読みで復元」を押す。合計がほぼゼロでも、[時間項の区間](../research/records/hull/README.md)は正の側にある。インポートした結果は独立した試算として「CSV と証明を保存 · ZIP」で保存する。元の計算を保存する「結果一式」とは内容が異なる。

観測表は16 KiB以下のUTF-8 CSV。読値と絶対誤差に十進数または分数を使い、同じ観測時間（$10^{-14}$ から100）の行を組み合わせる。復元先の層数と時間分割数はそれぞれ1〜100万、反復回数は1〜32。観測時の分割数や反復回数は測定方式が決める。行ごとに誤差を申告できる。[測定計画の最良誤差](../research/records/adaptive/README.md)にはその幅と候補の組合せに仮定がある。

### 元の流れ場を渡さずに復元する

以下は `kasumi-cae` 内で実行する例。通常の計算と検査を行い、以降は観測CSVだけを使う。

```sh
make setup
P=build/runtime/bin/python
D=$(mktemp -d build/measured.XXXXXX)
"$P" cae.py run arc --preset 0 --out "$D/arc"
"$P" cae.py verify "$D/arc"
"$P" cae.py survey --table "$D/arc/arc-mixed.csv" \
  --layers 4 --steps 8 --sweeps 2 --out "$D/mixed"
"$P" cae.py verify-survey "$D/mixed"
cat "$D/mixed/joint.csv"
"$P" cae.py survey --table examples/arc-noisy.csv --out "$D/noisy"
"$P" cae.py verify-survey "$D/noisy"
```

`recovery.csv` は直接の復元、`joint.csv` は全行が同じ物理状態に対応する条件を使った結果。後者の `abs_error` は保存した推定値の誤差上限、`minimax_lower` はどの推定法にも残る最悪誤差の下限を示す。下限が空欄なら未確定。整合性が保留なら上限は条件付きで使う。不整合のときは測定条件と読値を点検する。[不整合例](examples/arc-reject.csv)の計算は終了コード1になる。

### 物性表や速度差から調べる

「加熱範囲」では[物性表](../research/records/caloric/README.md)から、「速度差から推定」では[法線速度の低下量](../research/records/flux/README.md)から、衝撃波による不可逆な加熱を調べる。前者は比エネルギー、後者は熱流束を扱う。上と同じシェルで以下を実行できる。

```sh
"$P" cae.py thermo --table examples/thermo-known.csv --out "$D/thermo"
"$P" cae.py verify-thermo "$D/thermo"
"$P" cae.py flux --gamma 7/5 --rho 1 --drop 1 --mach 2 --out "$D/flux"
"$P" cae.py verify-flux "$D/flux"
```

各 `verify-*` は保存内容の検査を行う。これらのコマンドはLeanを起動しない。出力の `Proof.lean` は生成したソースなので、自分の測定表で使うときは[第40稿の再検査手順](../research/records/hull/README.md#手元で確認する)に従い、入力方式に対応する `hull`、`caloric`、`flux` のコンパイル結果を使う。測定精度、物性モデルの妥当性、計測器から入力までの対応は別途確かめる。

## コマンドで再現する

以下は `kasumi-cae` 内で実行する。`--out` は新規ディレクトリ。`--preset` は 0 始まりで、`models` から入力項目、単位、範囲、例題を取得できる。

```sh
make all
P=build/runtime/bin/python
"$P" cae.py models > build/models.json
"$P" cae.py run aero --preset 0 --out build/cylinder
"$P" cae.py verify build/cylinder
"$P" -m solvers.outlet_projection build/cylinder
"$P" cae.py run --case build/cylinder --set levels=2 --out build/fine
"$P" cae.py run aero --preset 4 --geometry examples/lens.csv --out build/lens
"$P" cae.py run aero --preset 5 --geometry examples/bevel.obj \
  --set surface_refine=1.5 --set edge_refine=3 --out build/bevel
```

`run` は全検査を通ると 0、結果を保存して未達があると 1、入力不備や計算失敗では 2 を返す。`verify` は `receipt.json` に記録したハッシュ、検査の集計、場の軸を確認する。定常流では二種類の射影を整数で再検査し、反力への寄与、伝熱では要素内の温度範囲も照合する。`same_sources` は手元のソースとの一致を別に示す。記録一式の真正性や PDE の再計算を保証する仕組みではない。

保存した定常流から `python -m solvers.outlet_projection` を実行すると、出口の逆流量が圧力補正を解き切ることでどれだけ変わり得るかを検査できる。`installed` が適用した場、`projected` が同じ節点と重みを使う厳密な離散射影の区間。両者とも入口断面積で規格化する前の無次元流量である。[第20稿](../research/records/simplex/README.md)に条件、式、照合結果を収録した。

- `make check` で保存データ、Lean 入力の再生成、独立検算、回帰試験を実行する。
- `make -k studies` で工学的な目標を調べる。未達の例を含むため、今回の一括実行は非ゼロ終了する。
- `make check-shock-lean MATHLIB_PROJECT=/absolute/path/to/project` で [衝撃波の研究ノート](docs/shock.md)の Lean 部分を検査する。ほかの証明は [research](../research/README.md) から再生する。
- ブラウザーの操作試験には Playwright と Chromium を使う。最初の画面は `python3 tests/ui_studio.py build/ui-studio` で試す。`--part` で八つの部分を個別に実行できる。精密解析には `python3 tests/ui.py build/ui-check`、三相連成と履歴の往復には `python3 tests/ui_coupled.py build/coupled-check`、速度差からの推定には `python3 tests/ui_flux.py build/flux-check` を使う。
- 別の場所の Chromium は環境変数 `CAE_CHROME` で指定する。三相連成と速度差の試験は `--browser webkit` でも実行できる。必要に応じて `CAE_WEBKIT` を指定する。
- リポジトリ直下で `output/Kasumi-CAE.app/Contents/MacOS/KasumiCAE --smoke DIR` を実行すると、アプリの中で円柱を計算し、画面と保存した図を DIR に残す。精密解析は `--analysis` を加える。三相連成は `DIR/Runs` に計算済みの三相連成の記録を用意し、`--coupled` を加える。
