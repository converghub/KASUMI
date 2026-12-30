# 第36稿　5回の読み取りで5種類の加熱と3種類の数値誤差を分ける

**収支のずれがほぼゼロでも、各誤差が小さいとは限りません。** 本稿の例では空間・時間・反復誤差の絶対値の和が約 $9.27\times10^{-4}$ でも、符号付きの和は約 $1.08\times10^{-21}$ です。停止条件を意図的に変えた比較計算を使うと、この相殺を検出し、各項に誤差幅を付けられます。

[英語論文（16ページ）](../../output/pdf/survey.pdf) · [原稿](../../papers/survey.typ) · [定理とLeanソースの対応表](claims.tsv) · [監査記録](audit.txt) · [検査の起点](roots.txt)

## 実務での使い分け

| 入手できるデータ | 読み取れる量 | 雑音に対する上限 |
|---|---|---|
| 指定した比較計算、反復なしの計算、時間刻みを半分にした反復なしの計算の3値 | 指定条件での空間・時間・反復誤差 | 各入力の絶対誤差に対する[行ごとの上限](../../proofs/formal/ImpactSurveyTarget.lean#L36)。各ステップで残差を初期値の半分以下に減らせば[一律約6.364倍以内](../../proofs/formal/ImpactPortWorst.lean#L57) |
| 2通りの幅で熱を測り、指定の比較計算を3回実行 | 5種類の積算熱と、全格子の3種類の数値誤差 | [混合方式の上限](../../proofs/formal/ImpactSurveyScans.lean#L77)は $\max(t+2t/p,\ 2t/p+16r)$ |
| 基準幅、拡張幅、形状を変えた3通りの観測域で熱を測った計5値 | 同じ8項。比較計算の出力は不要 | 幅の増分が基準の3倍なら[一律で $5t/3$ 以内](../../proofs/formal/ImpactSurveyScans.lean#L61) |

$t$ は熱の各読み、$r$ は比較計算の各読みの絶対誤差上限です。基準の軸方向半幅を $\ell$ とし、拡張半幅を $(1+p)\ell$ とします。理論上の混合方式は任意の $p>0$ に対応し、アプリの2種類の5値方式は $p=3$ です。値はすべてこのモデルで無次元化した量です。誤差同士が独立という仮定は使いません。

例えば $p=3$ で8項の最大誤差を $10^{-6}$ に抑えるなら、熱の各読みを $6\times10^{-7}$、比較計算の各読みを $3.75\times10^{-8}$ 以内にします。上限を伝える場合は測定誤差に加えてファイルへの書き出し誤差も含め、復元値の表示丸めを別に見込みます。

## 何を分けたか

基準の時空領域で内部エネルギーの流出と蓄積変化を合計し、可逆仕事を引いた熱の読みを $b_1$ とします。対応する開放セルの停止時の内部エネルギー増分を $I$ とすると、[8項の収支](../../proofs/formal/ImpactSurveyLedger.lean#L49)は次の形になります。

$$
b_1 + I = H+D+F+S+L+X+Y+Z,\qquad I=X+Y+Z.
$$

- $H,D,F,S,L$ は順に衝撃波、成分間の抵抗、液体粘性、固体粘性、界面の滑りによる積算発熱です。可逆仕事を求めるには熱力学モデルが必要です。外面の流束だけから衝撃波加熱は特定できません。
- $X,Y,Z$ は空間積分を中点則にした差、時間積分を後退オイラー法にした差、反復を有限回で止めた差です。[この比較問題では符号が順に負、正、負](../../proofs/formal/ImpactSurveyEvidence.lean#L44)です。反復残差の仕事だけでは、反復で経路が変わる効果を取りこぼします。
- [相殺の必要十分条件](../../proofs/formal/ImpactPortBlind.lean#L24)を導きました。厳密な内点条件の下では、各時間ステップで2回以上反復する任意の格子に対し、相対速度を調節して $I=0$ を実現できます。1ステップ・1反復の境は緩和時間を単位として $0.353092495<h_*<0.353092496$ です。同じ駆動条件と時間刻みで空間分割だけを倍にすると、[両方での完全相殺は起きません](../../proofs/formal/ImpactPortOutput.lean#L51)。

### なぜ5値が必要か

混合方式の候補は2つの熱の読みと任意の分割数・反復数の比較出力です。[物理的な実験を小さく変えられる内点](../../proofs/formal/ImpactCylinderRimPhysical.lean#L55)では、十分小さい $t,r$ と各比較出力の許容誤差 $r/m^2\le e_d\le r$ に対して、全候補を読んでも[上記の最悪誤差を下回れません](../../proofs/formal/ImpactDesignMinimax.lean#L53)。$m$ は層ごとの空間分割数です。次に測る量を逐次変えても、[最適上限を達成する最小の測定回数は5](../../proofs/formal/ImpactDesignFive.lean#L73)です。

この証明で使う中央の測定列は、早期終了時の余りを基準幅の熱の読みで埋めます。定理中の2種類の熱の読みがともに現れるという記述は、この補完済みの列に対するものです。実際に尋ねた測定だけを扱う結果は[第40稿側の別の定理](../../proofs/formal/ImpactHullAdaptive.lean#L47)です。個別の観測表で許される範囲と、全実験に対する最悪誤差は区別しています。付加情報や別の測定方式を使う問題では下限が変わり得ます。

## 再現手順

### CAEの計算と逆算

[アプリ](../../../kasumi-cae/README.md)の実行環境を用意し、`kasumi-cae/` から新規の出力先を指定します。次は相殺に近い例Aと長時間の例Bを作り、例Aの混合方式と3値方式を測定表だけで再計算する手順です。

```sh
python3 -B cae.py run arc --preset 5 --out build/survey-case-a
python3 -B cae.py run arc --preset 6 --out build/survey-case-b
python3 -B cae.py verify build/survey-case-a
python3 -B cae.py verify build/survey-case-b
python3 -B cae.py survey --table build/survey-case-a/arc-mixed.csv \
  --layers 4 --steps 8 --sweeps 2 --out build/survey-mixed-a
python3 -B cae.py verify-survey build/survey-mixed-a
python3 -B cae.py survey --table build/survey-case-a/arc-stops.csv \
  --out build/survey-stops-a
python3 -B cae.py verify-survey build/survey-stops-a
```

熱の5値方式では測定表を `arc-thermal.csv` に替え、混合方式と同様に復元先の分割数と反復数を指定します。例Bの指定は `--layers 1 --steps 1 --sweeps 1` です。3値方式では測定表の対象行が復元先を指定します。入力は16 KiB以下のUTF-8 CSVで、列順は `channel,duration,layers,steps,sweeps,value,abs_error` です。熱の行では格子の3列を空欄にします。

[合成データの生成](../../../kasumi-cae/solvers/arc_survey.py)、[比較セルの前進計算](../../../kasumi-cae/solvers/survey_grid.py)、[逆算と丸め幅](../../../kasumi-cae/solvers/survey_inverse.py)、[有理数での入力検査](../../../kasumi-cae/solvers/survey_exchange.py)、[同時成立の検査](../../../kasumi-cae/solvers/survey_cone.py)は役割が異なります。逆算にはより細かい格子の参照解や真の積算発熱を渡しません。例の生成には既知の解析的な場とモーメントを使います。

| 再現例 | 停止増分 $I$ | 熱5値の最大半径 | 混合5値の最大半径 | 停止3値の最大半径 |
|---|---:|---:|---:|---:|
| [A](../../proofs/formal/ImpactSurveyCancellation.lean) | $1.07806\times10^{-21}$ | $1.667\times10^{-10}$ | $1.667\times10^{-10}$ | $5.007\times10^{-12}$ |
| [B](../../proofs/formal/ImpactSurveyLong.lean) | $-0.0230306$ | $1.667\times10^{-9}$ | $1.667\times10^{-8}$ | $5.527\times10^{-9}$ |

最大半径は保存された復元値の丸め込みの上限を上向きに丸めています。3値方式では3誤差のみが対象です。例Bは1ステップの残差比が $4/5$ なので、残差半減を条件とする一律上限は適用せず、測定ごとの幅を使います。例Aと例Bはともに上限の実例です。最小性の証明に必要な厳密な内点条件は満たしません。

### Leanと論文

`research/` でLean 4.19.0と[記録](audit.txt)にあるmathlibのリビジョンを用います。既定は `proofs/` のLakeプロジェクトです。別の環境なら `MATHLIB_PROJECT` に対応するプロジェクトを指定します。

```sh
python3 -B verify.py survey --list
python3 -B verify.py survey
python3 -B -c 'from check_records import *; check(HERE/"records/survey")'
python3 -B typeset.py survey
```

最初のコマンドは依存関係と指紋の表示、2行目はLeanの検証、3行目は監査記録と定理名の照合、4行目はPython版 `typst==0.15.2` による組版です。監査記録には共有部分を含む894モジュール、名前付き定理6,036件、生成分を含む定理宣言10,350件があります。論文との対応は95モジュールの404宣言を示しました。末尾の `Supplement` は別に、移動領域の面積分、熱とエントロピーの収支などに使う41モジュールの199宣言を収録しています。

## 保証の条件と限界

- [三次元の連成解](../../proofs/formal/ImpactTrackingLensResult.lean#L48)は、平面衝撃波、円弧状の界面、せん断・圧縮する固体を含む構成例です。指定点の実験室マッハ数は0以上、衝撃波に相対的な上流法線マッハ数は1より大きく、同じ点の渦度は符号付きで指定できます。界面の任意の発展や任意形状の渦の相互作用を解く一般定理は残っています。
- 3誤差は連成解の熱収支に合わせた開放有限体積セルの量です。三次元の一般格子で圧力場・応力場・流体力の誤差を保証するには、縮約に伴うずれの上限がさらに必要です。
- [Leanの受理定理](../../proofs/formal/ImpactSurveyProtocol.lean#L99)は計画、理想測定の収支と復元、各測定区間に真の値が入るという `Faithful` 条件の下での上限を区別します。[7件の拒否例](../../proofs/formal/ImpactSurveyRejection.lean#L23)もあります。受理のみからセンサーの正確さ、Python実装全体の正しさ、表示丸めの妥当性は導きません。`compatible` も縮約した条件の同時成立を示す範囲に限ります。
- 先行研究と本稿の差は英語論文の第16節に記載しました。優先権の主張はしていません。
