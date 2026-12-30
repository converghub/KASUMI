# 第25稿　気液固の連成衝撃で、5つの発熱と3つの数値誤差をどこまで分けられるか

**外壁の熱流束を全時刻で測っても、液体内部の粘性発熱と、すべり面の摩擦発熱は分けられません。** このモデルで機械的な条件と波面のセル内位置が既知なら、外壁での2回の測定、内部のすべり面の片側での1回の測定、数値計算による総量の計4値から、8項をすべて復元できます。測定値ごとに許容誤差を与えたとき、各項に生じ得る最大の誤差も求めました。

[英語論文（22ページ）](../../output/pdf/impact.pdf) · [編集用原稿](../../papers/impact.typ) · [論文の節と Lean 宣言の対応表](claims.tsv) · [検査入口](roots.txt) · [監査記録](audit.txt)

## どんな流れを解いたか

気体中を進む平面衝撃波が、有限の厚さの液層に当たり、次に液層を通った衝撃波がせん断変形する固体に当たります。気液面と液固面は軸方向に移動します。2回の反射はそれぞれ圧縮・無反射・膨張のいずれにもでき、計9通りを構成できます。固体側の縦波速度は界面速度より大きく取ります。観測は原則として液層の反射波が最初の界面に戻るまでです。

- 入射波が指定点を通るときの実験室系の上流マッハ数 $M\ge 0$、衝撃波から見た上流マッハ数 $N>1$、せん断に伴う符号付き渦度 $\Omega$ を独立に指定できます。指定点で波面の下流側の渦度は、上流側の渦度と密度比の積です。低マッハ数の指定は、衝撃波の相対速度を音速以下にできるという意味ではありません。[構成定理](../../proofs/formal/ImpactRealize.lean#L48)
- 三次元の箱をすべり面で2領域に分け、各領域で2成分を重ねます。気体・固体では同じ状態を複製し、液体では両成分に逆向きの相対運動を与えます。全量は両領域・両成分の和です。液体の膨張扇内では粘性をゼロとし、横方向だけに熱を伝えます。こうした構成則と幾何を限定して解析解を作っています。
- 質量、運動量、全エネルギーの弱形式に加え、熱収支には始終端と外面の積分を残しています。固体の変形勾配に関する保存式を流体側へゼロ延長するときは、液固面に集中する項も計算します。[力学](../../proofs/formal/ImpactActualHeat.lean#L44) · [熱収支](../../proofs/formal/ImpactBoundaryWeak.lean#L43) · [固体](../../proofs/formal/ImpactPiola.lean#L37) · [物質の輸送](../../proofs/formal/ImpactTracer.lean#L18)

## 一つの式で何を区別したか

熱エネルギーの増分を $\Delta U$、外向き熱エネルギー流出量を $\Phi$、可逆な圧縮仕事を $C$ とします。連続場では $\Delta U+\Phi-C=H$ です。指定の数値測定で熱エネルギーの増分を $I_z$ と読むと、次の式が成り立ちます。

$$
R=I_z+\Phi-C=\underbrace{H_0+H_1+H_2+H_3+H_4}_{H}+X+Y+Z_e .
$$

| 項 | 計算する量 | 符号 |
|---|---|---|
| $H_0$ | 衝撃波での熱増加のうち、同じ最終密度まで等エントロピー圧縮したときの増加を超える部分 | 正 |
| $H_1$ | 液体の2成分の相対運動が抵抗によって失う運動エネルギー | 正 |
| $H_2$ | 液体内部のせん断による粘性散逸 | 正 |
| $H_3$ | 固体のせん断変形による粘性散逸 | 正 |
| $H_4$ | 液層内部のすべり面で接線力が散逸させる仕事 | 正 |
| $X$ | 始終端の波面セルで軸方向の運動量を平均したことによる見かけの熱増分の差 | 正・ゼロ・負 |
| $Y$ | 相対運動に対する後退オイラー法の時間離散化誤差 | 負 |
| $Z_e$ | 各時刻で補正の一部を残して反復を止めることによる誤差 | 負 |

符号は9–10節の測定法に対する結果です。すべての離散化でこの符号が成り立つとは限りません。熱収支が合うだけなら $\Phi$ と $C$ の両方に同じ定数を加えても判別できません。そこで始終端、各外面、仕事をそれぞれ場から積分しています。[連続場の証明](../../proofs/formal/ImpactBoundary.lean#L25) · [数値測定との接続](../../proofs/formal/ImpactBoundary.lean#L61) · [有限刻みでの上限](../../proofs/formal/ImpactHybridBounds.lean#L15)

## CAEでの使い方

**1．発熱の内訳を調べたい場合。** 液層の初期厚さの中点で、片方の成分について、すべり面から外壁に向かう熱流束を初期液体密度で割ります。気液面に波が当たる時刻を0とし、外壁で時刻 $t_0<0$ と0に $j_0,j_1$、すべり面の片側で $t_0$ に $j_s$ を読みます。初期相対速度の半幅 $w_0$、単位質量あたりの粘性発熱率 $f$ とすべり発熱率 $\ell$ は

$$
w_0^2=\frac{j_0-j_1}{1-\exp(2t_0)},\qquad
\ell=j_s,\qquad f=j_0-w_0^2-j_s .
$$

外壁だけでは $f+\ell$ までしか分かりません。論文の図1では粘性とすべりの組が $(0.40,0.10)$ と $(0.10,0.40)$ で、どちらも初期の外壁値は $0.70$ です。周期的な試験関数で外面流束をすべて積分しても、可逆仕事の時間積分や始終端の熱量を加えても、この曖昧さが残ります。[可能な全内訳](../../proofs/formal/ImpactBoundaryIdentify.lean#L47) · [復元式](../../proofs/formal/ImpactBoundaryRecover.lean#L45)

表3の復元行列を $G$、4値の独立な加法誤差の上限を $\varepsilon_k$ とすると、項 $j$ の最悪誤差は $\sum_k |G_{jk}|\varepsilon_k$ です。各行ごとに達成される上限で、全項が同時に最大になる保証はありません。すべり面の測定誤差は固体の推定値には伝わりません。外壁の測定間隔が短いほど相対速度の推定は誤差に敏感になります。[誤差の証明](../../proofs/formal/ImpactBoundary.lean#L81)

**2．波面のセル内位置が不明で、総発熱量だけを知りたい場合。** 2つの位置を独立に動かし、始端と終端のセルで見失う軸方向の運動エネルギーの最大値をそれぞれ $P_0,P_1$ とします。時間と反復の誤差の和 $L=Y+Z_e$ が既知なら

$$
R-H\in[L-P_0,L+P_1],\qquad
\widehat H=R-L-\frac{P_1-P_0}{2},\qquad
|\widehat H-H|\le\frac{P_0+P_1}{2}.
$$

この範囲の全値が実現し、一定値を差し引く補正の中で最悪誤差を最小にするものは一つです。表4の無反射の例では、物理的な総量が 7.258235、読み値が 7.223880、補正後が 7.248245、保証半径が 0.032298 です。単位はすべて無次元です。[区間](../../proofs/formal/ImpactBoundaryMinimax.lean#L30) · [最適性](../../proofs/formal/ImpactBoundaryMinimax.lean#L64)

## 条件を変えるとどうなるか

| 論文 | 別の問いとその結論 |
|---|---|
| 8節 | 連続場をセル平均したとき、各時刻で発生する見かけの熱は非負でも、始終端の差は両符号を取ります。入射波近傍では幅の1次に圧縮、3次に渦度の二乗が現れます。[符号](../../proofs/formal/ImpactCoarse.lean#L26) · [展開と剰余](../../proofs/formal/ImpactCoarseExpansion.lean#L62) |
| 14–16節 | 気体の状態方程式が未知なら、同じ力学的な跳躍に異なる衝撃波発熱が対応します。エントロピー生成まで等しい例が存在する幅の範囲と、温度を測って区別する位置を示しました。[発熱区間](../../proofs/formal/ImpactRange.lean#L37) · [しきい値](../../proofs/formal/ImpactEntropicFrontier.lean#L74) · [温度計](../../proofs/formal/ImpactEntropicStation.lean#L14) |
| 15節 | 別の有限体積法では、打ち切り履歴からの誤差保証に、連続場の熱増分に相当する観測、比較対象の履歴の存在、領域内での安定性、質量下限などが必要です。[条件付き保証](../../proofs/formal/ImpactStopped.lean#L50) |
| 17–18節 | 同じ実験で2界面の圧力を測る場合と、液体の密度を変えて再測定する場合は識別能力が異なります。[同じ圧力を返す密度](../../proofs/formal/ImpactEchoReceiver.lean#L84) · [誤差の次数](../../proofs/formal/ImpactCrossover.lean#L92) · [許容範囲](../../proofs/formal/ImpactGaugeInverse.lean#L35) |
| 19–20節 | 別の固体材料の実験では、波の両側で局所応答が一致しても発熱が一意に定まらない場合があります。曲面を平面衝撃波が横切る例は単一気体です。[固体](../../proofs/formal/ImpactCrystalWaves.lean#L42) · [曲面](../../proofs/formal/ImpactCurvedCrossing.lean#L46) |

**一般の三次元固気液連成方程式の完全証明と、任意の数値解に対する参照解不要の誤差保証は未達です。** この例の任意マッハ数の構成から、任意の初期条件、渦場、自由界面の変形や破断に対する存在・一意性は導けません。実装の実行速度、実験値との一致、Python区間演算の正しさも Lean の証明対象外です。関連研究は論文21節に記載しています。世界初という優先性は未確認です。

## 再現手順

[研究ディレクトリ](../../README.md)で Python 3.10 以上、Lean 4.19.0、指定リビジョンの mathlib を使います。同じ mathlib が準備済みなら `MATHLIB_PROJECT` にその場所を指定し、最初の行を省けます。組版には `typst==0.15.2` を使います。

```sh
(cd proofs && lake update && lake exe cache get)
python3 -B verify.py impact --list
python3 -B verify.py impact
python3 -B -c 'from check_records import HERE, check; check(HERE/"records/impact")'
python3 -B typeset.py impact
```

[対応表](claims.tsv)には節番号と節名、モジュール、完全修飾宣言名を記録しています。13の検査入口からたどる714ファイルの `#print axioms` 5,576件を、補題と共通の基盤も含めて対応づけています。複数の節で使う補題は代表の節に記載しました。[保存済みの監査](audit.txt)では、生成された補助宣言を含めた定理数は監査とカーネル検査の両方で9,211件、依存公理は `propext`、`Quot.sound`、`Classical.choice` です。記録の照合だけでは Lean を再実行しません。

表4は [CAE の設定](../../../kasumi-cae/solvers/impact.py) と [区間計算](../../../kasumi-cae/solvers/impact_core.py) を使った数値例です。次の手順で各区間の両端を小数6桁に丸めて表示できます。

```sh
cd ../kasumi-cae
python3 -B - <<'PY'
from solvers.impact import SPEC
from solvers.impact_core import evaluate
from solvers.impact_sensors import sensors

fields = "storage exterior work shock drag viscous solid slip total space time iteration measured corrected minimax_radius".split()
for index in (0, 2, 3):
    p = {a[0]: a[3] for a in SPEC["parameters"]}
    p.update(SPEC["presets"][index]["values"])
    p["sensor_noise"] = 0.001
    _, q, c = evaluate(p, sensors)
    print(SPEC["presets"][index]["name"])
    for key in fields:
        print(key, f"{float(q[key].lo):.6f}", f"{float(q[key].hi):.6f}")
    for key in ("viscous", "slip", "solid"):
        print("radius", key, f"{float(c['radius'][key].hi):.6f}")
PY
```
