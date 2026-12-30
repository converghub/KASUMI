# 第32稿　物性値が一部しか分からないとき、衝撃波による発熱をどこまで復元できるか

**衝撃波前後の状態を正確に測っても、発熱と可逆仕事の内訳が決まらない場合があります。** この稿では、固体内の複数の衝撃波に共通する熱力学的な物性則の一部が未知のとき、どの測定の組合せなら積算発熱量が決まるかを示しました。復元できる場合は、測定器間の誤差の相関を利用して最悪誤差を最小化できます。復元できない場合、測定の雑音をゼロにしても原理的な不確かさが残ります。

[英語論文（20ページ）](../../output/pdf/recovery.pdf) · [編集用原稿](../../papers/recovery.typ) · [定理とLean宣言の対応表](claims.tsv) · [監査記録](audit.txt) · [検証入口](roots.txt)

## どの状態を測ればよいか

入口と出口の比体積を $\tau_{\rm in},\tau_{\rm out}$、比エントロピーを $s_{\rm in},s_{\rm out}$ とします。このモデルの衝撃波加熱は、入口のエントロピーのまま出口と同じ比体積まで変化させた場合と、実際の出口の熱エネルギーとの差を使います。物性則を共有するための既知の係数 $\lambda>0$ を使うと、必要な比較状態は

$$
x=(\tau_{\rm out},\lambda s_{\rm in})
$$

です。衝撃波の両側を調べても、物性表でこの中間状態が抜けていることがあります。各観測窓について、そこを通過する質量を比較状態ごとに集計します。これが第3節の測度です。二つの窓の差を取る場合は符号付きの測度を使います。

| 判断したいこと | 証明した条件・帰結 |
|---|---|
| 物性表にない値を使わず定数項を作れるか | 同じ比体積かつ対象以上のエントロピーを持つ既知の状態で、エネルギーの下限を取ります。選んだ衝撃波では出口が必ずこの集合に入ります。[定理2](../../proofs/formal/ImpactPopulationObserved.lean#L37) |
| 測定途中で次の測定を変える方式で、目的の値が一意になるか | 選んだ測定経路上で、既知の範囲の閉包と実際に調べた物性点を除き、目的の測度が測定済み測度の線形結合と一致することが必要十分です。[定理3](../../proofs/formal/ImpactPopulationFreeze.lean#L56) |
| 測定計画を固定できるか | 一意に決まる経路なら、その窓と、調べた各点でのエネルギー値だけで、許容されるすべての物性則に使える復元式が得られます。[定理4](../../proofs/formal/ImpactPopulationDecoder.lean#L42) |
| 複数の測定に共通の雑音があるとき、最悪誤差をどこまで下げられるか | 測度の一致を保つ重みのうち、共通の雑音に対する感度の絶対値和が最小のものを選びます。名目の無雑音記録について、十分小さい雑音では両端を含む誤差区間を実際に達成できます。[定理5](../../proofs/formal/ImpactPriceOptimal.lean#L63)・[定理6](../../proofs/formal/ImpactPopulationMinimax.lean#L50) |

例えば目的の測度と手持ちの測度の違いが1点に集中していれば、その点の物性値が役立ちます。違いが曲線上に広がり、どの1点の質量もゼロなら、有限個の点検査では違いを消せません。新しい積算測定を設計する必要があります。

## CAEでの使い方

第11節の例で、衝撃波発熱量を $Q$ とします。2台の読みが

$$
Y_1=Q+e_1+e_2,\qquad Y_2=2Q+2e_1-e_2,\qquad |e_j|\le\epsilon
$$

なら、$(Y_1+Y_2)/3$ で $e_2$ が消えます。未観測部分に目的の測度が残る条件では、最良の誤差半径は小雑音で $\epsilon$ です。各計器の個別上限 $2\epsilon,3\epsilon$ だけを使うと $1.5\epsilon$ までしか保証できません。この例は相関の構造が既知の場合です。

移動する検査体積では、停止した計算のエネルギー増分を $I$、物理的な蓄積量の増分を $\Delta$、正味の外向き熱エネルギー流出量を $\Phi$ として

$$
I+\Phi=
H_{\rm shock}+H_{\rm drag}+H_{\rm fluid}+H_{\rm solid}+H_{\rm slip}
+X+Y+Z+W
$$

と書きます。5種類の発熱は、衝撃波、相間抵抗、流体粘性、固体粘性、界面すべりです。$X,Y,Z$ はそれぞれ空間離散化、時間離散化、反復打ち切りの符号付き誤差で、$W$ は可逆仕事です。誤差をすべて正の発熱として加算すると、この関係が壊れます。

物性の不確かさによる衝撃波加熱の半径を $h$ とします。$X+Y+Z=I-\Delta$、$|X-(I-\Delta)|\le r$、$|Z|\le s$ の下で、9項の中心からのずれは次の形を取ります。

$$
(d,0,0,0,0,u,v-u,-v,-d),\qquad |d|\le h,\quad |u|\le r,\quad |v|\le s.
$$

- 衝撃波発熱と仕事の推定誤差は互いに相殺します。空間誤差と時間誤差の和の半径は $s$ です。
- 各項の最大絶対誤差の最良保証は $\max(h,r+s)$ です。$h<r+s$ の場合、発熱計の改良だけでは最大誤差は縮まりません。[定理7](../../proofs/formal/ImpactPopulationOptimum.lean#L27)
- この範囲がちょうど実現可能集合になるのは、復元条件が成り立ち、名目の無雑音記録を再現する小雑音の物性モデルと、上記の数値誤差の制約だけを組み合わせた場合です。個々の離散化法は数値誤差に追加の制約を課し得ます。
- [定理8](../../proofs/formal/ImpactPopulationHistory.lean#L34)は、条件を満たす有限体積法と後退オイラー法について、停止時の計算履歴と安定性評価から $r,s$ を得ます。半離散解と完全収束時の軌道の存在、比較領域内に留まること、状態と時間への依存の上限、一方向の増幅率、質量下限などの根拠が必要です。離散内部エネルギーは全エネルギーから運動エネルギーを引いた量です。弾性エネルギーを含む変数で熱エネルギーを比較する場合は、その分を別に扱います。

## 曲面を含む独立の積分検証

[第12〜13節](../../proofs/formal/ImpactArcProfile.lean#L51)は、平面衝撃波、軸方向流速のせん断による渦度、表面張力のある円筒状の気液界面、すべる変形固体を組み合わせた厳密解です。指定点での実験室マッハ数は任意の $M\ge0$、衝撃波から見た上流法線マッハ数は $N>1$、上流の渦度の第3成分は任意の実数です。有限の観測時間で5項がすべて正になります。

| 計算の段階 | 保証 |
|---|---|
| [級数を有限項で打ち切る](../../proofs/formal/ImpactArcProfileRelative.lean#L52) | $b\ge30$ のとき、平均の項数を $\lfloor b/2\rfloor$、各逆正接の項数を $\lfloor b/4\rfloor+2$ とすると、他を厳密に計算する条件で、下側液体の面積、液体・気体それぞれの音速積分、全断面の逆音速積分の相対誤差は各 $2^{-b}$ 以下です。 |
| [係数と平均の計算を丸める](../../proofs/formal/ImpactArcProfilePointAccuracy.lean#L22) | 点入力かつ $80\le b\le1024$ では、$K^2$ の丸めと対数級数の整数漸化式を含む2種の平均の区間端を使っても、外側の式を厳密に評価した両相の音速積分は上と同じ相対精度です。 |
| [区間入力で計算する](../../proofs/formal/ImpactArcProfileEnclosure.lean#L27) | 外向き丸めと平方根・対数が所定の包含性を持ち、正値性などの検査を通る場合、同じ入力に由来する9個の断面量が同時に各区間に入ります。各区間 $[l,u]$ の中点は $l>0$ かつ $2^b(u-l)\le2l$ なら[相対誤差](../../proofs/formal/ImpactArcProfile.lean#L22)が $2^{-b}$ 以下です。 |

断面の9量は音速分布の係数、最小音速、面積、積分値です。前半の熱収支9項とは別です。物性則や入力に由来する不確かさと、積分計算の精度を切り分けるための検証です。

## 適用範囲と先行研究

前半は有限個の滑らかなグラフで分けられた三次元の連成解を与え、場、界面、熱力学状態の既知範囲、衝撃波以外の4種類の発熱を固定します。物性則は比体積とエントロピーについて滑らかで、圧力・温度の正値性と狭義の曲率条件を満たすものに限ります。物性の点検査は正確としています。**参照解を別に計算せず復元できることと、必要な物理量が1本の計算履歴だけから得られることは異なります。**

一般の三次元初期値から渦と衝撃波の散乱、未知の自由界面、任意の大変形や破壊を解く定理、場全体の誤差上限、Python実装自体の機械証明は含みません。第20節は衝撃波発熱の定義、最適復元、非定常問題の誤差分離、検証付き積分について一次資料10件を挙げています。優先性は未確定です。

## LeanとPDFの再現

研究用ディレクトリ `research/` で Git、Python 3.10以上、Lake、Lean 4.19.0 と固定版 mathlib を使います。対応環境を `MATHLIB_PROJECT` に指定済みなら最初の行を省けます。PDF作成には Python パッケージ `typst==0.15.2` を使います。

```sh
(cd proofs && lake update && lake exe cache get)
python3 -B verify.py recovery --list
python3 -B verify.py recovery
python3 -B -c 'from check_records import *; check(HERE/"records/recovery")'
python3 -B typeset.py recovery
```

[2つの入口](roots.txt)からの依存先は562モジュールです。保存済みの監査では `#print axioms` 4,052件、補助宣言込みの定理6,873件を照合し、利用公理は `propext`、`Classical.choice`、`Quot.sound` でした。コンパイル済み357モジュールを再利用した後、全体をカーネルで再検査しています。[対応表](claims.tsv)は本文に関係する127モジュールの606宣言を抽出したものです。`check_records` は記録と現行ソースの照合を行い、`verify.py recovery` はLeanで再検証します。

## 第18節の計算を再現する

同じリポジトリの [kasumi-cae](../../../kasumi-cae/) で Python 3.12.14 を使いました。[断面計算](../../../kasumi-cae/solvers/arc_profile.py)は有理数区間、[外向き丸め](../../../kasumi-cae/solvers/impact_interval.py)は平方根の整数比較や一部の対数で Decimal を使います。既存の回帰試験は `python3.12 -B -W error -m unittest tests.test_arc_core` です。

次の例を `kasumi-cae/` から実行すると、第18節の表5、表6と区間入力の例を検査できます。405桁の十進演算で元の関数を直接積分し、2種類のガウス・ルジャンドル求積の差と、断面計算の区間に入るかを調べます。求積法同士の一致は数値による照合です。相対誤差の判定には独立に区間の幅を使います。

<details>
<summary>表5と表6の再現用コード</summary>

```sh
python3.12 -B -W error - <<'PY'
import math
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from solvers.arc_profile import section
from solvers.impact_interval import I, precision

def run(omega, b):
    p = dict(radius=I(Q(7, 5)), shock_mach=I(3),
             curl=omega, variation=I(Q(3, 7)))
    with precision(b):
        return section(p, b)

def rule(n):
    for j in range(1, n + 1):
        x = D(math.cos(math.pi * (j - 0.25) / (n + 0.5)))
        for _ in range(16):
            a, p = D(0), D(1)
            for k in range(1, n + 1):
                a, p = p, ((2*k - 1)*x*p - (k - 1)*a)/k
            d = n*(a - x*p)/(1 - x*x)
            step = p/d
            x -= step
            if abs(step) < D("1e-399"):
                break
        else:
            raise ArithmeticError("Gauss node")
        yield x, 2/((1 - x*x)*d*d)

def direct(omega, nodes):
    R, s = D(7)/5, D(omega)/3
    K = (1 + s*s)*7/6
    a, b = -R - D("1.5"), D("0.5")
    def quad(l, h, f):
        return (h-l)*sum(w*f(((h-l)*x+l+h)/2) for x,w in nodes)/2
    def sound(x):
        return 1 - s*x/(1 + K*K*x*x)
    def top(z):
        return -b - (R*R - z*z).sqrt()
    def full(f):
        return R*sum(quad(a+(b-a)*i/24, a+(b-a)*(i+1)/24, f)
                     for i in range(24))
    area = 2*quad(D(0), R/2, lambda z: top(z)-a)
    low = 2*quad(D(0), R/2, lambda z: quad(a, top(z), sound))
    total = full(sound)
    return dict(lower_area=area, lower_weighted=low,
                gas_weighted=total-low, weighted=total,
                inverse_weighted=full(lambda x: 1/sound(x)))

with localcontext() as ctx:
    ctx.prec = 405
    orders = [list(rule(n)) for n in (208, 256)]
    assert all(abs(sum(w for x,w in ns)-2) < D("1e-388") for ns in orders)
    refs = {w: [direct(w, ns) for ns in orders] for w in (-2, 0, 2)}
    gap = max(abs(u[k]-v[k]) for u,v in refs.values() for k in v)
    assert gap < D("5e-323")
    print("gap", gap)
    for w, (_, v) in refs.items():
        print(w, [format(x, ".10f") for x in v.values()])
    singletons = 0
    for b in (80, 128, 192, 256, 512, 1024):
        ratios = []
        for w, (u, v) in refs.items():
            row = run(I(w), b)
            for k in v:
                q = row[k]
                assert q.lo > 0 and q.width*2**b <= 2*q.lo
                ratios.append((q.width*2**(b-1)/q.lo, w, k))
                if q.width:
                    assert all(q.lo <= Q(x[k]) <= q.hi for x in (u,v))
                else:
                    assert w == 0 and k in ("weighted", "inverse_weighted")
                    assert q.lo == Q(119, 25)
                    singletons += 1
        ratio, w, k = max(ratios)
        print(b, w, k, format(float(ratio), ".6f"))
    assert singletons == 12
    for b in (80, 1024):
        q = run(I(Q(1999, 1000), Q(2001, 1000)), b)["weighted"]
        assert q.width*2**b > 2*q.lo > 0
        print(b, float(q.lo), float(q.hi), float(q.width/(2*q.lo)))
PY
```

</details>
