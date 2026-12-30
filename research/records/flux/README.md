# 第27稿　衝撃波の前後の速度差から、加熱をどこまで絞れるか

**上流の圧力が分からなくても、材料の状態方程式、上流密度、法線速度の低下量が分かれば、衝撃加熱の範囲を厳密に決められます。** 理想気体または硬化気体の同じ状態方程式が衝撃波の両側で成り立つと仮定します。上流密度を $\rho>0$、法線速度の低下量を $u>0$、比熱比を $\gamma>1$ とおくと、単位面積・単位時間当たりの加熱量 $q$ は

$$
B=\frac{\gamma+1}{12}\rho u^3,\qquad B<q<3B.
$$

**両端は実現せず、内側はすべて実現します。** 上流の有効圧力を任意の正の値にできる場合、最悪の絶対誤差を最小にする推定値は一意に $2B$、その誤差の上限は $B$ です。さらに $q$ を正確に測ると、上流と下流の圧力、衝撃波から見た上流の法線マッハ数が一意に決まります。

[英語論文（10ページ）](../../output/pdf/flux.pdf) · [編集用原稿](../../papers/flux.typ) · [各節とLean宣言の対応](claims.tsv) · [監査記録](audit.txt) · [先行研究との比較](prior-art.md) · [一次資料と該当箇所](priority-sources.tsv)

## CAEでの使い方

例えば、同じ気体の衝撃波の両側から速度を読み、衝撃面の法線成分が $100\,\mathrm{m/s}$ 低下していたとします。上流密度が $1.2\,\mathrm{kg/m^3}$ で $\gamma=1.4$ なら、$B=240\,000\,\mathrm{W/m^2}$ です。

| 利用できるデータ | 判断できること |
|---|---|
| 密度・速度差・材料だけ | $240<q<720\,\mathrm{kW/m^2}$。推定値は $480\,\mathrm{kW/m^2}$、絶対誤差の上限は $240\,\mathrm{kW/m^2}$ |
| 加えて $q=360\,\mathrm{kW/m^2}$ を測定 | $q/B=1.5$。相対法線マッハ数は約 $1.48290$ |
| 加えて相対法線マッハ数を $2$ と指定 | $q$ は約 $454.374\,\mathrm{kW/m^2}$。上の $360\,\mathrm{kW/m^2}$ と同時には成立しない |
| $q=720\,\mathrm{kW/m^2}$ と報告 | 上端は極限なので、有限の圧縮衝撃では実現できない |

画面で表の2行目を試すときは、単位が W/m² のため、測定熱流束に `360000` を入力し、マッハ数を空欄にします。表の3行目と4行目はそれぞれ独立した条件です。

この判定を使うには、衝撃面の同じ位置、同じ時刻に対応する両側の値が必要です。二つのセルの速度差をそのまま使えるとは限りません。法線方向や上流・下流の選び方、測定誤差、物性モデルも確認してください。$B$ は $u$ の3乗に比例するため、例えば $u$ を1割過小評価すると、他の条件が同じでも $B$ は本来の72.9%になります。

### 何を「衝撃加熱」と数えるか

上流の気体を**下流と同じ密度まで等エントロピー圧縮**した状態を基準にします。上流を1、下流を2、衝撃波から見た上流法線速度を $V$、圧縮比を $r=\rho_2/\rho$、質量流束を $J=\rho V$ とします。上流の物理圧力 $p$ と材料固有の圧力シフト $p_\infty\ge0$ の和が有効圧力 $P$、圧力上昇が $d$ です。

$$
q=J\bigl(e_2-e(r\rho,s_1)\bigr)
=\frac{V}{r(\gamma-1)}\left(P+d-Pr^\gamma\right).
$$

ここで $e$ は比内部エネルギー、$s_1$ は上流の比エントロピーです。下流温度だけでは $q$ は分かりません。内部エネルギー流束の増加分 $(p+d/2)u$ には、可逆的な圧縮仕事も含まれます。気体を上流密度に戻してから比較する定義では、理想気体の場合に加熱流束が $r^{1-\gamma}q$ へ変わります。

## 証明したこと

$N=V/\sqrt{\gamma P/\rho}>1$ は衝撃波に対する上流の法線マッハ数です。実験室に対する流速のマッハ数とは区別します。$\alpha=2/(\gamma+1)$、$w=1-N^{-2}$ とし、$C_\alpha(w)$ を補正係数とします。

1. **上流を固定して衝撃を強くする場合**、[補正係数](../../proofs/formal/ImpactFluxLaw.lean) $C=q/B$ は圧力上昇 $d>0$ の狭義単調増加関数で、値域は $(1,3)$ です。基準の $B$ も変化します。
2. **速度差を固定して上流圧力を変える場合**、$B$ は一定です。[逆問題の定理](../../proofs/formal/ImpactFluxIdentify.lean)と[最悪誤差の定理](../../proofs/formal/ImpactFluxRisk.lean)により、実現可能な加熱流束の全範囲と、推定値 $z$ に対する誤差の上限 $B+|z-2B|$ が得られます。
3. **正の圧力下限がある場合**、[上端は変わります](../../proofs/formal/ImpactFluxLimited.lean)。$P\ge h>0$ なら、$y=h\gamma\alpha^2/(\rho u^2)$ として、強さの上限 $w_h=2/(1+\sqrt{1+4y})$ を含みます。厳密な加熱範囲は $(B,B C_\alpha(w_h)]$ です。$p_\infty>0$ で物理圧力を非負に限るときは $h=p_\infty$ です。論文4ページの例では、圧力条件を加えると最良の誤差上限が $1/4$ から $1/16$ になります。
4. **補正係数の数値評価の保証**は[有理数の上下限](../../proofs/formal/ImpactFluxEnclose.lean)と[多項式の誤差](../../proofs/formal/ImpactFluxLocal.lean)に分かれます。前者は項数を増やすと区間が入れ子になり、幅はすべての $\gamma>1$ と $N>1$ に対して $6/(n+3)$ 以下です。後者は $0\le C_\alpha(w)-P_n(w)\le b_n w^{n+1}$ で、定数 $b_n$ はこの多項式について最良です。式と係数は論文5–6ページにあります。

加熱流束から $w$ が決まると、次の式で上流の圧力と圧力上昇を求められます。

$$
d=\frac{\rho u^2}{\alpha w},\qquad
P=\frac{\rho u^2(1-w)}{\gamma\alpha^2 w^2},\qquad
p=P-p_\infty.
$$

同じ材料で実現できる二つの読値に対し、[逆算の誤差](../../proofs/formal/ImpactFluxModulus.lean)は $|\Delta w|\le(\gamma+1)|\Delta C|/\gamma\le2|\Delta C|$ です。$w$ から $N$ へ戻すときの感度は $N^3/2$ です。強い衝撃の $N$、弱い衝撃の $P$ に同じ保証は使えません。

## 再現手順

画面では「加熱範囲」から「速度差から推定」を開きます。[計算部](../../../kasumi-cae/solvers/cubic_flux.py)と[証明の生成部](../../../kasumi-cae/solvers/cubic_lean.py)は共通です。以下はリポジトリ直下から、論文8ページの $\rho=u=1$ の例を再現するコマンドです。保存先には毎回新しいディレクトリを指定します。

```sh
cd kasumi-cae
make setup
py=build/runtime/bin/python
$py -B cae.py flux --gamma 7/5 --rho 1 --drop 1 --mach 2 --terms 32 --out build/air
$py -B cae.py verify-flux build/air
$py -B cae.py flux --gamma 7/5 --rho 1 --drop 1 --heat 0.3 --terms 32 --out build/inverse
$py -B cae.py verify-flux build/inverse
PYTHONPATH=. $py -B tests/encode_flux.py
```

- [マッハ数が2の例](../../proofs/formal/ImpactFluxCaseAir.lean)は、外側に小数12桁で丸めると $0.378644680753\le q\le0.378644681257$ です。[加熱流束が0.3の例](../../proofs/formal/ImpactFluxCaseInverse.lean)は $1.4828965123773\le N\le1.4828965123775$ です。
- `--mach` を省くと、正の有効圧力だけを条件にした開区間を返します。`--heat` も指定した場合、測定前の推定値・誤差と、測定後のマッハ数の範囲は別々に表示されます。圧力下限を入力する機能はありません。`--mach` を指定すると、出力される上流圧力は $P$ です。
- `--mach` と `--heat` の両方を指定すると、丸め前の有理数の範囲で照合します。幅が残る区間に測定値が入っても `undetermined`（未確定）です。[表示上の下限と同じ値が棄却される例](../../proofs/formal/ImpactFluxCaseExcluded.lean)もあります。`flux` は矛盾を確認すると `excluded` を返し、終了コードは1です。
- 入力は整数、小数、分数を使えます。物理量の既約分数の分子・分母は各64桁以内、`--terms` は0から256までです。[保存結果の検算](../../../kasumi-cae/solvers/cubic_archive.py)は `input.json`、`result.json`、`Proof.lean` を再生成して比較します。`verify-flux` だけではLeanを実行しません。
- [照合スクリプト](../../../kasumi-cae/tests/encode_flux.py)が生成した11例をLeanソースとバイト単位で比較します。Leanでは[固定マッハ数](../../proofs/formal/ImpactFluxForwardCheck.lean)と[未知マッハ数](../../proofs/formal/ImpactFluxExport.lean)の検査が成功したときの実数上の保証を証明し、[13通りの改変が検査に失敗すること](../../proofs/formal/ImpactFluxRejection.lean)も確認しています。

[研究環境の設定](../../README.md)を済ませ、`research/` で以下を実行します。

```sh
python3 -B verify.py flux
python3 -B check_records.py
```

[監査記録](audit.txt)はLean 4.19.0と指定のmathlibを使用し、[8個の入口](roots.txt)から依存先を含む80モジュールを検査しています。27モジュールのビルド結果を再利用し、全体をカーネルで再検査しました。命名した定理・補題537件、生成分を含む定理997件で両検査は一致しています。報告された公理は `propext`、`Quot.sound`、`Classical.choice` です。[対応表](claims.tsv)は本稿の53モジュールの183宣言を掲載しています。入力、画面、Python実装自体はLeanの検証対象外です。

## 研究上の位置づけと限界

[加熱流束の定義](https://arxiv.org/pdf/astro-ph/0305164v1#page=9)、[マッハ数と熱化効率の関係](https://arxiv.org/pdf/0704.1521v1#page=14)、[理想気体の弱い衝撃の3次則](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/note-on-acoustic-turbulence/DEA95DC62A51818181F274EBE324DA09)には先行研究があります。本稿の検討対象は、上流圧力が欠けたときの全範囲と一意な逆算、その安定性と計算証明を一緒に示せるかです。優先権は未確認です。研究、実装、形式化、執筆にAIを利用しました。

対象は同一の理想気体または硬化気体（stiffened gas）の状態方程式に従う、断熱・非粘性の衝撃波の両側の局所状態です。参照解を用意する必要はありませんが、等エントロピーの比較状態は必要です。数値計算の結果が予測範囲から外れても、原因を数値加熱と断定できません。一般の三次元固気液混相流、渦と衝撃波・自由界面・変形固体の相互作用、5種類の加熱と空間・時間・反復誤差の無条件な分離や上限保証は本稿の範囲外です。
