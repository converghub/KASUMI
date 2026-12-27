# 11 補足　速度予測と圧力補正を同時に検査する

[論文第 2 節](../../output/pdf/pressure-correction.pdf) · [本稿の日本語要旨](../pressure-correction/README.md) · [対応表](claims.tsv) · [Lean の証明](../../proofs/formal/FaceFusion.lean) · [監査記録](audit.txt) · [有理数の検査例](../../examples/pressure-correction/check_predictor.py)

**速度予測と圧力補正を途中で止めても、予測段の行ごとの誤差上限と圧力段の収支を検査すれば、二段を通した面流束の誤差を上から抑えられます。** ここでは保存圧力から再構成した流束を扱います。流束を別途丸めて保存した場合の誤差は、本稿の定理 3・4 で扱います。

## 逐次補正の変数を消去する

$G$ は面での終点と始点の圧力差、$B=G^\mathsf{T}$、$C=WG$、$A=BC+S$ とします。面の重み $W$ は正、セルの貯留 $S$ は非負で、いずれも対角です。$M$ は予測作用素、$I$ は面への補間、$K$ はセルでの圧力補正です。三つの作用素は線形とします。

前時刻の速度・圧力を $v,p_0$、既知項を $g$、速度の増分を $\delta$、圧力の増分を $\phi$ とします。$w=v+\delta+Kp_0$、$p=p_0+\phi$、$f^o=Iw-Cp_0$ と置くと、次の二つの系が同値です。

$$
\begin{aligned}
M\delta&=g-Kp_0, & A\phi&=Bf^o-Sp_0,\\
Mw&=M(v+Kp_0)+g-Kp_0, & Ap&=BIw .
\end{aligned}
$$

$M$ の対称性も $IK=C$ も不要です。更新後のセル速度は $w-Kp$、面流束は $f^c=Iw-Cp$ です。途中の反復でも $Bf^c-Sp=Bf^o-Sp_0-A\phi=BIw-Ap$ が成立します。実装で圧力だけを更新して流束側と異なる離散作用素を使うと、同じ等式をそのまま使うことはできません。

## 二つの誤差を一緒に囲む

予測段の右辺を $s=M(v+Kp_0)+g-Kp_0$、厳密な予測速度を $Mz=s$ とします。厳密な予測速度からの圧力を $Ab=BIz$、計算した予測速度からの厳密な圧力を $Aq=BIw$ とします。$R=W^{-1}$、$\|x\|_H^2=x^\mathsf{T}Hx$ と書くと、`orthogonal` は

$$
\|f^c-(Iz-Cb)\|_R^2+\|b-p\|_S^2+\|q-b\|_A^2
=\|I(w-z)\|_R^2+\|q-p\|_A^2
$$

を与えます。右辺の二項は次の条件で上から抑えられます。

1. $M=\operatorname{diag}(m)-N$ で各行が $m_i>\sum_j|N_{ij}|$ を満たし、非負ベクトル $\eta$ が $|Mw-s|+|N|\eta\le\operatorname{diag}(m)\eta$ を成分ごとに満たす。
2. 面の補助量 $h$ とセルの補助量 $a$ が $Bh+Sa=BIw-Ap$ を満たす。

このとき `certificate` は、厳密な $b,q,z$ を入力に使わず次の上限を与えます。第一条件はこの計算法の十分条件で、上の恒等式自体はより広く適用できます。

$$
\|f^c-(Iz-Cb)\|_R^2+\|b-p\|_S^2
\le \|\,|I|\eta\,\|_R^2+\|h\|_R^2+\|a\|_S^2 .
$$

## 二セルで試す

[入力例](../../examples/pressure-correction/predictor.json) は $M=\left(\begin{smallmatrix}2&-1\\0&3\end{smallmatrix}\right)$、$s=(1,3)$、$w=(1,0)$、$\eta=(1,1)$、$I=(1/2,1/2)$ です。貯留はゼロ、面はセル 0 から 1 へ一本、重みは 1、保存圧力はゼロです。面流束と $h$ はともに $1/2$ です。

`research` で実行します。Python の検査は標準ライブラリだけを使います。Lean へ渡す行だけは[本稿の準備手順](../../examples/pressure-correction/README.md)を先に実行してください。

```sh
x=examples/pressure-correction
python3 -B "$x"/check_predictor.py --test
python3 -B "$x"/check_predictor.py "$x"/predictor.json
python3 -B "$x"/check_predictor.py "$x"/predictor.json --threshold=-1/8 |
  python3 -B run.py pressure-correction
```

出力の `predictor_squared_upper` は 1、`pressure_squared_upper` は 1/4、和 `joint_squared_upper` は 5/4 です。実際にこの小例を解くと $z=(1,1)$、厳密な面流束はゼロなので、左辺は 1/4 です。最後のコマンドは**計算した** $Iw$ を固定した圧力段だけを Lean へ渡します。しきい値 −1/8 に対して `predictor eq` を返します。二段の誤差上限と、圧力段の符号付き仕事誤差は別の量です。

`--test` は 4 例と生成した 36 例を有理数で調べ、12 件の不適切な入力を拒否します。生成例では独立した直接消去で圧力を求め、恒等式と上限の両方を検算します。JSON の `M` は正の対角成分を持つ密行列です。補間行列 `I` の行順と `edges` および `h` の順は同一です。各面は `[始点,終点,重み]` の順、セル番号は 0 始まりです。数値には整数か `"-2/3"` のような文字列を使います。`source` は既に組み立てた $s$ です。

## 確認範囲

[監査対象](roots.txt) は `FaceFusion` を根とするローカル 6 モジュールで、96 件の名前付き宣言と生成分を含むカーネル内の 184 定理を確認しました。本文との[対応表](claims.tsv)はそのうち 21 宣言です。`python3 -B verify.py face-fusion` で再検査できます。

[牛島らの C-ISMAC](https://doi.org/10.2208/journalam.5.133) と [C-HSMAC を使う三次元法](https://doi.org/10.2208/journalam.6.185) は問題設定の出発点です。ここでは係数を固定した一段を抽象化しています。非線形な移流項の組立てや境界条件、著者らのコード全体の同値性と速度は検証対象外です。予測段の Python 検査も、論文の圧力段の計測時間には含めていません。
