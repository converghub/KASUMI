# 先行研究と主張の境界

[WP 19](README.md) で新規性の候補とするのは、**同じ三次元グラフ・同じ固定反力に対する、1 面の最近接選択を変えた二種類の反例と、その最少変更数の検査**である。今回の照合範囲でこの組合せと同じ結果は確認できなかった。ここでは優先権の確定、査読済み成果、他手法に対する性能の優位を主張しない。

## 既存研究のどこまでが使えるか

| 先行する考え方 | ここでの扱い |
|---|---|
| [Odsæter らの重み付き保存流量の後処理](https://arxiv.org/abs/1605.04076)と [Hu・Wu・Zikatanov のグラフ平衡流量](https://arxiv.org/abs/2007.00189) | 正重みでの最小補正と木上の残差配分は既知の手段。保存流量、減算後、再積分の三段階に同じ重みで適用した。 |
| [Parés らの目標量の両側評価](https://doi.org/10.1016/j.cma.2021.114088) と [Bottazzi・Conde の直交射影不等式](https://arxiv.org/abs/2204.14233) | 主・補助の残差の積や射影の半径評価そのものに優先性を求めない。実装した複数の量を同じグラム行列で評価し、整数の不等式で効果の符号を確定した。 |
| [John の三次元円柱の抗力と揚力の評価](https://www.wias-berlin.de/people/john/ELECTRONIC_PAPERS/Joh06.IJNMF.pdf#page=4)、[Endtmayer らの評価量別誤差推定](https://arxiv.org/abs/1912.04819) | 力の弱形式や、残差以外に目的量を見る必要性は既知。今回の反例は、**理想補正に対する誤差そのもの**が減るという条件も同時に課す。 |
| [Piatkowski・Bastian の圧力分割と発散のない再構成](https://arxiv.org/abs/1912.10242)、[Lederer らの連続圧力要素の発散補正](https://arxiv.org/abs/1609.03701) | 力の検査をする前に、どの移流速度を使うかを固定した。圧力に頑健な要素や RT 再構成一般の新規性は主張しない。 |
| [Piatkowski・Müthing・Bastian の局所的な圧力補正の再構成](https://arxiv.org/abs/1612.00657) | 連続の式を離散的に満たす速度と局所保存には先例がある。第19稿が比較するのは流量を書き込む段階の二つの同距離の丸め先である。[第20稿](../simplex/README.md)ではさらに曲面要素内の発散と出口での逆流量を調べる。 |
| [Liu・Nakao・Oishi の三次元定常 Navier–Stokes 方程式の解の存在検証](https://arxiv.org/abs/2101.03727) | 同論文は近似解の近傍に元の定常偏微分方程式の解が存在することを不動点定理で検証する。第19稿と第20稿の比較対象は入力を固定した離散系の厳密解であり、連続解までの距離は保証しない。 |
| [Marshall・Olkin・Arnold の majorization](https://doi.org/10.1007/978-0-387-68276-1) と [Bertsimas・Sim の変更数制約](https://doi.org/10.1287/opre.1030.0065) | 2 成分の平準化と上位 $k$ 項和は古典的な手法。今回の証明は具体的な流量の両向きの反例、最終丸め先の全称判定、最小面数とその達成例を結ぶ。 |
| [de Dinechin らの Ziv の判定](https://perso.citi-lab.fr/fdedinec/recherche/publis/2013-TOMS-OnZivRoundingTest.pdf) | 区間全体が一つの丸め領域に入るかを検査する。今回は未知の理想射影の一項を、適用した内積と符号付き誤差区間から復元する。 |
| [Sharma・Raman の科学計算における精度選択](https://arxiv.org/abs/2611.40410)、[George らの Navier–Stokes に関する形式化](https://arxiv.org/abs/2612.04720) | 精度の効果や流体方程式の形式化は関連する研究領域である。ここで証明した命題は固定したグラフにおける有限個の書込みについてのもの。 |

## 牛島らの研究・高速化との関係

- [C-ISMAC](https://doi.org/10.2208/journalam.5.133) は速度の予測段に関わる。[三次元コロケート格子法](https://doi.org/10.2208/journalam.6.185) では予測・圧力補正が組み合わされる。[非構造三次元 C-HSMAC](https://doi.org/10.2208/journalam.7.347) は圧力と速度を補正し、流量の整合を図る。[3D MICS](https://doi.org/10.11345/japannctam.55.0.26.0) は自由水面を含む物体輸送を扱う。KASUMI の定常計算では二次速度・一次圧力の混合系、面流量の保存補正、要素内の多項式補正を分けている。C-ISMAC と C-HSMAC は役割が異なり、今回の一段の検査だけで両者を置き換えたとは言えない。
- 座標と重みが固定の圧力段については [WP 11](../pressure-correction/README.md) と [WP 14](../scaled-pressure/README.md) で、分離可能な部分の FFT、直接解法、クリロフ部分空間法と誤差の検査を調べた。新しい任意形状の流路ではこの分離性を仮定できない。圧力の基準を固定した対称正定値系と非対称な移流を含む系では、選べる反復法が異なる。実数演算での有限停止と浮動小数点反復の停止判定も異なる。
- OpenAI の [The logarithmic exponent of finite Fourier transforms](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026) は、条件を満たす体での有限アーベル群のフーリエ変換について、入力 2 個の線形ゲート数を $N(\log N)^{1/2+o(1)}$ とする結果である。機械上の実行時間や倍精度丸めの精度を与える結果ではない。この回路は CAE に導入していない。現状の圧力補正と同一の境界条件・残差・力の誤差のもとでの速度比較は未実施。

## 探索の範囲

2026 年 12 月 28 日（日本時間）までに、英語と日本語で一般のウェブ検索、arXiv の題目・抄録・本文検索、J-STAGE、著者の公開原稿を照合した。後続の調査のために主な手掛かりを残す。

- `"Raviart-Thomas" "pressure correction" roundoff`、`"graph Laplacian" "spanning tree" "a posteriori"`
- `"sign of the error" "drag" adjoint`、`"rounding" "majorization" CFD`、`"goal-oriented" "round-off errors"`
- `"orthogonal projection" "Buzano"`、`"Gram matrix" "equilibrated" "multiple outputs"`、`"rounding" "Ziv"`
- `"Lean" "Navier-Stokes" "rounding"`、`丸め誤差 抗力 揚力 圧力補正`、`精度保証 円柱 有限要素 抗力`、`C-HSMAC C-ISMAC 体積保存`

調査した文献における類似の方法と、同一の反例を区別した。全ての学位論文、特許、多言語の未索引資料、非公開資料、有料本文、公開直後の原稿までは網羅していない。新規性に影響する先行結果が見つかった場合は、反例の条件と照合して主張の範囲を更新する。
