# 衝撃加熱をどこまで測定値から決められるか

**今回の照合で世界初とは認定できない。** 同一比体積での等エントロピーとの差、凸関数の補間不等式、有限次元の証明書、凸集合での最悪誤差の最適回復にはそれぞれ先例がある。比較に値するのは、次の問いに一つの構成則のクラスで答えた部分である。

1. 測定点の**近傍の構成則まで同じ**なら、未知の熱量はどの範囲を動けるか。
2. その範囲と推定の最悪誤差を保証するには、どの測定が何点要るか。衝撃の両端を必ず残してもその点数が必要か。
3. 同じ構成則を共有する多数の衝撃面を一緒に観測するとき、どの誤差が相殺され、どれが適応観測後も残るか。

以下は [Lean の定義と定理](../../proofs/formal/) と [文献ごとの照合記録](priority-sources.tsv) に基づく比較である。`Impact` で始まるファイル名と宣言名で範囲を指定する。ここでの「候補」は、同じ仮定・結論を一つにした先行定理を今回の検索で確認できなかったという意味に限る。査読、形式化の先取性、実機性能の判定は含まない。

## 1　既知の衝撃加熱量と、構成則を知らない場合の問い

比体積 $\tau$ と比エントロピー $s$ を座標とする比内部エネルギーを $U$ とする。$dU=-P\,d\tau+T\,ds$ で、上流 $L$ と下流 $R$ から $z=(\tau_R,s_L)$ を作る。この「混合点」は二つの座標を組み合わせた状態であり、気液の混合比を表す点とは異なる。正の質量流束 $m$ に対し

$$
Q=m\,[U_R-U(z)],\qquad W=m\,[U(z)-U_L],\qquad Q+W=m\,(U_R-U_L).
$$

[`ImpactEnvelopePulse.rankine_hugoniot`](../../proofs/formal/ImpactEnvelopePulse.lean) は圧縮、圧力上昇、エントロピー増加と Hugoniot のエネルギー関係を仮定し、$m^2=(P_R-P_L)/(\tau_L-\tau_R)$ から衝撃静止系の運動量・全エネルギー収支を示す。ここで定義した $Q$ は同じ比体積への可逆圧縮を基準にした余剰である。$m(s_R-s_L)$ はエントロピー流束の差で単位が違う。衝撃層内の局所粘性発熱率や除荷後の残留温度には追加の情報が要る。

| 先行資料 | 一致点と境界 |
|---|---|
| [Lyzenga・Ahrens (1980), p.142, 式 (1)](https://web.gps.caltech.edu/~asimow/TJA_LindhurstLabWebsite/ListPublications/Papers_pdf/Seismo_1059.pdf#page=2) | 固体の衝撃温度測定で、同じ比体積の Hugoniot と初期状態からの等エントロピーの差 $E_H-E_s$ を使う。単一相のこの比エネルギー差は $Q/m$ と同じ。圧力差への変換に Mie–Grüneisen の仮定を置く。 |
| [近藤 (1992), p.139, 図 2・式 (11)–(13)](https://www.jstage.jst.go.jp/article/hpi1972/30/3/30_3_136/_pdf#page=4) | 日本語の解説でも、衝撃圧縮の比内部エネルギー増分を等エントロピー圧縮の仕事とその後の定積加熱の和に分けている。 |
| [Ryu ら (2003), p.9, 式 (3)](https://arxiv.org/pdf/astro-ph/0305164#page=9) と [Schaal・Springel, 図 2・pp.5–6](https://arxiv.org/pdf/1407.4117#page=5) | 比熱比 $\gamma$ を一定とする理想気体で $e=\rho U$ を熱エネルギー密度とし、$\rho_R U(z)=e_L(\rho_R/\rho_L)^\gamma$、$m=\rho_R u_R$ とおくと、断熱圧縮分を引いた既存の熱化流束にそのまま一致する。数値衝撃面でこの分離を行うことにも先例がある。 |
| [Stewart・Ahrens (2005), ¶¶44–46 と図 10](https://agupubs.onlinelibrary.wiley.com/doi/full/10.1029/2004JE002305) と [Watters ら (2009), ¶11](https://agupubs.onlinelibrary.wiley.com/doi/full/10.1029/2007JE002964) | 氷の相転移では比較に使う相の基準エネルギー差も計上する。衝撃後の除荷を通じた温度差を求める研究もある。単一の滑らかな $U$ に基づく $Q$ だけで一般の相変化熱まで決まるとはいえない。 |
| [Swesty (1996), 出版社抄録](https://www.sciencedirect.com/science/article/abs/pii/S002199919690162X) と [Dilts, pp.2–3, 式 (3)–(6)](https://arxiv.org/pdf/physics/0510195#page=3) | 自由エネルギーを介した整合的な表補間、比内部エネルギーの凸性と熱力学的安定条件は既知。特定の補間則を選ぶと得られる値と、同じ測定に合う全構成則を動かした可到達集合には違いがある。 |

**比較候補**　[`ImpactEnvelopeEnds.Ends` と `room`](../../proofs/formal/ImpactEnvelopeEnds.lean) は $\tau_L>\tau_R>0$、$s_R>s_L$、両端で滑らかかつ安定な局所則、相手の値を厳密に下回る両向きの接平面を要求する。[`ImpactEnvelopeHeat.exact_heat` と `risk`](../../proofs/formal/ImpactEnvelopeHeat.lean) が与える全範囲は

$$
0<Q<B,\qquad B=m\min\{U_R-U_L-P_L(\tau_L-\tau_R),\ T_R(s_R-s_L)\}.
$$

$\tau>0$ で $P,T>0$ かつ正定のヘッセ行列をもつ滑らかな全候補がこの開区間に入り、区間内のどの値も両端の近傍を変えずに実現する。端点の達成は含まない。$U(z)$ は $L$ での接平面の値 $U_L+P_L(\tau_L-\tau_R)$ と $R$ での接平面の値 $U_R-T_R(s_R-s_L)$ のいずれも上回る。この二本から $Q<B$ が出る。報告値 $y$ の誤差は $\sup_{0<Q<B}|Q-y|=|y-B/2|+B/2$ で、最良値は $y=B/2$ のときの $B/2$。上界と中点の計算のほかに、内側の全値の実現と両端への任意の接近を証明している点に注目する。ここでは $m>0$ を独立に与え、Hugoniot 条件と結び付けるのは `ImpactEnvelopePulse` である。

## 2　滑らかな凸拡張と曲率上限

[`ImpactEnvelopeTight.tight_criterion`](../../proofs/formal/ImpactEnvelopeTight.lean) と [`ImpactEnvelopeRetreat.TightData`](../../proofs/formal/ImpactEnvelopeRetreat.lean) を照合した。有限次元実内積空間で $S$ は空でないコンパクト集合、$K$ は双対空間の開凸集合、$t>0$ とする。$S$ の各点近傍で $f$ は滑らかで、$Df\in K$、$0\prec D^2 f\prec I/t$ を満たす。このとき、同じ制約を全空間で満たす滑らかな $F$ が **$S$ を含むある開近傍で $f$ と一致する** ための必要十分条件は、相異なる全順序対 $x,y\in S$ について

$$
 f(y)-f(x)-Df(x)[y-x]>\frac t2\|Df(y)-Df(x)\|^2
$$

である。$S$ の凸性や連結性は要らない。正定性は点ごとの条件で、全空間で共通の正の下限は仮定しない。上限を置かない [`ImpactEnvelopeCompact.neighborhood_iff`](../../proofs/formal/ImpactEnvelopeCompact.lean) では右辺をゼロとした厳密な接平面条件を使う。

| 近い先行結果 | 今回の定理を読む上で重要な違い |
|---|---|
| [Taylor・Hendrickx・Glineur, 定理 4](https://arxiv.org/pdf/1502.05666#page=10) と [Azagra・Mudarra, 定理 1.3–1.4](https://arxiv.org/pdf/1603.00241#page=3) | 前者の $\mu=0,L=1/t$、後者の $M=1/t$ の条件は上式の非厳密版に一致する。後者は Hilbert 空間の任意部分集合で値・勾配を保つ凸 $C^{1,1}$ 拡張を与える。二乗間隙と係数 $1/2$ に優先性はない。 |
| [Yan, 定理 3.4 と 4.4](https://journalofconvexanalysis.com/articles/jca21052/jca21052.pdf#page=8)、[Mooney・Savin, 補題 2.1 と系 2.3](https://arxiv.org/pdf/1503.00671#page=3) | 正定性を保った凸包への拡張や外部への拡張に先例がある。後者ではコンパクトな滑らかな部分多様体で二次分離を課し、値と勾配を合わせる滑らかな一様凸拡張を構成する。任意の勾配域と曲率上限を同時に課す設定はこれらの定理文にはない。 |
| [Azagra・Mudarra, 滑らかな凸拡張の定理 1.3](https://arxiv.org/pdf/1501.05226#page=4) と [Deck・Mudarra, 定理 1.4](https://arxiv.org/pdf/2512.13324#page=5) | 前者はコンパクト凸集合で全階の Taylor データを扱う。後者は $\alpha=1$ で関数と導関数の Lipschitz 定数を同時に制御できる。全階の点での一致から開近傍での一致は一般には従わず、ノルムの上限だけでは圧力・温度の符号も固定されない。 |
| [Drake, 定理 1](https://arxiv.org/pdf/2402.16232) | 値だけ与えた強凸 $C^{1,1}$ 拡張の存在を次元依存の小集合の検査から導く有限性原理。測定済みの値と勾配を固定し特定の一点で取れる**全区間**を保つ部分集合の最小数とは量化が異なる。 |

**重要な反例**　[Drori, §2, pp.2–4](https://arxiv.org/pdf/1812.02419#page=2) は開凸集合上の凸性と勾配の Lipschitz 上限が同じ定数での大域凸拡張を保証しないことを示した。[`ImpactHessian.hessian_counterexample`](../../proofs/formal/ImpactHessian.lean) は内部をもつ長方形の開凸近傍上で圧力・温度がともに正、勾配定数が $124/125$ 以下の三次多項式を使う。[`ImpactHessianLoss.hessian_gradient_loss`](../../proofs/formal/ImpactHessianLoss.lean) では長方形上の値を保つ微分可能な凸拡張の勾配定数が物理半平面上ですでに $265/256$ 以上になる。この数は必要下限であり、達成可能な最小定数かはここでは確定しない。したがって [`ImpactEnvelopeWindow.BoundedLaw`](../../proofs/formal/ImpactEnvelopeWindow.lean) が置く全平面での曲率条件を測定表の局所検査から推認してはならない。

**比較候補**　開凸勾配域、近傍での一致、点ごとの厳密な二側曲率、非凸なコンパクト集合を同時に扱う必要十分条件と、熱量区間への応用を一まとまりで比較する。既存の凸拡張法を組み合わせて同じ結論を導ける可能性は残る。

## 3　何を残すかで必要な測定数が変わる

[Helly (1923), p.175 の原誌](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN37721857X_0032:00000179/full/850,/0/default.jpg) と [Danzer・Grünbaum・Klee, p.102](https://academicweb.nd.edu/~andyp/teaching/2013SpringMath366/DanzerGruenbaumKlee.pdf#page=2) に従えば、有限個の凸集合の共通部分が空なら $d$ 次元で高々 $d+1$ 個がそれを証明する。[Calafiore・Campi, 定義 4 と定理 2](https://people.eecs.berkeley.edu/~pabbeel/cs287-fa09/readings/CalafioreCampi-Convex-Optimization-MP.pdf#page=10) にも凸最適化で一つ除くと最適値が改善する制約の個数の上限がある。重複制約があると、一つずつ除ける制約を同時に除けるとは限らない。ここでは、同じ答えを保つ部分表の存在と、その大きさの下限を別々に確認した。

### 3.1　混合点のエネルギー全区間を残す

- 曲率上限のない [`spectrum_iff`](../../proofs/formal/ImpactEnvelopeRecovery.lean) と [`four`](../../proofs/formal/ImpactEnvelopeFour.lean) は適合するコンパクトな観測集合と未観測点を扱う。下側の接平面を決める一点と上側の最大三点で全区間が保たれる。[`sharp_four`](../../proofs/formal/ImpactFour.lean) では区間は $(30-4/5,30)$。圧縮衝撃の両端を別枠で残しても補助三点では広がる。
- 曲率上限付きの [`six`](../../proofs/formal/ImpactEnvelopeSix.lean) は全平面で適合する構成則の存在を前提とする。上下端それぞれ最大三点で足りる。[`sharp_six`](../../proofs/formal/ImpactSix.lean) では $t=1$、区間は $(500,501)$。両端に加え補助五点を自由に選んでも全区間を保てない。
- 支持数の上限には凸幾何の先例がある。無限の観測集合に厳密不等式を使う場合、有限版の Helly の定理を直接適用するだけでは足りない。[`compact_helly`](../../proofs/formal/ImpactEnvelopeHelly.lean) と [`compact_triples`](../../proofs/formal/ImpactEnvelopeTriples.lean) のようにコンパクト性の利用箇所がある。比較候補は、同じ物性クラスでの十分性と圧縮衝撃を保つ下限例の組である。

### 3.2　観測後の最悪誤差を残す

曲率上限付き有限表の未観測点を考える。$P>p,\ T>q$、$p,q\ge0$ を課し、可行な表とする。観測値は真の $(P,T)$ と、空でない凸誤差集合 $N$ から選ぶ誤差との和である。[`ImpactBlockingRobust.heat_best`](../../proofs/formal/ImpactBlockingRobust.lean) の最悪絶対誤差は同一の報告を返し得る二状態の比加熱量の差の上限の半分。アフィン推定器でこの値に達する。非対称な凸集合でも線形観測からスカラー線形量をアフィンに最良回復できることは [Sukharev (1986), pp.317–318 の定理](https://www.sciencedirect.com/science/article/pii/0885064X86900099) にある。こちらの有限表でも状態を $(U,P,T,\text{誤差})$ に拡大すると先行定理の構造が見える。

[`ImpactBlockingFibres`](../../proofs/formal/ImpactBlockingFibres.lean) は差の値を固定し、二状態を一つの測定点ごとに同時に制約する。$N=L(E)$ で $E$ が $k$ 次元空間の凸集合なら、未知数は一方の $(U,P,T)$ と誤差座標の差の $3+k$ 個。[`support`](../../proofs/formal/ImpactBlockingBudgeted.lean) と [`compressed`・`planar`](../../proofs/formal/ImpactBlockingSummary.lean) は高々 $4+k$ 点で同じ最適値と共通の最適アフィン推定器を残す。誤差範囲を $L$ の像全体に広げると最適誤差が**厳密に増える**場合、誤差制約も必要になるので測定点は一つ減る。

| 計測 | 上限 | 圧縮衝撃の両端を残してもそれだけ必要な例 |
|---|---:|---|
| $P,T$ とも正確 | 4 | [`ImpactBlockingFour.sharp`](../../proofs/formal/ImpactBlockingFour.lean) で半径 $1$。任意の三点では不足。 |
| $P$ が正確、$T$ の誤差は無制限 | 5 | [`ImpactBlockingFive.sharp`](../../proofs/formal/ImpactBlockingFive.lean) で半径 $1$。圧力だけの任意の復号器に対して四点では不足。 |
| 両誤差の絶対値が各 $1/4$ 以下 | 6 | [`ImpactBlockingSix.sharp`](../../proofs/formal/ImpactBlockingSix.lean) で半径 $1$。五点では不足。 |
| 両誤差の絶対値が順に $1/50,\ 1/4$ 以下、計測の効果が厳密に正 | 5 | [`ImpactBlockingRectangle.binding_sharp`](../../proofs/formal/ImpactBlockingRectangle.lean) で半径 $631/625$、無制限なら $17/16$。四点にすると少なくとも $101/100$。 |

各行は別のデータまたは別の誤差条件である。上の「六点」は `ImpactEnvelopeSix` の全区間保存とは別の結論である。表から全点を取り除いて計算できるという意味もなく、どの点を残せるかを決めるには表の検査が要る。

### 3.3　整数による可否判定と計算量

- [`ImpactBlockingDual.alternative`](../../proofs/formal/ImpactBlockingDual.lean) では厳密可行性の失敗を、測定の対から作る行や下限制約の最大三項の正結合で示す。三つの**行**は最初から三つの**測定点**を意味しない。[`sparse_three`・`sparse_two`](../../proofs/formal/ImpactBlockingSparse.lean) は検査済みの表の未観測点で、下限追加による不成立が三測定点以下、各下限を単独で満たせるなら二測定点以下で証明できることを示す。[三点](../../proofs/formal/ImpactBlockingThree.lean)・[二点](../../proofs/formal/ImpactBlockingTwo.lean) の下限例もある。後者は $P>7$ と $T>2$ が単独なら可能、同時には不可能な例である。
- 両方を正確に読む場合、[`ImpactBlockingWidth`](../../proofs/formal/ImpactBlockingWidth.lean) の差の目的関数では対ごとの二次項が共通で、共通項を分離すれば線形制約付き二次最適化の構造をもつ。順序体上の二次最適化の解の達成一般には [Plutenko, 定理 4.1](https://arxiv.org/pdf/2601.17969#page=6) があり、Lean による線形計画の証明書検査にも [lp-verify](https://github.com/leanprover/lp-verify) がある。ここで照合したのは [`four_over`](../../proofs/formal/ImpactBlockingOver.lean) の入力部分体での四点への圧縮、[`certificate_exists`](../../proofs/formal/ImpactBlockingCertificate.lean) の整数の幅証明書の存在、[`complete`](../../proofs/formal/ImpactBlockingInteger.lean) の不成立判定と [`report`](../../proofs/formal/ImpactBlockingReport.lean) の最適推定器への変換である。符号付きの幅がゼロ以下でも証明書は作れる。熱の推定誤差として解釈するには別途表の整合性・未観測性・正の幅が要る。
- [Clarkson, 定理 3.4–3.5](https://kenclarkson.org/lp/p.pdf#page=9) と [Gärtner ら, 定理 27](https://arxiv.org/pdf/cs/0606087#page=21) は重み更新、標本抽出、固定次元での期待線形の違反検査に先行する。[`min_scan_iff`](../../proofs/formal/ImpactBlockingMinima.lean) は二列の最小値候補を調べる。[`ImpactBlockingLinear.linear`](../../proofs/formal/ImpactBlockingLinear.lean) の $37450n$ は、この問題に具体化した二段階法で測定点を訪問する**期待回数**の上限。固定サイズの部分問題の求解、乱数、データ構造、厳密算術のビット費用を含まず、この上限だけから所要時間や既存 CAE に対する加速率は分からない。

## 4　温度計の設計と代数次数

### 4.1　一つの圧縮実験での比較

[`ImpactThresholdCaseData`](../../proofs/formal/ImpactThresholdCaseData.lean) と [`ImpactBlockingTwo`](../../proofs/formal/ImpactBlockingTwo.lean) の二行は $(\tau,s,U,P,T)=(17,0,0,1,1),(1,9,64,7,7)$。$t=1$、追加下限なしで、$z=(1,0)$ の**比**加熱量 $64-U(z)$ を推定する。下記はこのデータでの厳密な最悪絶対誤差であり、実在物質で標準化した精度ではない。

| 情報 | 最小半径 | 定理と条件 |
|---|---:|---|
| 混合点で追加計測なし | $327/32$ | [`plain_heat`](../../proofs/formal/ImpactThresholdCasePlain.lean) の開区間 $(49/2,719/16)$ の半幅。 |
| $T\le h$ の一ビット | $(19\sqrt{658}-346)/16$ | [`comparison_unique`](../../proofs/formal/ImpactThermometryCurve.lean) と [`bit_closed_form`](../../proofs/formal/ImpactThermometryDesign.lean) で閾値 $h=(30-\sqrt{658})/4$ と両出力は一意。 |
| 閾値と両出力が $1/1000$ 刻み | $17673/2000$ | [`grid_unique`・`grid_minimax`](../../proofs/formal/ImpactThermometryGrid.lean) で閾値と低温側・高温側の出力は $(1.087,33.336,36.101)$ の一組。 |
| 温度を正確に観測 | $179/24$ | [`exact_minimax`](../../proofs/formal/ImpactThermometryExact.lean) で $563/18+19T/6$ が最適。[`exact_derivative`](../../proofs/formal/ImpactThermometryRigidity.lean) で任意の最適推定器の $T=7/6$ での微分係数は $19/6$。 |
| 圧力・温度を正確に観測 | $49/8$ | [`full_minimax`](../../proofs/formal/ImpactBlockingThermometry.lean) で $(85-4P+5T)/2$ が最適。[`scalar_iff`](../../proofs/formal/ImpactBlockingScalar.lean) で一つの線形観測だけから同じ半径に届く方向は $5T-4P$ の非零倍に限る。 |

[`rational_comparison`](../../proofs/formal/ImpactThermometryRational.lean) は閾値と両出力を有理数に限ると、実数での最小値に上からいくらでも近づけるが達成できないことも示す。最悪の可行集合半径を最小化する閾値設計には [Casini・Garulli・Vicino, 式 (20)・定理 1](https://arxiv.org/pdf/2311.00611#page=8) の先例がある。同論文の一次の動的システムと、この表の未知のエネルギーを温度から推定する問題では、測る量と目的量の関係が異なる。比較候補は同一の圧縮表での複数の厳密値、最適方向の必要性、正則性を仮定しない接触条件の組である。

### 4.2　二次の端点から八次の推定量まで

[`ImpactDegreeShock.upper`](../../proofs/formal/ImpactDegreeShock.lean) の仮定は有限の有理表、圧縮条件、正の有理 $t$、非負の有理下限、表の整合性と可行性である。$\mathbb Q$ 上の最小多項式の次数上限は、比加熱量の各端点が $2$、中点・半幅が $4$、質量流束を掛けた各端点が $4$、その中点・半幅が $8$。有理入力の全問題で必ず八次になるという意味はない。

[`ImpactDegreeShockExample.exact_degrees` と `both_sharp`](../../proofs/formal/ImpactDegreeShockExample.lean) では [一つの有理三行表](../../proofs/formal/ImpactCaseDouble.lean) がこれらの上限を同時に達成する。比加熱量の下端は $81/2-3\sqrt 2$、上端は $781/20+\sqrt{185}/4$、$m=\sqrt6/4$ である。

- [Nie・Ranestad, 式 (3.1)・(3.3)](https://arxiv.org/pdf/0802.1233#page=9) は一般の二次制約付き二次計画、二次錐計画の最適座標の代数次数を扱う。例えばすべて二次の前者では $n$ 変数、$j$ 個の活性制約として $2^j\binom nj$ という式が現れる。一般位置の複素臨界点数と、特定の有理入力から得る端点の中点や半幅の最小多項式の次数は混同できない。
- [Carr・O’Sullivan, 定理 1.1](https://arxiv.org/pdf/math/0703522#page=2) は実部分体上で各元のある正整数乗が基礎体に入る場合の、二つずつの一次独立性からの一次独立性を扱う。二次拡大を一段加えると次数は高々倍になる。平方根の独立性や符号反転の議論自体は古典的である。[`maximum_iff`](../../proofs/formal/ImpactDegreeTest.lean) は $a,b^2,c^2,z^2\in\mathbb Q$ で $z(a+b+c)$ が八次となる条件を、$a\ne0$ と $b,c,z$ の空でない部分集合の積がすべて無理数であることに分ける。特に $a=0$ なら三つの根号を同時に符号反転しても $z(b+c)$ は変わらず、独立な場合にも八つの異なる共役は得られない。
- [`release_test`](../../proofs/formal/ImpactDegreeTestRelease.lean) は $0<R<1$、$R,x^2,y^2\in K\subseteq\mathbb R$、$x\ge0$、互いに素な正整数 $p,q$ の下で $1+x-y=R^{p/(2q)}$ を判定する。左辺が正、$y=1$ または $x,y\in K$、かつ $u^q=R,\ u^p=(1+x-y)^2$ を満たす正の $u\in K$ が存在することが必要十分である。これは指数に上限を置かない代数的判定であり、任意の状態方程式の除荷経路を同定する定理までは含まない。

## 5　多数の衝撃面が同じ構成則を使う場合

### 5.1　観測の及ばない状態で何が相殺されるか

[`ImpactMeasureHidden.CompatibleLaw`](../../proofs/formal/ImpactMeasureHidden.lean) は開集合 $D$ での安定条件と、観測集合 $S$ の各点のある近傍での基準構成則との一致を課す。未観測領域は $H=D\setminus\overline S$。極限点で値が連続性から決まるため、$S$ の閉包を取る。一般の有限次元の定理では勾配の許容域 $K$ は開で足りる。$t=0$ は曲率の上限なしに対応する。

1. [`match_patch`](../../proofs/formal/ImpactMeasureIdentify.lean) は有限 Borel 測度の開集合への制限を滑らかなコンパクト台の試験関数で区別する。これは [Friedlander・Joshi, pp.10–11, 式 (1.3.9) と定理 1.4.1](https://www.ariel.ac.il/wp/yuval-flicker/wp-content/uploads/sites/316/2021/01/friedlanderDistributions1999Camb.pdf#page=18) にある測度と超関数、局所化の標準理論に沿う。Lean では正負に分けた有限測度の等式として符号付きの差を扱う。
2. [`perturb`](../../proofs/formal/ImpactMeasureUniform.lean) は台上の厳密な安定条件により、$H$ 内に台をもつ任意の滑らかな摂動を十分小さな正負両方向に実現する。[`criterion` と `interval`](../../proofs/formal/ImpactMeasureObservability.lean) では非負有限測度 $\mu,\nu$ の $H$ 上の一致と、全適合構成則での積分差の変化がゼロであることが同値。不一致なら変化量はゼロの両側の区間を含む。これは全変化量の大域的な上端・下端を決める主張ではない。
3. [`synthesize`](../../proofs/formal/ImpactMeasureAnnihilate.lean) と [`realize`](../../proofs/formal/ImpactMeasureImage.lean) によって、有限個の積分値の線形関係をすべて満たす方向を、共通の滑らかな摂動一つで局所的に実現できる。[`sensor_iff`](../../proofs/formal/ImpactMeasureSensor.lean) の判定は、目的の符号付き測度と観測測度の線形結合が $H$ 上で等しいかどうかである。観測核の線形結合で決まる量という原理には [Backus・Gilbert (1968), p.173, 式 (3.5)–(3.7)](https://doi.org/10.1111/j.1365-246x.1968.tb00216.x) に直接の先例がある。

### 5.2　連成系へ移すための条件

[`ImpactPopulationExperiment.Experiment` と `governing`](../../proofs/formal/ImpactPopulationExperiment.lean) では有限個のグラフで分けた三次元の場、連成法則を満たす解、流束の滑らかさ、積分のための可測性、前後の状態の観測などを仮定する。[`Reading`](../../proofs/formal/ImpactPopulationJump.lean) は変更対象を印の付いた固体衝撃面に限定し、ほかの接合部を固定する。[`sample`](../../proofs/formal/ImpactPopulationSite.lean) と [`population`](../../proofs/formal/ImpactPopulationSampler.lean) は面積因子、質量流束、測定窓の重みを掛け、下流の比体積と上流の比エントロピーから作る状態へ測度を押し出す。材料のタグ $h>0$ でエントロピー座標を $hs$ に写すので、異なる面が同じ状態に写り得る。面の数だけ各衝撃の不確かさを独立に足すと、この相殺を失う。

[`ImpactAtlasFive.heats`](../../proofs/formal/ImpactAtlasFive.lean) の五成分は衝撃、相間抵抗、流体の粘性損失、固体の粘性損失、すべりである。[`ImpactPopulationAllocation.balance`](../../proofs/formal/ImpactPopulationAllocation.lean) では共通則の変更による積分の分だけ衝撃加熱が減り、圧力仕事が増える。他の四成分と合計は不変である。これが、総収支を厳密に満たしても衝撃加熱まで一意には決まらない場合がある理由である。基準の解を構成する存在証明、任意の界面運動の解の一意性、五成分を一つの温度だけから同時に同定するための十分条件までは含まない。

### 5.3　適応観測と参照解の意味

[`ImpactMeasureHistory.history_iff`](../../proofs/formal/ImpactMeasureHistory.lean) と [`ImpactPopulationProtocol`](../../proofs/formal/ImpactPopulationProtocol.lean) は、前の応答に応じて次の観測や停止を選ぶ。後者では符号付きの窓の積分と、指定した状態での局所則の検査を使える。各履歴は有限で、全履歴に共通の最大回数は要求しない。

- [`identifiable`](../../proofs/formal/ImpactPopulationCriterion.lean) と [`fixed_formula`・`equivalence`](../../proofs/formal/ImpactPopulationFreeze.lean) では、基準の実現履歴を共有する全候補で目的量が一致することから、その履歴で選んだ観測を固定して全適合構成則に通用するアフィン式を得る。局所則を検査した点については値だけを使える。[`diffuse`](../../proofs/formal/ImpactPopulationDiffuse.lean) が示すように、すべての対象測度に原子がなければ有限個の局所則検査では隠れた測度の不一致を取り除けない。
- [`reference_free`](../../proofs/formal/ImpactPopulationDecoder.lean) の切片には [`ceiling` と `ceiling_data`](../../proofs/formal/ImpactPopulationVertical.lean) を使う。観測集合の閉包のうち、同じ比体積でエントロピーが対象以上の状態のエネルギーの下限を取る。基準構成則の未観測値をこの計算に使わずに済む。観測済みの値、面と流束の情報、固定した荷重、観測された履歴に沿った窓と点の情報は要る。観測集合が連続なら下限と積分を有限精度で計算できる保証も別に要る。
- [Bakhvalov (1971), 定理 1–2](https://www.mathnet.ru/eng/zvmmf6826) の中心対称な凸クラスでは、応答ゼロの履歴と正負の入力を用いる議論が既知。[Plaskota・Siedlecki, §3 の式 (3) 直後](https://arxiv.org/pdf/2303.16328#page=5) は Hilbert 空間の単位球と有界観測誤差の下で応答ゼロの経路に観測を固定する。非対称凸集合一般については [Krieg・Novak・Ullrich, 定理 1.1](https://arxiv.org/pdf/2610.33733#page=2) は情報数と誤差の係数を含む比較を与える。ここでの等式に効くのは、この構成則のクラスで同一の観測履歴を保つ両側摂動を作れる点である。すべての非線形観測、予算、確率的戦略で適応が無効だとはいえない。

### 5.4　共有ノイズでの局所的な厳密値

一つの実現経路を固定し、未知の共通誤差ベクトル $e$ の制約を $\|e\|_\infty\le\varepsilon$ とする。積分観測の摂動を $Be$、目的の符号付き量の摂動を $z(e)$ と書く。局所則の検査は正確である。観測済みの状態と検査した点を除く領域で、目的測度を $\mu_*$、各観測測度を $\mu_i$ とすると、識別可能な場合の係数は

$$
\kappa=\min_{c\,:\,\sum_i c_i\mu_i=\mu_*}
  \|c^{\mathsf T} B-z\|_1 .
$$

ここで測度の等号は上記の未観測領域への制限の等号である。[`ImpactPriceBox.charge`](../../proofs/formal/ImpactPriceBox.lean) と [`ImpactPopulationGuarantee.remainder`](../../proofs/formal/ImpactPopulationGuarantee.lean) の形から、共有ノイズを独立誤差として足すと見逃す相殺が分かる。誤差を拡大した状態に含め、部分空間上の再現条件の下で双対ノルムを最小化する方法は [Ettehad・Foucart, 定理 4 と式 (43)–(47)](https://arxiv.org/pdf/2004.00192#page=10) にある。立方体の支持関数が $\ell^1$ ノルムであること自体も既知である。

**比較候補**　[`variation`](../../proofs/formal/ImpactPopulationDifferential.lean)、[`fills`](../../proofs/formal/ImpactPopulationSpectrum.lean)、[`optimum`](../../proofs/formal/ImpactPopulationOptimal.lean) は許容される構成則と誤差を組み合わせて、ある $\delta>0$ とすべての $0\le\varepsilon<\delta$ に対し、基準履歴を返す目的量の集合が $[Q_0-\varepsilon\kappa,Q_0+\varepsilon\kappa]$ に一致することを示す。$Q_0$ は基準の目的量。両端を含む点が第1節の開区間とは異なる。[`minimax`](../../proofs/formal/ImpactPopulationMinimax.lean) の上界は固定した観測設計に対して任意の非負ノイズ幅で有効。小ノイズではこの固定設計の最小半径も $\varepsilon\kappa$ で、元の適応手順の任意の復号器にも同じ経路から下限がかかる。設計全体に一様な $\delta$ や、元の手順の別経路すべてで同じ上界を実現する単一の復号器までは主張しない。識別条件が破れると [`persistent_floor`](../../proofs/formal/ImpactPopulationMinimax.lean) によりノイズなしでも正の誤差が残る。

### 5.5　五つの加熱、三つの誤差、圧力仕事

[`ImpactPopulationNine.entries`](../../proofs/formal/ImpactPopulationNine.lean) では九成分を添字 $0$ から並べる。五つの加熱に続く誤差三成分は $(D+u,v-u,-v)$、最後は圧力仕事である。$D$ は停止した計算の内部エネルギー増分と検査体積の蓄積量との差。$|u|\le r,\ |v|\le s$ とし、ここでは目的量への直接誤差を $z=0$ として $H=\varepsilon\kappa$ とおく。[`weighted_iff`](../../proofs/formal/ImpactPopulationRadius.lean) と [`joint_minimax`](../../proofs/formal/ImpactPopulationOptimum.lean) では、この小ノイズで同一の履歴を返す候補集合に対し重み $w$ の線形結合の最小半径が

$$
\lvert w_0-w_8\rvert H+\lvert w_5-w_6\rvert r+\lvert w_6-w_7\rvert s
$$

となり、全成分を最大絶対誤差で同時に覆う最小半径は $\max(H,r+s)$ となる。例えば衝撃と圧力仕事を同じ重みで足せば $H$ の寄与は消える。三つの誤差を同じ重みで足せば $r,s$ の寄与も消える。これは三つの独立な区間の線形像の計算でもある。

**保証の範囲**　[`posterior`](../../proofs/formal/ImpactPopulationPosterior.lean) の $r,s$ は与えられた二つの誤差上限である。物性側は実際の適合則による達成を示す一方、数値側にはこの二つの上限が許す全組合せを採用している。[`from_history`](../../proofs/formal/ImpactPopulationHistory.lean) は `Trial`、`FVTube.Checked`、半離散の経路と陰解法の状態が指定領域に入る条件の下で、実際の配分が上限内に入ると示す。許容した矩形の全点を特定の有限体積法の実行で作れるという逆方向までは証明していない。

## 6　先取性の判定と調査記録

**原稿で主張を絞る箇所**　既存の物理量に対する正確な可到達集合、同じ圧縮条件の下での必要測定数と代数次数の達成例、共通構成則と基準の観測履歴を同時に保つ摂動による条件付き誤差半径。この三点を独立に比較する。どの結果も、単に「Lean で書いた」「任意のマッハ数を排除しない」ことから優先性が生まれるわけではない。

形式化の先例として、[Bobbin ら, §3.4](https://pubs.rsc.org/en/content/articlepdf/2024/dd/d3dd00077j) と [公開された熱力学の定義](https://atomslab.github.io/LeanChemicalTheories/thermodynamics/basic.html#ideal_gas) は Lean 3 で気体の法則を形式化し、[Li ら, 定理 10 と 13](https://arxiv.org/pdf/2503.18821#page=10) は Farkas の補題と制約付き最適化の必要条件を扱う。[M4TH の `ShockReduction`](https://github.com/Alektronnik/M4TH/blob/main/ConservationLaws/ConservationLaws/ShockReduction.lean#L311-L346) には一次元のスカラー保存則で Rankine–Hugoniot 条件から移動段差の弱解性を示す Lean ソースがある。これらのコードを今回独立にビルドしたわけではない。本記録は KASUMI の定理文と仮定の照合である。証明の再検査については [対象ルート](roots.txt) と [監査記録](audit.txt) を使い、対象ルートの依存先に含まれない宣言まで当該監査の対象とみなさない。

**調査日**　2026 年 12 月 30 日。一般のウェブ検索、arXiv の題目・抄録・本文検索、学術誌・著者の公開原稿、J-STAGE、GDZ、Math-Net、公開 Lean ソースを照合した。再検索の手掛かりを記す。

- `Hugoniot`、`same volume`、`isentrope`、`energy difference`、`shock thermalization`、`equation of state interpolation stability`、`衝撃圧縮 等エントロピー 内部エネルギー`
- `smooth convex extension`、`gradient range`、`prescribed Hessian`、`convex interpolation strict`、`Drori convex open set`、`ヘッセ行列 凸拡張`
- `Helly support constraints`、`Clarkson violator spaces`、`algebraic degree QCQP SOCP`、`set membership optimal threshold`、`Hugoniot thermometry minimax`
- `adaptive information optimal recovery convex class`、`Sukharev affine methods`、`Backus Gilbert kernels`、`smooth test functions Radon measures`、`Lean Rankine Hugoniot`、`Lean formalization KKT`

[一覧](priority-sources.tsv) の URL は資料への直接リンクである。PDF のページ指定は公開版に合わせた。刊行版とプレプリントのページや定理番号が異なる可能性がある。ウェブ索引で読めた出版社資料のうち S02、S05、S06、R01、R06、F01 は、この環境での追加の自動取得では HTTP 403 になった。これらは DOI の登録書誌も照合した。S06 は抄録の範囲に限った。H01 は GDZ の原誌画像で確認した。公開後の改訂、索引未収録の学位論文・特許・非英語文献、入手できない本文、別の用語で述べられた同値な定理まで網羅できていない。
