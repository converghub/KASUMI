# WP 20　曲面二次単体の面流量を保つ発散補正と、輸送速度・反力・逆流量の誤差上限

[英語論文](../../output/pdf/simplex.pdf) · [Lean 対応表](claims.tsv) · [監査記録](audit.txt) · [出口の検証データ](outlet/) · [操作方法](../../../kasumi-cae/README.md)

**面の流量収支が合っていても、要素内の発散や移流行列の定数場残差が残り得る。** KASUMI の圧力補正を、面の流量を決めるグラフ問題と、面を変えずに要素内の発散を消す多項式問題に分けた。二次の三角形と四面体では、形状と予測速度を固定すると、要素内の多項式問題はそれぞれ 6 元、20 元になる。この部分の逆行列を全要素で共用できる。

[主定理](../../proofs/formal/SimplexMain.lean) `certified2`、`certified3` は、有限個の適合する曲面要素と出口に接続されたグラフについて、圧力補正量と要素内の補正係数の組が一意に存在することを証明する。各要素の物理空間で発散は全点で零になり、共有面では両側の外向き法線流束密度が点ごとに打ち消し合う。組み立てた移流形式は任意の適合する区分二次の試験関数・試行関数に対し移流の体積積分に一致する。結論の各項は [`Solved`](../../proofs/formal/SimplexSolution.lean) にまとめた。

近似解については、次の量を独立に評価できる。上限の入力に細密格子や厳密な圧力解は要らない。

|調べる量|用いるデータ|Lean の結論|
|---|---|---|
|物理発散の絶対値|面収支、面積分のずれ、局所方程式の残差|[`curved_bound`](../../proofs/formal/SimplexCurved.lean) は点ごと、[`finite_triangle` と `finite_tetrahedron`](../../proofs/formal/SimplexResidual.lean) は要素全域|
|同じ離散問題を厳密に解いた場合との速度差|任意の圧力反復値、平衡流量の候補、実際の面補正量、局所残差|[`speed_certificate`](../../proofs/formal/SimplexEstimate.lean) は要素全域の成分別上限|
|移流の弱形式と体積積分の差|有限個の発散係数検査と面の適合性|[`tolerance2` と `tolerance3`](../../proofs/formal/SimplexMain.lean) は全要素を組み立てた質量ノルムでの上限|
|予測速度を固定した対流反力の一成分|主問題と補助問題の圧力反復値と平衡候補|[`force_certificate`](../../proofs/formal/SimplexForceEstimate.lean) は反力の変化の区間|
|全出口の逆流量|面の整数係数の細分、圧力反復値と平衡候補|[`certified_backflow2` と `certified_backflow3`](../../proofs/formal/SimplexMain.lean) は適用済みの場と厳密な離散射影の両方の区間|

以下の理論は入力を固定した実数演算を対象にする。圧力は輸送速度の流量を補正するための離散変数である。比較対象は同じ二次要素、同じ予測速度、同じ面重みでの離散問題である。連続方程式の解に対する空間・時間離散誤差、非線形反復が変える予測速度、衝撃波や相変化を含む熱収支は評価に含めない。数式から Python バイナリまでの検証や、浮動小数点の全丸め誤差の証明も別途必要になる。

## 1　要素が一対一に写ることを整数で確認する

$d=2,3$ とし、基準単体 $K=\{x_i\ge0,\ \sum_i x_i\le1\}$ の重心座標を $\lambda_0=1-\sum x_i,\ \lambda_i=x_i$ とおく。頂点を $z_f$ とし、その対面を $f$、外向き面積ベクトルを $n_f=-\nabla\lambda_f$ とする。斜面の $n_0$ は各成分が 1 で、長さによる正規化をしていない。標準的な二次基底 $\lambda_f(2\lambda_f-1),4\lambda_f\lambda_g$ を用い、頂点と辺中点から形状 $F$ と予測速度 $u$ を補間する。[節点表現](../../proofs/formal/SimplexShape.lean) では各辺の中点値を一方向の欄だけに入れ、逆向きの欄と対角は零とする。物理点は $F(x)$、$J_{ai}=\partial_i F_a$ である。

格納座標を整数 $m$ と指数 $h$ の組 $m/2^h$ で与える。共通指数 $k\ge h$ を使い $s=2^k$ とすると、各頂点の $sJ(z_f)$ は整数行列である。[`common_exponent` と `dyadic_jac`](../../proofs/formal/SimplexDyadic.lean) は整数の割り算を含む共通分母化と微分を結ぶ。ビット列からこの組を抽出する処理は仮定に含める。

各列 $i$ ごとに独立に頂点を選ぶ添字列 $w=(w_1,\ldots,w_d)$ に対し、整数行列式を
$$
D_w=\det\big[sJ_{:1}(z_{w_1}),\ldots,sJ_{:d}(z_{w_d})\big]
$$
とする。$\mathcal O(w)$ は添字を並べ替えた相異なる列の集合である。次の式が閉単体全体で成り立つ。
$$
G_w=\frac{d!}{|\mathcal O(w)|}\sum_{v\in\mathcal O(w)}D_v,\qquad
\det J(x)=\sum_w\left(\prod_i\lambda_{w_i}(x)\right)\frac{G_w}{s^d d!}.
$$
[整数展開](../../proofs/formal/SimplexBernstein.lean) と [符号検査](../../proofs/formal/SimplexOrientation.lean) では、$d!/|\mathcal O(w)|$ が整数で、昇順の代表だけを調べれば足りることも示す。代表は三角形で 6 個、四面体で 20 個である。$\sigma\in\{-1,1\}$ と整数 $0<L\le\sigma G_w\le U$ を与えれば
$$
0<\frac{L}{s^d d!}\ \le\ Z(x)=\sigma\det J(x)=|\det J(x)|\ \le\ \frac{U}{s^d d!}.
$$
分母を保った整数比較が本体である。二進浮動小数点への表示値変換はこの不等式の仮定に使わない。

二次写像には [厳密な割線恒等式](../../proofs/formal/SimplexSecant.lean)
$$
F(y)-F(x)=J((x+y)/2)(y-x)
$$
がある。凸な $K$ の中点では $J$ が正則なので各要素は一対一である。さらにコンパクト性から少し広い凸開集合でも正則になり、[`single_chart`](../../proofs/formal/SimplexChart.lean) は要素全体に使える微分可能な逆写像を与える。離れた要素同士が重ならないことは別の幾何検査を要する。

この検査には両方向の限界がある。任意の基準単体内に固定した有限個の検査点で正でも内部で負になる二次三角形が存在する [`hidden_fold`](../../proofs/formal/SimplexFiniteProbe.lean)。一方
$$
F(x,y)=\big((x-1/2)^2/2-y/8,\ (x-1/2)y+x/8\big)
$$
は $\det J\ge1/64$ で一対一だが、細分前の整数係数検査は通らない [`strictly_conservative`](../../proofs/formal/SimplexMain.lean)。判定不能と実際の反転は区別する。

## 2　面と要素内部を分ける

$A=\sigma\,\operatorname{adj}J$ とし $v=A u$ を基準単体へ戻した速度とする。二次写像では $A$ の各列の発散が零になる。したがって
$$
p=\operatorname{div}_x v=\sum_{i,a} A_{ia}\partial_i u_a\in\mathbb P_d,\qquad
v\in\mathbb P_{d+1}^d.
$$
二次元、三次元の [余因子](../../proofs/formal/SimplexTetra.lean) と [連鎖律](../../proofs/formal/SimplexChain.lean) を用い、物理速度 $U$ が $U\circ F=u$ を満たす近傍で $p=Z(\operatorname{div}U)\circ F$ を得る。以下で $r_f$ は $n_f^T v$ の基準面積分、$t_f$ は目標流量であり、各要素の外向きを正とする。

### 圧力グラフ

内部面を両側の符号を反転して一度数える。固定面は重み零とし、出口は圧力零の貯留点につなぐ。有効な面の正の重みを対角行列 $W$、セルごとの外向きの和を $B$ とすると、圧力補正量 $\psi$ と流量 $P$ は
$$
BWB^\top\psi=Br,\qquad P=r-WB^\top\psi .
$$
各セルから正の重みの面をたどって一つ以上の出口に達することを仮定する。これにより、別々の連結成分がある場合にも各成分に出口があれば論証できる。[`graph_kernel`](../../proofs/formal/SimplexGraph.lean) は零空間が自明であることをエネルギーと経路で示す。[`closest_projection`](../../proofs/formal/SimplexProjection.lean) は、平衡と固定流量を満たす候補の中で $P$ が $\sum_{W_f>0}(P_f-r_f)^2/W_f$ を一意に最小化することを証明する。

[`geometric_inertia`](../../proofs/formal/SimplexMobility.lean) は $W_f=(d+1)\mathcal A_f^2/\sum_{K\sim f}\mathcal V_K$ を扱う。隣接要素は一つの所有側で求めた面積 $\mathcal A_f$ を共用する。正のヤコビアンと [求積重みの正値性](../../proofs/formal/SimplexWeights.lean) から、離散体積と離散面積が正になる。曲面の面積に現れる平方根まで多項式求積で厳密になるという仮定は置かない。

### 面流量を指定する補正

面補正量 $\delta_f=t_f-r_f$ に対し [RT0 の補正](../../proofs/formal/SimplexRT.lean) を
$$
R_\delta(x)=(d-1)!\sum_f\delta_f(x-z_f)
$$
とする。各面で $n_f^T R_\delta=(d-1)!\delta_f$、発散は $d!\sum_f\delta_f$ である。面積分はこれで指定値に変わる。残る非定数成分を消す操作が次に必要になる。

### 零法線の多項式補正

$$
H(x)=\operatorname{diag}x-xx^\top,\qquad
\mathcal Lq=-\operatorname{div}(H\nabla q).
$$
[`H_normal`](../../proofs/formal/SimplexPair.lean) により各面で $H n_f=0$ である。$m=|\alpha|$ に対して [`op_mon`](../../proofs/formal/SimplexBubble.lean) は
$$
\mathcal L x^\alpha
=m(m+d)x^\alpha-\sum_{j:\alpha_j>0}\alpha_j^2x^{\alpha-e_j}
$$
を実数の微分で示す。$\mathcal Tq=q(0)+\mathcal Lq$ は全次数順の三角作用素になる。定数列は 1、他の対角 $m(m+d)$ は正で、[`tri_unique`](../../proofs/formal/SimplexTriangle.lean) により任意の有限次で $\mathcal Tq=p$ が一意に解ける。$\bar p=d!\int_K p$ とすると $q(0)=\bar p$ であり、任意の次数 $n$ と $p\in\mathbb P_n$ について
$$
\exists q\in\mathbb P_n,\ p+\operatorname{div}(H\nabla q)=0
\quad\Longleftrightarrow\quad \int_Kp=0 .
$$
[`eliminate2` と `eliminate3`](../../proofs/formal/SimplexRealMean.lean) は実際の反復積分を用いる。平均値に必要な式は $\overline{x^\alpha}=d!\prod_i\alpha_i!/(d+|\alpha|)!$ である。

実装と同じ $x_\alpha=\alpha/d,\ |\alpha|\le d$ の格子で、[`unisolvent`](../../proofs/formal/SimplexSampling.lean) は値から $\mathbb P_d$ の多項式が一意に決まることを示す。$V$ を格子の単項式評価、$L$ を $\mathcal T$ の行列とすると、[`assembled_result`](../../proofs/formal/SimplexAssembly.lean) は任意の右辺に対する $VLc$ の一意可解性を与える。$q_c$ は係数 $c$ の多項式である。補正後の速度は
$$
v_c=v+R_\delta+H\nabla q_c,\qquad
w_c=u+\frac JZ(R_\delta+H\nabla q_c).
$$
$VLc=p|_{\mathrm{grid}}$ なら $\operatorname{div}v_c=d!\sum_f t_f$ なので、グラフの平衡が全点での物理発散零と同値になる。

## 3　共有面と移流行列

共有面で頂点・辺中点の形状と予測速度が対応し、両側の外向きが逆であることを検査する。頂点の並べ替えを $e$、対応する重心座標の変換の線形部分を $L_e$ とする。向きの判定は $\sigma_{\rm left}\det L_e=-\sigma_{\rm right}$ である。[接線方向の一致](../../proofs/formal/SimplexTangential.lean) から、両ヤコビアンの差 $J_{\rm right}L_e-J_{\rm left}$ は $b n_f^\top$ の形になる。[行列式の一次変化](../../proofs/formal/SimplexDensity.lean) と [重心座標の積分](../../proofs/formal/SimplexFacet.lean) により、面上の点ごとの法線流束、積分流量、連続な二次関数を二つ掛けた面積分が両側で相殺する。面流量の補正が両側で逆符号なら、この相殺は補正後にも保たれる。

外向きは速度が零でも検査できる。対頂点を最後に置く局所番号 $e$ で、面の第 0 頂点から対頂点に向く微分は $4 X_{0d}-3 X_0-X_d$ である。面接線を二次元では右に 90 度回転し、三次元では順に外積を取り、この微分と内積を取ると、それぞれ $-\det(JL_e)$ と $\det(JL_e)$ になる。[`sense_pair2` と `sense_pair3`](../../proofs/formal/SimplexFaceSense.lean) は、面を同じ頂点順にそろえたとき、両側の検査符号が逆である条件と上の向きの条件が同値であることを示す。

実装での比較には要素の符号と添字の偶奇だけを使える。局所頂点番号を $0,\ldots,d$、対頂点の番号を $j$ とし、残る頂点を局所順に並べ、その全体節点番号の転倒数を $I$ とする。対頂点を末尾へ動かす隣接交換は $d-j$ 回、それ以外の整列は偶奇が $I$ の交換で済む。重心座標の置換の行列式はその符号なので、
$$
 \sigma\det L_e=\sigma(-1)^{d-j+I}.
$$
両側に共通な $(-1)^d$ を取り除くと `Faces` の比較値 $\sigma(-1)^{j+I}$ が得られる。Lean では [`opposite_labels`](../../proofs/formal/SimplexRelabel.lean) により行列式までの同値性を証明している。配列上で転倒数を使う部分は第 6 節の有限比較で確認した。

座標と予測速度の整数化の倍率を $s,t$ とする。速度の二次基底と $d-1$ 個の接線の積の各項は面上の重心座標の単項式で、次数は $d+1$ 以下である。対頂点の座標を含む項は消え、残る項の面積分は $\prod_j\alpha_j!/(d-1+|\alpha|)!$ となる。[`integer_table`](../../proofs/formal/SimplexFaceTable.lean) で積分表の関係を、[`dyadic_rate2` と `dyadic_rate3`](../../proofs/formal/SimplexDyadicFlux.lean) で向きの整数検査値が非零であり、圧力グラフに入る $r_f$ が整数分子と共通分母 $(2d)!s^{d-1}t$ の比になることを示した。対頂点を含む零項を省く最適化や、配列添字の実装は別途照合する。

**面の総流量の一致だけで適合性を代用できない。** [`mismatched_edges`](../../proofs/formal/SimplexMismatch.lean) は、二つの三角形写像 $F_1(x,y)=(x,y)$ と $F_2(x,y)=(x,-x(1-x)-y)$ を用いる。ヤコビアン行列式はそれぞれ $1,-1$ である。$y=0$ の辺の両端が同じでも、中点がずれている。一定速度 $(1,0)$ で両側の外向き流量の和は零だが、$x$ を掛けた一次モーメントの和は $-1/6$ になる。このような入力は前提から除く。

$v_c$ による移流の体積形式を $\mathcal A(p,q)=\int_K p\,v_c\cdot\nabla q$、対称な境界項を $F(p,q)=\sum_f\int_f p q\,n_f^T v_c$ と書く。反対称化した形式を
$$
\mathcal S(p,q)=\tfrac12\{\mathcal A(p,q)-\mathcal A(q,p)+F(p,q)\}
$$
とする。全要素の和をとると、内部面を消去して外部の境界項だけを足せばよい。$p,q$ が二次なら体積項の次数は $d+4$ 以下、面の項は $d+5$ 以下である。法線で消える内部補正を削除しても、一般の予測速度に対し面の次数は $d+5$ に達し得る。

|次元|体積の目標次数と使用点数|面の目標次数と使用点数|
|---|---|---|
|三角形|6 次まで、$4^2$ 点|7 次まで、4 点|
|四面体|7 次まで、$4^3$ 点|8 次まで、$5^2$ 点|

ここでの目標次数は全対象の積をそのまま厳密に積分する十分条件である。点数の最少性は主張しない。1 変数の重み $k(1-t)^{k-1}$ に対し、直交多項式の根の分離、モーメント方程式、次数 $2n-1$ までの再現を [4 点](../../proofs/formal/SimplexFourth.lean)、[5 点](../../proofs/formal/SimplexFifth.lean) で証明している。三角形の組み立て証明に登場する補助規則 `planeRule5` は、4 点規則の並べ替え不変性を証明するためだけに使う。

[`exact_alias`](../../proofs/formal/SimplexAlias.lean) は求積次数が足りないときの例である。四面体で $F=((1+ay)x,y,(1+ay)z)$、予測速度 $(0,y^2,0)$、全ての目標流量を零とする。面積分と要素内発散を厳密に零にしても、体積を各方向 3 点、面を各方向 3 点で積分すると
$$
\mathcal S(y^2,1)=-a^2/9800 .
$$
面を各方向 4 点にすればこの試験値は零になる。$a=1$ の原因は 6 次モーメントの差 $1/28-87/2450=1/4900$ である。全ての二次関数対に対する [`consistent3`](../../proofs/formal/SimplexAdvection.lean) は表の 4 点、5 点を使う。

## 4　参照解を使わない誤差評価

### 物理発散と移流の誤差

実際に使った予測流量を $\hat r$、目標を $t$ とし $\delta=t-\hat r$ とする。格子の方程式残差を $e_\alpha=p(x_\alpha)-(VLc)_\alpha$、対応するラグランジュ基底を $l_\alpha$ とおく。[`curved_identity`](../../proofs/formal/SimplexCurved.lean) が与える符号付きの収支は
$$
Z(x)(\operatorname{div}W_c)(F(x))
=\underbrace{d!\sum_f t_f}_{\text{グラフの残差}}
 +\underbrace{d!\sum_f(r_f-\hat r_f)}_{\text{面積分のずれ}}
 +\underbrace{\sum_\alpha e_\alpha(l_\alpha(x)-\bar l_\alpha)}_{\text{局所方程式の残差}} .
$$
ここで $W_c$ は物理空間での速度、$w_c=W_c\circ F$ はその基準単体表示である。最初の二項の和を $b$ とし、$|e_\alpha|\le\epsilon_\alpha$ なら各点の絶対値上限は
$$
\frac{|b|+\sum_\alpha\epsilon_\alpha|l_\alpha(x)-\bar l_\alpha|}{Z(x)} .
$$
面補正を固定し、実数の局所係数を任意に選べる場合は、点を指定するたびに等号を実現する係数が存在する [`curved_attained`](../../proofs/formal/SimplexCurved.lean)。一組の係数で全点同時に上限に達するという主張ではない。

全域の上限を一度に調べるには、上式の符号付き分子を次数 $d$ の Bernstein 係数 $C_w$ で表す。格子点で $b+e_\alpha-\sum_\beta e_\beta\bar l_\beta$ と一致すれば、[`sampled_expansion`](../../proofs/formal/SimplexControls.lean) から全域で一致する。$Z$ の係数を $H_w^Z=\sigma G_w/(s^d d!)$ とすると、昇順代表すべてで $|C_w|\le T H_w^Z$ なら単体上の物理発散の絶対値は $T$ 以下である。分子と分母の同じ係数位置を比較するので、分母全体を最小値で置き換える必要がない。

要素ごとの $D_i=\operatorname{div}v_{c,i}$ に対し、両側の面の試験積分を内部面について加えた量を $I_{\rm int}$ とおく。外部境界だけを加えた組み立てでは [`jump_identity`](../../proofs/formal/SimplexWeakError.lean) により
$$
2(\mathcal S_{\rm ext}-\mathcal A)(p,q)+I_{\rm int}(p,q)=\sum_i\int_K D_i\,p_i q_i .
$$
$T\ge0$ で全要素に $|D_i|\le T Z_i$ が成り立ち、共有面で $I_{\rm int}=0$ なら
$$
|(\mathcal S_{\rm ext}-\mathcal A)(p,q)|
\le \tfrac T2\,\|p\|_M\|q\|_M,\qquad
\|p\|_M^2=\sum_i\int_K Z_i p_i^2 .
$$
この [組み立て後の検査](../../proofs/formal/SimplexTolerance.lean) は任意の適合する二次関数対に有効で、セル収支の厳密な平衡は仮定しない。`tolerance2` と `tolerance3` の引数 `t` には、厳密な面積分に適用済み増分を足した $w=r+\delta=r+t-\hat r$ を渡す。これにより、[`changes`](../../proofs/formal/SimplexMesh.lean) が厳密な流量を引いた後に $\delta$ が残る。共有面の両側で $\delta$ が逆符号なら $w$ も逆符号になる。

### 速度差の全域上限

同じ入力のグラフ射影を $P$、任意の圧力反復値から作った流量を $Q$、固定面と収支を正確に満たす任意の候補を $S$ とする。$E(v)=\sum_{W_f>0}v_f^2/W_f$ と書く。内部面は一度だけ数える。[`sphere`](../../proofs/formal/SimplexSphere.lean) は直交性から
$$
 E(2P-S-Q)=E(S-Q)
$$
を得る。[`repair_feasible`](../../proofs/formal/SimplexRoute.lean) では、各セルから一つの出口に単位流量を流す経路の線形結合で $S$ を構成できる。各面で $b_f\ge0,\ b_f^2\ge W_f E(S-Q)$ として、実際に用いた補正量を $\delta_f$ とすれば
$$
|(P_f-r_f)-\delta_f|\le
\beta_f=\frac{|2(\delta_f+r_f)-S_f-Q_f|+b_f}{2}.
$$

$h_\alpha=\mathcal T^{-1} l_\alpha$ とし、[`mode_column_test`](../../proofs/formal/SimplexModes.lean) の逆行列の各列を使って $h_\alpha=\sum_\nu c_{\nu\alpha}x^\nu$ と書く。$K_\alpha=\tfrac12\sum_\nu |\nu|\,|c_{\nu\alpha}|$ は形状と無関係である。$B_j$ は全頂点でのヤコビアンの第 $j$ 行の絶対値和の上限、$L_Z>0$ は $Z$ の下限とする。[`H_bound`](../../proofs/formal/SimplexCovariance.lean) の $\|H\|_\infty\le1/2$ と頂点での行和から [`speed_certificate`](../../proofs/formal/SimplexEstimate.lean) は
$$
\sup_{x\in K}|w^*_j(x)-w_{c,j}(x)|
\le\frac{B_j}{L_Z}
\left((d-1)!\sum_f\beta_f+\sum_\alpha K_\alpha\epsilon_\alpha\right)
$$
を与える。$w^*$ は厳密なグラフ射影と要素内補正による離散速度である。点ごとの応答係数を使う [`velocity_attained`](../../proofs/formal/SimplexVelocity.lean) では、面と局所残差の独立な絶対値制約の下で等号を実現できる。グラフ制約を追加した上式の全域上限に鋭さは要求しない。

### 固定した弱形式反力

形状、試験関数、速度、要素内補正係数を固定し、面流量だけを変える。反力の境界項に入る各面では、[`Supported`](../../proofs/formal/SimplexForceEstimate.lean) の条件を置く。すなわち、面重みが零で適用流量が予測流量と等しいか、試験関数と試行関数の積が面全体で零とする。[`global_response`](../../proofs/formal/SimplexLoad.lean) は、予測速度を固定した対流反力の変化を面流量の変化の一次式にする。局所係数の分母は $2(d+4)!$、すなわち三角形で 1440、四面体で 10080 である。格納速度に共通分母を用いると、その分も乗じる。速度・圧力を解き直す際に生じる総反力の変化は別途評価を要する。

ここで $\mathcal F$ を固定した対流反力の一成分とし、$w$ を適用済みの面流量とする。各内部面の向きを一つ決め、両側の寄与を符号付きでまとめた一次係数を $\ell$ と書く。各外部面は所有側から外向きとする。この表記では $w$ も内部面の両側で逆符号を取り、固定面の流量を保つものとする。正の重みを持つ外部面では試験関数と試行関数の積が零ならば
$$
 \mathcal F(P)-\mathcal F(w)=\ell^\top(P-w).
$$
共有面の両側に異なる局所係数を持つ場合も、[`dual_functional`](../../proofs/formal/SimplexDualPair.lean) が平衡流量の差での二重計上を処理する。

$\langle a,b\rangle=\sum_{W_f>0}a_f b_f/W_f$ と置く。任意の補助ポテンシャル $y$ で $A=W(\ell-B^\top y)$ とし、$D$ は $BD=0$、固定面で $D_f=0$ を満たす補助流量とする。$S$ の構成に用いた経路は [`repair_dual`](../../proofs/formal/SimplexForceEstimate.lean) により $D$ にも使える。次の量は厳密な圧力を知らずに計算できる。
$$
 C_{\mathcal F}=\ell^\top(S-w)+\tfrac12\langle A+D,Q-S\rangle .
$$
[`goal_identity`](../../proofs/formal/SimplexGoalEstimate.lean) で、$2(\ell^\top(P-w)-C_{\mathcal F})=\langle A-D,2P-S-Q\rangle$ が分かる。したがって [`force_certificate`](../../proofs/formal/SimplexForceEstimate.lean) から
$$
 \left|\mathcal F(P)-\mathcal F(w)-C_{\mathcal F}\right|
 \le \tfrac12\sqrt{E(A-D)\,E(S-Q)} .
$$
Lean では平方根を評価せず、右辺の根号内を上から押さえる $b^2$ と $b\ge0$ を提示して半径 $b/2$ を得る。主問題、補助問題のどちらかの差が零なら反力変化が一意に決まる。面ごとの絶対値の和を取る前に、目標とする一成分の符号付き寄与を使える点が利点である。

## 5　逆流する部分だけの流量を囲む

出口で向きの異なる流れが同時にあると、面の正味流量が正でも逆流量は正になり得る。局所番号で最後の頂点の対面を $f$ とする。面上で外向き法線流束を $q$ とし、逆流量を
$$
Q^-=\int_f\max(0,-q),\qquad
q=n_f^\top v+(d-1)!\delta_f
$$
と置く。面のパラメータを並べ替える場合は、法線と速度を同じ物理点に合わせる。$Q^-$ は基準面の通常の反復積分である。法線流束には物理面の面積因子が入っている。任意の内部補正 $H\nabla q_c$ は結果を変えない。

### 節点から積分区間へ

格納した二次の座標と速度、使った面補正量を二進有理数として扱う。以下の制御係数の式では $B$ は共通分母、$K$ は代表の個数を表す。座標の倍率を $s$、速度と面補正量の倍率を $t$ とする。二次の制御点の 2 倍は、頂点値 $X_i$ と中点値 $X_{ij}$ を使って
$$
C^X_{ii}=2X_i,\qquad C^X_{ij}=4X_{ij}-X_i-X_j\quad(i\ne j)
$$
となる。第 $j$ 接線は $C^X_{ij}-C^X_{i0}$ の重心座標による線形補間である。速度の二次式と $d-1$ 本の接線の積を同じ単項式ごとに集める。$p=d+1$ として、順番だけが違う列の和に $p!/|\mathcal O(w)|$ を掛け、向きを直し、定数項 $B(d-1)!\delta_f$ を足す。得られる整数係数を $h_w$ とすると
$$
B=2p!\,s^{d-1}t,\qquad Bq(x)=\sum_{w}\left(\prod_{j=1}^{p}\lambda_{w_j}(x)\right)h_w .
$$
[`outlet_profile2` と `outlet_profile3`](../../proofs/formal/SimplexOutlet.lean) はこの等式を面上の全点で与える。$w$ に対頂点があると重心座標の積が消える。対頂点を使わない昇順代表の個数 $K$ は辺で 4、三角形の面で 15 である。

代表ごとの積分重みは等しい。以下の総和はこの代表だけを取る。$m=K(d-1)!\,B\,Q^-$ に対して
$$
 \max(0,-\textstyle\sum_w h_w)\le m\le \sum_w\max(0,-h_w).
$$
さらに $v_i=-h_{i\cdots i}$、$r_w=-p h_w-\sum_j v_{w_j}$ とする。$r_w$ の下限と上限を $\ell,u$、$A_r=\sum_i\lambda_i(pv_i+r)$ とすると
$$
 \frac Kp\operatorname{mean}_f\max(0,A_\ell)\le m\le
 \frac Kp\operatorname{mean}_f\max(0,A_u).
$$
[`intersect_bounds`](../../proofs/formal/SimplexAffineBound.lean) はこの二区間の共通部分を取る。例えば $A$ の頂点値を $a\le b\le c$ と並べた三角形で $a<0<c$ なら、$\max(0,A)$ の平均は
$$
\begin{cases}
 c^3/[3(c-a)(c-b)] & b\le 0,\\
 (a+b+c)/3-a^3/[3(b-a)(c-a)] & b>0 .
\end{cases}
$$
[`triangle_ratio`](../../proofs/formal/SimplexIntegerMeans.lean) は重複値や零を含む全ての符号の組と並べ替えで分母の正値性と値を保証する。[`rounded_leaf`](../../proofs/formal/SimplexLeaf.lean) で $K/p$ を掛けた平均を整数の下向き・上向きに丸める。

### 細分で狭める

頂点 $i$ を $j$ へ比率 $r/(r+u)$ だけ動かす。反対側では $j$ を $i$ へ $u/(r+u)$ だけ動かす。$r,u$ は正の整数である。列 $w$ に $i$ が $c$ 回あるとき、$k$ 個を $j$ に変えて整列した列を $w_k$ とする。最初の子で体積比を含めた整数係数は
$$
 h'_w=\sum_{k=0}^{c}\binom ck\, r^k u^{c-k+1}(r+u)^{p-c} h_{w_k}.
$$
[`restrict_row`](../../proofs/formal/SimplexBinomial.lean) はどの $k$ 個を選んでもよいことを示す。二つの子の係数を $h',h''$ とすると、[`split_mass`](../../proofs/formal/SimplexSplitMass.lean) により、規格化された逆流量は
$$
 m(h)=\frac{m(h')+m(h'')}{(r+u)^{p+1}}.
$$
符号の変化点の数や位置は仮定していない。辺の端や面の頂点が全て流出を示しても、内部の逆流が計算から消えない。

[`Refined`](../../proofs/formal/SimplexRefinement.lean) は、$r+u=8$ の任意の切り方と停止深さを許す有限の証明木である。最初に $2^g$ 倍し最大深さを $n$ とする。各葉の整数区間に未使用の深さに対応する倍率を掛けて加算した分子を $a,b$ とすると、[`adaptive2` と `adaptive3`](../../proofs/formal/SimplexBackflowCertificate.lean) より
$$
 \frac aD\le Q^-\le\frac bD,\qquad
 D=K(d-1)!\, B\, 2^{g+3(d+2)n} .
$$
現在の実装の $g=80,n=32$ はこの一例である。証明では座標と速度の倍率をそれぞれ対象要素の全節点、速度側はさらに適用済みの面補正量を整数化できる大きさに取る。各面で異なる内部の分母を使える。[`Partitions`](../../proofs/formal/SimplexPartitions.lean) により整数の交差積を検査して共通の分母に合わせ、全出口で足し、複数回の分割から得た区間の共通部分を取れる。[`outward_checked`](../../proofs/formal/SimplexEnclosure.lean) は最終出力の有理数が交差積検査に通れば包含が保たれることを示す。実行時のヒープ操作、ビット列の変換、停止時に所望の区間幅を達成することは検証対象に含めない。

### 圧力補正を厳密に解いた場合の逆流量

ここから先は、保存済みの場に対する逆流量の区間を、同じ離散問題の厳密な射影に対する区間へ広げる理論である。$O$ を正の重みを持つ全ての外部面とし、$w=r+\delta$ とする。$r$ は節点値を厳密に積分した流量、$\delta$ は実際に適用した面補正量である。$P,Q,S,E$ は第 4 節と同じ記号で、$\mathcal B_f(w)$ は流量 $w_f$ を与える補正後の面の逆流量である。

面流量を $h=P_f-w_f$ だけ変えると、法線流束密度は $(d-1)!h$ だけ変わる。$2\max(0,-x)+x=|x|$ と三角不等式から [`inward_change`](../../proofs/formal/SimplexOutletError.lean) は
$$
 \big|2(\mathcal B_f(P)-\mathcal B_f(w))+h\big|\le |h|
$$
を与える。平衡と固定面の条件から $\sum_O P_f=\sum_O S_f$ である。第 4 節の直交性と重み付き Cauchy–Schwarz 不等式を全出口の和に一度だけ使うと
$$
 \sum_{f\in O}|2P_f-S_f-Q_f|\le b_0,\qquad
 b_0\ge0,\quad b_0^2\ge\left(\sum_{f\in O}W_f\right)E(S-Q)
$$
を得る [`outlet_sphere`](../../proofs/formal/SimplexOutletGraph.lean)。$\mathcal B=\sum_O\mathcal B_f$ として
$$
 C=\tfrac12\sum_{f\in O}(S_f-w_f),\qquad
 R=\tfrac14\left(\sum_{f\in O}|S_f+Q_f-2w_f|+b_0\right)
$$
と置く。[`outlet_error`](../../proofs/formal/SimplexOutletError.lean) の結論は $|\mathcal B(P)-\mathcal B(w)+C|\le R$ である。特に補助的に $w=(S+Q)/2$ を選んだ場合は $R=b_0/4$ である。その場合も $\mathcal B(w)$ の区間に用いる面補正量が証明の入力条件を満たすことを確認する。

**最終的な検査値**は、全出口の $\mathcal B(w)$ を囲う区間 $[a/D,b/D]$ を用いて
$$
 \left|\mathcal B(P)-\left(\frac{a+b}{2D}-C\right)\right|
 \le \frac{b-a}{2D} + R .
$$
[`certified_backflow2` と `certified_backflow3`](../../proofs/formal/SimplexMain.lean) は、[`Checked`](../../proofs/formal/SimplexNodal.lean) に加え、面の対応、面ごとの整数証明木、平衡候補 $S$、圧力反復値と $b_0$ の検査を仮定し、[`BackflowGuarantee`](../../proofs/formal/SimplexDischarge.lean) を任意の内部係数について与える。内部の補正係数の精度はこの上限に現れない。節点予測速度、幾何、面重みは共通であり、別の予測速度への変化や入口面積で割る操作は扱っていない。現行の `solvers/outlet.py` は保存済みの場の区間を計算する。[保存した計算を読むコマンド](../../../kasumi-cae/solvers/outlet_projection.py) で $C,R$ を求め、厳密な離散射影に対する区間も得られる。

## 6　実装との照合

格納済みの有理数を `Fraction` に戻し、節点補間行列の逆、単項式の微分、積分を独立に計算した。形状は合成した小規模格子で、実機形状による妥当性評価は別に必要である。整数・有理数の照合箇所では等号を要求した。

|照合した対象|三角形|四面体|
|---|---:|---:|
|正負両向きの曲面要素|18|36|
|行列式の整数制御係数の一致|108|720|
|予測速度の面流量の一致|54|144|
|固定反力の局所テンソルの一致|108|400|
|内部補正行列の比較成分数|204|2,760|
|同じ比較での最大絶対差|$6.94\times10^{-18}$|$1.77\times10^{-16}$|
|隣接二要素で第二要素の全頂点順|6|24|
|輸送速度の最大絶対差|$2.776\times10^{-16}$|$7.216\times10^{-16}$|
|移流行列の最大絶対差|$1.804\times10^{-16}$|$8.587\times10^{-17}$|
|補正後の出口制御係数の一致|216|2,160|
|子要素への制限行列の整数成分の一致|224|9,450|

- **幾何と求積**　34 検査点で行列式が正でも内部で $-1/4194304$ になる例と、第 1 節で挙げた正則だが判定が保留になる例の両方を整数検査が拒否した。第 3 節の $a=1$ の四面体で、体積と面を各 3 点としたときの試験値は $-0.000102040816327$ である。体積 4 点と面 5 点では $-3.14\times10^{-18}$ になった。
- **適合性**　中点をずらした例で、旧経路ではセルの収支が零、一次試験の残差が $1/12$ だった。再検査した `Faces` は中点不一致を拒否した。二要素の全頂点順を組み合わせると三角形で 36 組、四面体で 576 組となる。格子全体の節点番号も各組で並べ直した。共通面の向きについて、速度零でも `Faces` と `moments.integrated` は両側に置いた全 612 組を受理し、同じ側に置いて重ねた全 612 組を拒否した。`Faces` は要素の向きを使い回す経路と再計算する経路の両方で確認した。これらは意図的に作った入力で、自動格子生成での不具合の発生は示さない。
- **誤差上限**　圧力、補正流量、格子上の残差を人為的にずらした二要素について、質量ノルム上限に対する試験値の絶対値の比は 0.218703、0.185389 だった。速度差を独立の Bernstein 展開で上から押さえた値と第 4 節の上限の比は最大 0.29047、0.24451 だった。これらは合成例での比である。
- **反力**　8 組の曲面二要素で 20 成分を直接積分した。主問題と補助問題の反復値を組み替えた 100 例で、符号付き誤差の恒等式と半径の上限が成立した。少なくとも一方の差を零にした 60 例では半径が零になり、区間の中心が非零の符号付き反力差と一致した。
- **逆流**　整数のアフィン関数の正の部分を線分と多角形の切断から積分した 1,452 例、整数の両端を照合した 776 例が一致した。内部だけで符号が変わる場合を含む 3 次・4 次の一変数多項式を各 10 例、各次元の合算も含めて解析積分と比較し、全て区間内だった。個別検査と合算を含む区間幅の最大値は三角形で $1.61\times10^{-21}$、四面体で $1.09\times10^{-8}$ だった。圧力の摂動を含む 72 例で第 5 節の中心と半径を確認し、このうち 18 例は実装が返した浮動小数点の区間とも照合した。

これらの比較では、二進格納値の有理数としての厳密値と、配列計算の小さな差を分けて記録した。数値の大小から、任意の形状や大規模格子で同じ差に収まるとは結論できない。

## 7　保存した圧力場から逆流量を再検査する

[第19稿の 4 格子](../force-write/)を固定し、保存した圧力を試行値とした。出口とは、隣接セルが一つで圧力補正を許した面の全体である。各面で Bernstein 係数を全て積分して、二次速度の厳密な面流量に適用した RT0 の増分を足した値と一致することを検査した。第 2 節の全ての面を含む記法では、収支残差は $B Q$ である。実装は自由面 $F$ と固定面 $D$ を分け、$b=-B_D r_D$ として同じ残差を $B_F Q_F-b$ で求める。これを出口まで木に沿って流し、得られた流量を $h$ とおく。$S=Q-h$ は平衡する。$E(S-Q)$ の整数による上側評価から正の有理数 $a/b$ の平方根を取る際は $\lceil\sqrt{ab}\rceil/b$ を使い、零は零として扱う。

下表の流量は指定入口面積で割る前の無次元量である。区間は読みやすい桁でさらに外側へ広げ、$R$ も切り上げた。リンク先に厳密な有理数と外向きに丸めた二進倍精度値を収録する。

| 格子 | 出口面数 | 厳密な離散射影に対する逆流量の区間 | $R$ の上限 |
|---|---:|---|---:|
| [drag](outlet/drag.json) | 4 | [0.0002106840185650, 0.0002106840185671] | $1.027\times10^{-15}$ |
| [cylinder](outlet/cylinder.json) | 3 | [0.1003078409476476, 0.1003078409476509] | $1.577\times10^{-15}$ |
| [cube-x](outlet/cube-x.json) | 6 | [0.0004214621223160, 0.0004214623596273] | $1.745\times10^{-15}$ |
| [cube-z](outlet/cube-z.json) | 22 | [0.0000405067990327, 0.0000405070306525] | $1.413\times10^{-15}$ |

`cylinder` では無次元の指定入口流量が 1 で、どちらの端点でも逆流率は 10% を超える。圧力方程式を解き切ったとしても、形状・予測速度・面重みを固定する限り 0.1% の検査を通らない。この結論は、入口圧力や非線形反復を変えた別の流れには適用しない。三次元の 2 例では逆流積分の区間幅が、圧力の近似に由来する幅 $2R$ より大きい。

[照合コード](../../../kasumi-cae/tests/test_outlet_projection.py)では、保存格子を有理数で再積分し、離散圧力を独立の疎消去で厳密に解いた。各出口の差を $h_f=P_f-w_f$ とすると、$\sum_O h_f=2C$ と $\sum_O|h_f|\le2R$ が成り立つ。これは検査用の直接解であり、出力の区間計算では使わない。

さらに、基準単体上で速度の第 $d$ 成分を $c-x_1-a x_d$、残りを零とした。出口は $x_d=0$ の面だけとする。全体の発散積分が $-a/d!$ なので必要な増分は $a/d!$ である。任意の増分 $\delta$ で $r=c-(d-1)!\delta$ とすると、逆流量は
$$
 \int_0^1 (r-t)_+(1-t)^{d-2}\,dt .
$$
この積分の有理数値と 2 次元 48 条件、3 次元 192 条件の両区間を照合した。二つの連結成分を独立に持つ 16 条件では、面番号と内部面の向きを変えて再検査し、一方の成分の全出口を閉じた 16 条件を拒否した。

**形式化とプログラムの接点**　出口で使うデータに限った共通分母をプログラムが選ぶのに対し、Lean の節点仮定は要素全体を覆う。全節点のために座標・速度の分母の二進指数を $\Delta_x,\Delta_u$ 増やすと、制御係数と分母は $2^j$ 倍になる。ただし $j=(d-1)\Delta_x+\Delta_u$。$j\le80$ のとき、最初のガードビット数を $80-j$ として同じ整数に合わせられる。表の順で 80、78、79、80 とし、35 面 448 係数の根と分母を照合した。大きな指数差を一般に吸収できるという主張はしない。分割履歴を Lean の証明木に変換する処理は未実装であり、ここでの値は Lean カーネルが直接評価した数値ではない。

## 8　再現手順

リポジトリ直下から次を実行する。アプリの計算を再実行せずに `projection.npz` だけから検査できる。

```sh
make -C kasumi-cae check-simplex
cd kasumi-cae
build/runtime/bin/python -B -m solvers.outlet_projection ../research/records/force-write/cylinder
PYTHONPATH=. build/runtime/bin/python -B -W error -m unittest discover -s tests -p 'test_outlet_projection.py'
cd ../research
python3 verify.py simplex
python3 -B check_records.py
```

[共通手順](../../README.md)の Lean 4.19.0、mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` を使用する。`SimplexMain` の推移的依存は 138 モジュール、明示的に命名した定理・補題 1,004 件、コンパイラ生成分を含むカーネルでの定理 1,830 件である。定理は [対応表](claims.tsv) で節とファイルを特定できる。実行時の数値比較には[固定パッケージ](../../../kasumi-cae/requirements.txt)を使う。検査対象は離散したモデル内の各項であり、実験値との一致や新規性の優先権は確立していない。

## 9　先行研究との関係

曲面要素での発散零、圧力補正、ヤコビアンの符号検査にはそれぞれ先例がある。[Neilan・Otus](https://arxiv.org/abs/2008.06429) と [Chen・Liu](https://arxiv.org/abs/2604.12769) は曲面領域での要素構成を、[Lederer ら](https://arxiv.org/abs/1609.03701)は局所の流束平衡を使った再構成を、[Piatkowski・Bastian](https://arxiv.org/abs/1912.10242) は圧力射影での発散零の再構成を扱う。[Aktaş・Xu の式 (1.2)](https://arxiv.org/pdf/1111.2994) で Jacobi パラメータを零にした作用素は、第 2 節の $\mathcal L$ と符号を逆にしたものに当たる。[Johnen ら](https://doi.org/10.1016/j.jcp.2012.08.051)は多項式写像のヤコビアンを Bernstein 形式で囲う。

今回の検討点は、曲面二次単体での面流量を保つ局所補正、法線流束の正負を区別する積分、全出口に共通の圧力誤差評価を一つの形式化で結び付けたことにある。とくに第 5 節では総流量の符号付き変化を使って区間の中心をずらす。圧力の近似が逆流量の判定を変え得るかを、格納した速度・形状に対して調べられる。[文献と照合範囲](../../output/pdf/simplex.pdf)は英語原稿の第 10 節に記載した。
