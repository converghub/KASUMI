# 多数の回転楕円体と面速度を同時に更新する力積法

**三次元で複数の物体が同じセルに力積を返すとき、更新前の局所荷重から運動エネルギーの減少量を下から保証できる。** 支持点ごとに整数へ丸めると、この保証が破れる。そこで丸めた後の力積を受理する条件も、支持点ごとに判定できる形で導いた。どちらも物体数、セルを共有する支持点数、正の質量比に一律の上限を置かない。

さらに、同じ力積の計算を線形作用素にすると、物体と流体のすべりを消す問題と有限抵抗の問題を同じ部分空間で解ける。厳密演算では、自由面が $N_f$ 枚、物体が $N_b$ 個なら、ゼロから始めた共役勾配法の終了回数は両問題とも高々 $\min(18N_b,6N_b+N_f)$ 回である。有限抵抗には計算中の残差から求まる鋭い誤差上限がある。

対象は**姿勢・位置・質量を固定した交換の一段**である。以下で「減少」は更新前から更新後を引いた量を表す。衝撃波、粘性、圧力、移流、相変化、接触、重力、姿勢更新はこの段の外に置く。速度の大きさに制限は置かないが、圧縮性流れの全時間積分の誤差や、失ったエネルギーの各相への熱配分は決まらない。優先権や既存手法に対する速度優位は本稿では判定しない。

主要定理は [GrainExchangeMain.lean](../../proofs/formal/GrainExchangeMain.lean) の `Kasumi.GrainExchange` 名前空間にある。

| 結論 | 宣言 |
|---|---|
| 実数での同時更新、散逸下限、運動量、角運動量のずれ | `proposal_result` |
| 丸め後の局所受理条件、厳密な分解、選別した保証の最大性 | `guarded_result` |
| 完全なすべり除去、反復上限、途中で打ち切ったときの散逸 | `solver_result` |
| 有限抵抗、保存した速度に対する誤差上限 | `implicit_result` |

## 1　質量・慣性・仕事を再現する六つの支持点

質量 $M>0$、中心 $x$、並進速度 $v$、角速度 $\omega$、単位対称軸 $n$、赤道半径 $a>0$、極半径 $c>0$ の均質な回転楕円体を考える。$H=aI+(c-a)nn^\top$ とする。各物体について

$$
 r_q=\pm\sqrt{3/5}\,H e_j,\qquad
 X_q=x+r_q,\quad \mu_q=M/6,\quad s_q=v+\omega\times r_q,\qquad j=1,2,3.
$$

これらは内部の積分点である。表面で境界条件を課す点や接触判定点には使わない。

[体積積分](../../proofs/formal/GrainExchangeVolume.lean) では、単位球の正規化球座標に $H$ を作用させる。動径 $r\in[0,1]$ の重みは $3r^2$、極角の余弦の絶対値は $[0,1]$ 一様、方位角は一周一様とする。四象限と対蹠点を組にした八方向の平均を第一象限で積分し、総質量 $M$ を掛ける。`six_integral` は、$[f(y)+f(-y)]/2=C+Q(y,y)$ が成り立つ任意の双線形形式 $Q$ について、この積分が $\sum_q \mu_q f(r_q)$ と一致することを示す。正規化した球座標で積分を定義しており、一般の座標変換定理から体積測度を構成する段階は含めていない。

[モーメント](../../proofs/formal/GrainExchangeGeometry.lean) と [運動エネルギー](../../proofs/formal/GrainExchangeUniform.lean) は

$$
 \sum_q\mu_q=M,\quad \sum_q\mu_q r_q=0,\quad
 \sum_q\mu_q r_q r_q^\top=\frac M5 H^2,\quad
 \sum_q\mu_q |s_q|^2=M|v|^2+\omega\cdot I_b\omega.
$$

軸まわりの慣性は $2Ma^2/5$、横は $M(a^2+c^2)/5$。支持点に任意の力積 $J_q$ を与え、

$$
 M\Delta v=\sum_q J_q,\qquad I_b\Delta\omega=\sum_q r_q\times J_q,\qquad
 \Delta s_q=\Delta v+\Delta\omega\times r_q
$$

とする。剛体仕事は $v\cdot\sum_q J_q+\omega\cdot\sum_q r_q\times J_q=\sum_q s_q\cdot J_q$。$\Delta s$ は $J_q/\mu_q$ の質量重み付き剛体速度空間への直交射影である。差の二乗和

$$
 R(J)=\sum_q\mu_q |\Delta s_q-J_q/\mu_q|^2
$$

は支持点の二次費用 $\sum_q |J_q|^2/\mu_q$ と実際の剛体増分の二次費用の差に一致する。[一意な最小二乗解](../../proofs/formal/GrainExchangeProjection.lean) と [有限個の物体への拡張](../../proofs/formal/GrainExchangePopulation.lean) を証明した。以後、$q$ は全物体の全支持点にわたる。

## 2　セル・面との双方向交換

セル質量を $m_i>0$、法線方向 $e_f$ の面速度を $u_f$ とする。各方向で左右二面に半分ずつ配る係数を $h_{if}$ と書く。一般の証明は各セル・各方向で総和が 1 の非負係数にも対応する。各面には正の係数を持つセルが必要である。

$$
 U_i=\sum_f h_{if}u_f e_f,\quad M_f=\sum_i h_{if}m_i,\quad
 \delta_q=\sum_i w_{iq} U_i-s_q.
$$

$w_{iq}\ge0$、$\sum_i w_{iq}=1$。同じ重みで補間と反作用の分配を行う。[八隅の三線形補間](../../proofs/formal/GrainExchangeCorners.lean) と [左右の面平均](../../proofs/formal/GrainExchangeMAC.lean) はこの仮定を満たす。共有面の質量は $(m_i+m_j)/2$、外面は隣接セルの半分となる。

$P_i=\sum_q w_{iq}J_q$、$p_f=\sum_i h_{if}P_i\cdot e_f$ とすると、自由面で $u_f'=u_f-p_f/M_f$。固定された外壁の法線速度は更新前後でゼロとし、壁が受けた力積 $-p_f e_f$ を別に記録する。全支持点は同じ更新前の速度を読む。

正規化した質量を用いる場合も、$M,\mu_q,m_i,M_f$ の単位を統一する。Lean と有理数検算では $K$ を**運動エネルギーの 2 倍**とする。

$$
 K(u,z)=\sum_f M_f u_f^2+
 \sum_b (M_b|v_b|^2+\omega_b\cdot I_b\omega_b),\qquad
 \mathcal L=K(u,z)-K(u',z').
$$

$z$ は全物体の並進・角速度をまとめたもの。質量を水一セル分 $\rho_w h^3$ で割り、速度を物理単位で与える場合、エネルギー減少の物理量は $\rho_w h^3\mathcal L/2$ となる。

[運動量収支](../../proofs/formal/GrainExchangeBalance.lean) は壁反力を含めて厳密に閉じる。各面位置と隣接セル中心の差が面法線に平行なら、角運動量の変化と壁が受けた角力積の和は

$$
 \sum_q \left(X_q-\sum_i w_{iq}x_i\right)\times J_q .
$$

支持点位置を補間で再現すればゼロになる。壁付近で座標を切り詰めると一般には残る。

## 3　局所荷重による下限と三つの非負差

非負重み $a_k$ に対し、スカラーにもベクトルにも

$$
 V(a,y)=\sum_{k<l}a_k a_l |y_k-y_l|^2
 =\left(\sum_k a_k\right)\sum_k a_k|y_k|^2-\left|\sum_k a_k y_k\right|^2
$$

を用いる。セルの総荷重がゼロでも定義できる。[対の和の証明](../../proofs/formal/GrainExchangeVariance.lean) を使い、次を計算する。

$$
 \sigma_i=\sum_q w_{iq}\mu_q,\qquad
 D_q=1+\sum_i w_{iq}\frac{\sigma_i}{m_i},\qquad
 C(J)=\sum_i\frac{V((w_{iq}\mu_q)_q,(J_q/\mu_q)_q)}{m_i}.
$$

$$
 F(P)=\sum_f
 \frac{V((h_{if}m_i)_i,(P_i\cdot e_f/m_i)_i)}{M_f}
 +\sum_{f\text{ 固定}}\frac{p_f^2}{M_f}.
$$

[支持点からセル](../../proofs/formal/GrainExchangeStencil.lean) と [セルから面](../../proofs/formal/GrainExchangeFaceGap.lean) の分解は

$$
 \sum_{f\text{ 自由}}\frac{p_f^2}{M_f}+F(P)
 =\sum_i\frac{|P_i|^2}{m_i}
 =\sum_q(D_q-1)\frac{|J_q|^2}{\mu_q}-C(J).
$$

したがって任意の $J$ について、[一つの等式](../../proofs/formal/GrainExchangeLedger.lean) を得る。

$$
 \boxed{\mathcal L=
 \underbrace{\sum_q\left(2\delta_q\cdot J_q-D_q|J_q|^2/\mu_q\right)}_{\mathcal B(J)}
 +R(J)+C(J)+F(P).}
$$

$R$ は剛体への射影、$C$ は同じセルに集まる支持点間の差、$F$ は共有面での差と固定壁による抑制を測る。これらは保証下限に対する上積みであり、熱力学的な発熱源の分類とは別である。対の全列挙は証明と小規模検算にだけ使い、実行時には総和の形で計算できる。

[対角更新](../../proofs/formal/GrainExchangeDiagonal.lean) で $J_q=\mu_q\lambda_q\delta_q$ と置けば、$\mathcal B=\sum_q\mu_q\lambda_q(2-\lambda_qD_q)|\delta_q|^2$。$d_q\ge D_q$ を使い $\lambda_q=\theta/d_q$ とすれば、

$$
 \mathcal B=\underbrace{\sum_q\mu_q\frac{\theta}{d_q}(2-\theta)|\delta_q|^2}_{L_\theta}
 +\sum_q(d_q-D_q)|J_q|^2/\mu_q.
$$

$0\le\theta\le2$ で全項非負。$d=D$ なら $\theta=1$ の提案 $J_*$ が [全ベクトル力積上で下限を最大化](../../proofs/formal/GrainExchangeOptimal.lean) し、$\mathcal B(J_*)-\mathcal B(J)=\sum_q D_q |J_q-J_{*q}|^2/\mu_q$ が成り立つ。

区間はこの問題のクラス全体で鋭い。[一セルの等号例](../../proofs/formal/GrainExchangeSharp.lean) では全外面を自由にし、粒子を静止、流体を一様速度 $v$ に置く。総物体質量と流体質量の比を $k>0$ とすると $\mathcal L=(\sum_b M_b)\theta(2-\theta)|v|^2/(1+k)$ である。固定壁を持つすべての格子がこの限界を達成するという主張は含まない。

## 4　整数丸め、局所受理と誤差

### 実際の受け渡しと仕事

量子化係数を $L>0$ とし、$A_{iq}$ をセル $i$ と支持点 $q$ の間で実際に受け渡すベクトル力積とする。正は物体が受け取る向き。セル側に $P_i^A=\sum_q A_{iq}$、物体側に $J_q^A=\sum_i A_{iq}$ を使えば、整数加算が正しく完了したときに [総和が一致](../../proofs/formal/GrainExchangeFixed.lean) する。角運動量のずれは $\sum_{iq}(X_q-x_i)\times A_{iq}$ となる。同じ重みで一度だけ合計したときと異なり、位置を再現する補間でも丸めによるずれは残り得る。

$J$ を理想提案、$P$ をその理想分配とし、$e_{iq}=A_{iq}-w_{iq}J_q$、$e_i^r=\sum_q e_{iq}$、$e_q^c=\sum_i e_{iq}$ とする。次の [符号付き誤差](../../proofs/formal/GrainExchangeScatter.lean) が厳密に閉じる。

$$
 B_{iq}=U_i-P_i/m_i-s_q-J_q/\mu_q,\qquad
 E(e)=2\sum_{iq}B_{iq}\cdot e_{iq}
 -\sum_i |e_i^r|^2/m_i-\sum_q |e_q^c|^2/\mu_q ,
$$

$$
 \mathcal L(A)=\mathcal B(J)+R(J^A)+C(J)+F(P^A)+E(e).
$$

$|e_{iq,k}|\le b_{iq,k}$ が成分別にわかれば、

$$
 |E(e)|\le 2\sum_{iq}|B_{iq}|_{\rm comp}\cdot b_{iq}
 +\sum_i |b_i^r|^2/m_i+\sum_q |b_q^c|^2/\mu_q .
$$

$|\cdot|_{\rm comp}$ は各成分の絶対値である。最近接整数丸めは、丸め直前の入力が正確なら成分ごとに $1/(2L)$、直前の入力誤差が $\varepsilon$ 以内なら $\varepsilon+1/(2L)$ で囲める。処理対象外で理想値もゼロの成分には半量子を足さない。[仕事の区間](../../proofs/formal/GrainExchangeEnvelope.lean) と [角運動量の方向別誤差](../../proofs/formal/GrainExchangeTorque.lean) を分けて検証した。

### 丸め済みの支持点ごとに止める

$w_{iq}=0$ なら $A_{iq}=0$ とし、以下ではその項をゼロとする。$\beta_{iq}=w_{iq}\mu_q$、$H_{iq}=|A_{iq}|^2/\beta_{iq}$、$\widehat\sigma_i\ge\sigma_i$ と定める。**棄却前の全支持点で荷重を一度計算し、そのまま使う。** 次の条件に通った支持点だけを両側で採用する。

$$
 G_q(A)=
 2\sum_i (U_i-s_q)\cdot A_{iq}
 -\sum_i \left(1+\widehat\sigma_i/m_i\right)H_{iq}\ge0 .
$$

棄却する場合は列全体をゼロにする。採用後の配列を $T$ とし、次の式では $H$ と $V$ を $T$ で再評価する。

$$
\begin{aligned}
 \mathcal L(T)={}&\sum_q\max(0,G_q(A))+R(J^T)+F(P^T)\\
 &+\sum_q\frac{V((\beta_{iq})_i,(T_{iq}/\beta_{iq})_i)}{\mu_q}\\
 &+\sum_i\left[
   \frac{V((\beta_{iq})_q,(T_{iq}/\beta_{iq})_q)}{m_i}
   +\frac{\widehat\sigma_i-\sigma_i}{m_i}\sum_q H_{iq}
   \right].
\end{aligned}
$$

[重みがゼロの枝を含む分解](../../proofs/formal/GrainExchangePacket.lean)、[各列の受理条件](../../proofs/formal/GrainExchangeMarker.lean)、[選別の最大性](../../proofs/formal/GrainExchangeGate.lean)、[整数版と理想版の接続](../../proofs/formal/GrainExchangeNominal.lean) が対応する。上の全項は非負である。$\sum_q\max(0,G_q)$ は列ごとの採否を自由に選ぶ中で保証下限を最大化する。実際のエネルギー減少の最大化を意味しない。理想分配で $d_q=1+\sum_i w_{iq}\widehat\sigma_i/m_i$ を使うと、$0\le\theta\le2$ の全支持点が受理される。

### 機械演算の条件

[上方丸めと最近接丸め](../../proofs/formal/GrainExchangeQuantize.lean) は、実数入力の $\lceil L\beta_{iq}\rceil/L$ なら上界になり、正の項ごとの超過が $1/L$ 未満であることを示す。$\beta_{iq}$ の計算、格子上の荷重の読出し、質量での除算に先立つ浮動小数点誤差は別途評価する必要がある。`guarded_compare` は仕事の下界と二次費用の上界を保証できる場合の条件である。

水一セル分を単位とする実装で $L=2^{22}$、物体の規格化質量が $\bar M$ なら、各項の半費用は $3(1+\widehat\sigma_i/m_i)|A_{iq}|^2/(\bar M w_{iq})$ となる。`floorLoss` は理想提案の下限、`roundedBound` は実際の採用列に対する評価である。浮動小数点の余裕幅を付けた比較だけから厳密な片側保証は導けない。整数の範囲逸脱、非有限値、軸の正規化誤差、丸め前の演算、加算と保存に伴う誤差を別に扱う。[保存速度の誤差補正](../../proofs/formal/GrainExchangeStorage.lean) は、面速度と六つの支持点の剛体速度に独立の成分別誤差半径が得られた場合に適用できる。

### 反例と修復

次の三例は $L=2^{22}$、$\theta=1$、$M=3/4$、長さの単位は格子幅、セル中心は整数座標とする。単位対称軸は $x$ 方向で、$\sqrt{3/5}\,a=3/8$、$\sqrt{3/5}\,c=1/32$。外面を固定し、セル列 $x=0$ と $x=1$ の間の面だけに $x$ 速度 $96/L$ を与える。全例で上方丸めによる荷重の超過はなく、最近接整数に同点はない。

| 配置 | 理想の減少 $\mathcal L L^2$ | ゲート前の丸め | 棄却数 | ゲート後 |
|---|---:|---:|---:|---:|
| $3\times1\times1$、物体静止 | $4348797/65536$ | $-72$ | 6/6 | 0 |
| 同じ格子、物体速度 $(-11/L,0,0)$ | $15879261/65536$ | $60$ | 1/6 | $60$ |
| $4^3$、内部の全 48 項が正 | 約 $92.7245273841$ | $-66$ | 6/6 | 0 |

最初の例では物体中心は $(7/4,0,0)$、セル質量は順に $(3/16,3/16,9/16)$。全支持点で $D_q=2$、理想の保証下限に $L^2$ を掛けると $1737/32$。丸め後は全力積を静止セルから受け取るため、仕事がゼロで速度増分の二次項だけが残る。剛体で $48/L^2$、流体で $24/L^2$ の増加となる。[三セルの閉鎖格子](../../proofs/formal/GrainExchangeBox.lean)、[丸めの一意性](../../proofs/formal/GrainExchangeTick.lean)、[エネルギー逆転](../../proofs/formal/GrainExchangeCounter.lean)、[実際の支持点と三線形分配](../../proofs/formal/GrainExchangeDisk.lean)、[局所ゲートによる修復](../../proofs/formal/GrainExchangeRescue.lean) を Lean で確認した。一次元に縮退した方向を含むこの例は伝達則の例であり、特定の GPU 格子サイズの受入試験ではない。

最後の例は物体中心 $(7/4,257/128,257/128)$、全セル質量 1 とした**三次元の厳密有理数検算**である。位置の切り詰めなし、全支持点で八隅の重みが正、丸め境界までの距離は全 144 成分で $1/17$ 量子より大きい。丸め後は六点ともセル $(2,2,2)$ から $(1/L,0,0)$ だけを受け取る。流体側は二つの自由面で合計 $18/L^2$、剛体は $48/L^2$ 増える。角運動量のずれは $(0,3/64,-3/64)/L$。ゲートを使うとこの交換は起こらない。二番目と三番目の例は Python で検算した。実機の FP32 出力を示すものではない。

**受理条件には保守性もある。** 最初の三セル例で物体速度を $(-21/(2L),0,0)$ に変え、各支持点の採否を全 64 通り調べた。局所条件は 1 点だけを採用し、保証下限を最大の $13/(25L^2)$ にする。このとき $\mathcal L L^2=19$。全点を使うと 54、実際の減少が最大の組合せは 55 だった。局所判定の利点は、一斉更新に先立って他の支持点の最終採否を知らずに判定できる点にある。

## 5　同じ交換を共役勾配法で解く

### 一回の更新から厳密な直線探索へ

力積 $J$ による支持点速度の増加を $\Delta s$、面速度の減少を $d_f$ とする。ここでは丸め前の実数分配を用いる。$T J$ を $\Delta s$ と面減少のセル平均・支持点補間の和と定義すると、更新後のすべりは $\delta-TJ$ である。$T$ は正半定値対称で、その二次形式は増分の運動エネルギーの 2 倍である。

$$
 Q(J)=J^\top T J=K(d_f,(\Delta v,\Delta\omega)),\qquad
 \mathcal L(J)=2J^\top\delta-Q(J).
$$

[応答作用素](../../proofs/formal/GrainExchangeResponse.lean) は既存の補間・分配・剛体更新だけで適用できる。[核の同定](../../proofs/formal/GrainExchangeGram.lean) により $TJ=0$ と、全物体の並進・回転および全自由面に変化がないことは同値である。この場合、固定壁の速度がゼロなら $J^\top\delta=0$ も導ける。

$\theta=1$ の提案を $J_1$ とし、$A=J_1^\top\delta=L_1$、$Q=Q(J_1)$ と置く。記号 $A$ は本節では総仕事のスカラーとする。すべりが一つでも非ゼロなら $0<Q\le A$。$A-Q$ は第 3 節の三差と荷重過大評価分の和である。提案方向のまま倍率を変えると

$$
 \mathcal L(\theta J_1)=2\theta A-\theta^2 Q,\quad
 \theta_*=\frac A Q,\quad
 \mathcal L(\theta_* J_1)-\mathcal L(J_1)=\frac{(A-Q)^2}Q .
$$

$\theta_*\ge1$ で、散逸する倍率は $[0,2\theta_*]$。零すべりでは零更新を選ぶ。この計算には仕事と増分費用の集約が必要となる。[一般の直線探索](../../proofs/formal/GrainExchangeLine.lean)、[対角提案の補正](../../proofs/formal/GrainExchangeAccelerate.lean) を参照。

### 特異なすべり除去と有限抵抗

$P=\operatorname{diag}(\mu_q/d_q)$ を三成分に共通な正の対角行列とする。$H=P^{-1}$、$A_p=PT$、$b=P\delta$ と置き、内積を $\langle X,Y\rangle_H=X^\top H Y$ とする。$A_p$ はこの内積で自己共役である。$d\ge D$ なら $\langle J,A_p J\rangle_H\le\|J\|_H^2$ が三つの差から従う。[前処理](../../proofs/formal/GrainExchangeMobility.lean) の質量単位はこの内積で決まる。

- $t=0$ では $A_p J=b$ を解く。すべりを同時にゼロにし、運動エネルギー減少量を最大化する。力積には自由度が残り得るが、更新された速度は一意である。
- $t>0$ では $(A_p+tI)J=b$ を解く。更新後のすべりを $\delta'$ とすれば $P\delta'=tJ$。この抵抗則を採用した場合は力積も一意であり、$\mathcal L(J)-t\|J\|_H^2$ を最大化する。$t$ を新たな物理定数と解釈する根拠はここでは与えていない。

第 1 回の重み付き共役勾配法は、初期力積ゼロ、$t=0$ なら [上の直線探索に厳密に一致](../../proofs/formal/GrainExchangeFirst.lean) する。$t>0$ なら倍率は $A/(Q+tA)$。[任意の反復途中](../../proofs/formal/GrainExchangePrefix.lean) でゼロ開始なら散逸は非負であり、抵抗を含めた目的値は単調に改善する。

### 何回で終了するか

$g$ を初期残差からの Krylov 空間が初めて増えなくなる次数とする。$t=0$ の整合性は、$T$ の核方向で仕事がゼロとなることから証明できる。そのため $T$ が特異でも、初期残差の生成する空間上では正定値になる。この空間への制限は証明のために使い、実行時に基底を作る必要はない。任意の初期値について、厳密演算の共役勾配法と、同じ全 Krylov 空間上の残差最小化は、いずれも $g$ 回目で初めて条件を満たす。残差評価はゼロでゼロ、それ以外で厳密に正とする。

$$
 g \le \operatorname{rank} A_p \le \min(18N_b,6N_b+N_f),\qquad
 \dim\ker A_p \ge 12N_b-N_f.
$$

支持点側は一物体 18 成分だが、速度変化は一物体 6 成分と自由面の総数で表現できるからである。$t>0$ でも初期力積をゼロにすれば、スカラー倍の恒等作用素を加えても Krylov 空間と次数は変わらず、同じ上限を使える。これは任意の非対称前処理、再始動、丸めを含む実機反復の上限ではない。実行時間もこの回数だけでは比較できない。

関連証明は [空間制限](../../proofs/formal/GrainExchangeRestrict.lean)、[到達次数](../../proofs/formal/GrainExchangeKrylov.lean)、[整合性と終了](../../proofs/formal/GrainExchangeSolve.lean)、[階数限界](../../proofs/formal/GrainExchangeRank.lean)、[シフト不変性](../../proofs/formal/GrainExchangeShift.lean)、[有限抵抗](../../proofs/formal/GrainExchangeDrag.lean) にある。既存の [ExactCG](../../proofs/formal/ExactCG.lean)、[FullKrylov](../../proofs/formal/FullKrylov.lean) を利用する。

## 6　有限抵抗について参照解なしで速度誤差を囲む

$t>0$ と $d\ge D$ を仮定する。任意の力積候補を $J$、同じ抵抗モデルの厳密な解を $J^\star$、差を $e=J^\star-J$ とする。計算する残差は

$$
 r=b-(A_p+tI)J,\qquad R^2=\|r\|_H^2,\qquad
 c(t)=
 \begin{cases}
 4t & 0<t\le1,\\
 (1+t)^2 & t\ge1 .
 \end{cases}
$$

$R^2$、$t$、$c(t)$ には $J^\star$ が現れない。候補に必要な仮定はなく、CG 途中の値も他の手法による近似も使える。

$$
 \boxed{\ \|e\|_H^2\le R^2/t^2,\qquad Q(e)\le R^2/c(t).\ }
$$

$Q(e)$ は、同じ初期状態から両者の力積を適用したときの面・剛体速度の差の質量慣性重み付き二乗和である。$t\le1$ では

$$
 R^2-4t Q(e)=\|(A_p-tI)e\|_H^2,
$$

$t\ge1$ では

$$
 R^2-(1+t)^2Q(e)=
 \|(A_p-I)e\|_H^2+(t^2-1)(\|e\|_H^2-Q(e)).
$$

[残差の平方完成](../../proofs/formal/GrainExchangePosterior.lean) と [三差を使った改善](../../proofs/formal/GrainExchangeWindow.lean) で右辺が非負とわかる。$t$ を固定すると、一様並進する一セル例で $d=(1+k)/\min(t,1)$ を選べば等号が成立する。[鋭さの証明](../../proofs/formal/GrainExchangeSharpError.lean) は $d\ge D$ を許す問題のクラス全体を対象とする。抵抗をゼロにするとこの上限は使えない。

**保存した速度との比較**もできる。候補 $J$ の理想分配による更新後速度と、実際に保存した速度 $\widehat V$ の差の質量慣性重み付き二乗和を $E_{\rm obs}$ とする。$\widehat V$ には丸め、支持点ごとの棄却、更新後の保存誤差があってよい。固定した同じ質量・姿勢のもとで、任意の $p,q>0$ に対し

$$
 B=(1+p)E_{\rm obs}+(1+1/p)R^2/c(t),\quad
 K(\widehat V-V^\star)\le B,\qquad
 |K(\widehat V)-K(V^\star)|\le q K(\widehat V)+(1+1/q)B .
$$

$V^\star$ は同じ抵抗モデルの更新後速度である。上限の計算では参照解を用いない。[観測誤差の合成](../../proofs/formal/GrainExchangeDistance.lean) を参照。保証値を実機で使う際には、残差と差の二乗和を評価した演算自体の誤差も上側に囲む必要がある。

## 7　再現方法と検算範囲

[有理数での検算スクリプト](../../examples/marker-rule/cascade_grain_exchange.py) は Python 3.9 以降の標準ライブラリを使う。半径を $\sqrt{3/5}$ 倍した値を有理数で与え、軸も有理単位ベクトルにしたので、支持点座標、慣性、全更新、丸め、行列、消去法、反復を有理数または整数で比較できる。

```sh
cd research
python3 -B examples/marker-rule/cascade_grain_exchange.py --out build/GrainExchange
cmp build/GrainExchange/grain_exchange.json examples/marker-rule/grain_exchange.json
cmp build/GrainExchange/interior_packets.csv examples/marker-rule/interior_packets.csv
```

`build/GrainExchange/grain_exchange.json` には分数を文字列で保存する。標準出力は長い値を丸めて表示する。`--exact` を付けると標準出力も分数になる。検査は数値許容差を用いず、一致しなければ例外を送出する。

`build/GrainExchange/interior_packets.csv` は、三次元の反例について 48 項の重み、荷重、理想の力積、丸めた整数、列ごとの判定値を記録する。`slot` は負・正の順で $x,y,z$ の各軸に二つずつ、`corner` は $x,y,z$ の上側をそれぞれ 1, 2, 4 としたビット和で、添字は 0 始まりである。セルの隅を座標原点にする実装では、物体中心の三成分に半セルずつ足して $(9/4,321/128,321/128)h$ とする。重力を含む他の更新を切り離した、交換直前の値で比較する。

| 検算 | 条件 | 確認した値 |
|---|---|---|
| 回転する三物体 | $3^3$ セル、セル質量 $1/1024,7/32,1$、支持点 18 個、補間の非ゼロ項 144 個 | 理想の下限 $0.137189883$、理想の減少 $0.267436496$、丸め後 $0.267431554$、理想位置の角運動量誤差ゼロ |
| 同じ三物体の一つを壁側に移す | 座標を切り詰めた点 4 個、非ゼロ項 128 個 | 理想の角運動量のずれは約 $(0,0.003044302,0.001415291)$。位置誤差の式と一致 |
| 三十二物体を同一セルに重ねた負荷試験 | 総質量比 16、全外面自由 | $D=17$。$\theta=1$ で $8/17$ 減少、$\theta=2$ でゼロ、荷重を無視した $\lambda=1$ で $120$ 増加 |
| 二物体の特異な交換 | 36 未知数、自由面 2、階数 14 | $t=0,1/4,1,3$ の全条件で初回終了は 12 反復、厳密消去解と更新速度一致 |
| 直前の例の $t=1$、最初の反復 | 誤差と上限を別々に算出 | 速度誤差二乗和 $0.00316998336$、残差上限 $0.00332300585$ |
| 同じ $t=1$、終了後に力積と保存速度を量子化 | 保存値と厳密な更新を比較 | 速度誤差二乗和 $2.90448273\times10^{-12}$、上限 $2.90448342\times10^{-12}$ |

十進表示は要約である。速度誤差の検算では小規模行列を物体・自由面の速度応答から独立に組み立て、厳密消去で比較対象を作った。実行中の上限の式には消去解を使用しない。三十二物体の例は接触処理を行わず、同じセルを共有する場合の代数を調べるものである。この検算の実行時間から大規模計算の処理速度は評価できない。

Lean の根は `GrainExchangeMain` である。[環境の準備](../../README.md) 後、`research` ディレクトリで次を実行する。

```sh
python3 -B verify.py marker-rule
```

今回追加した 60 モジュールに、ソース上で名前を付けた定理が 550 件ある。単一の根とその推移的依存先だけを空の出力先で検査した結果、Lean 4.19.0 と mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` で計 104 モジュールが `--trust=0` と警告のエラー扱いを通過した。依存先を含むソース上の命名定理は 1,134 件。生成宣言を含む監査とカーネル再検査では 2,180 定理が一致し、使用公理は `propext`、`Quot.sound`、`Classical.choice` のみだった。この集計はこの稿の依存関係に限る。

Lean で検証したのは記載したモデルに対する等式・不等式・有限終了性であり、Python や GPU のプログラムそのものと証明中の写像の同値性は機械検証していない。
