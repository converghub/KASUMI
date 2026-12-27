# KASUMI の衝撃波解析と加熱の検証

**設計時の使い分け**　くさびでは壁面圧力・荷重・衝撃波角、衝撃波管では圧力計の波形と波速、渦と衝撃波の干渉では対照計算との差を取り出せます。対象は比熱一定の理想気体です。壁面熱流束、粘性、相変化、三相間の抵抗加熱は扱いません。

空気の標準例で、くさび壁面の平均静圧は理論値と約 0.017% の差です。一方、窒素の衝撃波管で公表された 4 件の実測と比べると、1,024 分割でも衝撃波マッハ数を約 2.6〜3.9% 高く見積もります。**理論解への近さと実機への近さを分けて表示する必要があります。** 下の研究ノートに比較条件と未達の検査を記載しました。

## 操作と結果の読み方

1. 「衝撃波と圧縮加熱」で例題を選びます。圧力は絶対静圧 [Pa]、温度は静温 [K]、長さは [m] です。初期密度を $p/(RT)$ で求めます。
2. くさびは半角と入口マッハ数を設定します。x は頂点から流れ方向へ壁に沿う距離、y は壁から流体側への距離です。計算領域の高さはくさび長と等しくなります。離脱衝撃波や壁面方向の亜音速域では使用できません。壁面荷重は入口静圧を引いた片面・単位奥行きあたりの値です。
3. 管の隔膜は中央にあります。圧力比と密度比はともに右の値を左の値で割って入力します。初速は左右ともゼロです。圧力計は右半分に 3 点置き、中央位置と間隔を指定します。両方 0 のとき管長の 70%、75%、80% に置きます。終了時刻 0 は自動設定です。圧力計を波が通過しなかった場合、波速を通過時刻からは出しません。
4. 渦干渉では渦の最大周速を入口音速の比で指定します。衝撃波と渦の有無を組み合わせた 4 条件が同じ時刻まで進みます。渦をゼロにすると二重差のゼロ検査になります。分割数は 64〜320 です。
5. 分割数を少なくとも 3 通り変えて、使いたい量ごとに差を確認します。くさびは 96・192・384、管は 160・320・640、渦は 64・128・256 が一例です。特に渦の熱量二重差は今回の細分化で符号まで変わりました。加熱が増えたか減ったかの判定は保留です。

| 出力 | 意味 |
| --- | --- |
| `fields.npz` | SI の圧力、温度、密度、速度、マッハ数、局所全圧、等エントロピー基準温度、比内部エネルギーの超過、比エントロピー差。管は同じ値の二行で表示します |
| `wall.csv` | くさび各区間の圧力流束から求めた壁面圧と入口との差 |
| `probe.csv` | 左、中央、右の圧力計の静圧履歴。半値通過を時刻方向に線形補間します |
| `interaction.csv` | 4 条件の正味超過と二重差の履歴 |
| `shock-budget.json` | 無次元の保存量と収支残差、SI の仕事・拡散・補正、有理数上限の分子と分母 |
| `mix-input.csv` | 断面で隣接する二セルを一度平均したときの上限の再計算用。くさびは出口法線方向、管と渦は各行の x 方向です |
| `blend.csv` | 非定常の主計算で、各受理段の最後の平均操作に対する整数集計。補正の一部なので正味超過に重ねて足しません |

「正味超過」は同じ密度まで等エントロピー圧縮した気体との差を流出入込みで集計します。衝撃波による不可逆変化も数値混合も入ります。理論値との差は既知の試験問題で検査し、参照解を使わない上限は**どの平均操作に対するものか**を限定します。Lean で証明したのは実数上の局所式と不等式です。数値コードの丸め、時間・空間離散化の総誤差、一般の連成方程式の誤差保証は未解決です。

## 再現手順

`kasumi-cae` を作業ディレクトリにし、Python と NumPy を用意します。`make setup` で作成した環境を使います。

```sh
build/runtime/bin/python tests/test_shock.py -v
build/runtime/bin/python tests/test_shock.py --study
```

格子検証は `build/shock/study.json` に入力、全指標、未達の判定、収支、実測との比較を残します。粗い格子と一次流束で未達があるため、今回の `--study` の終了コードは 1 です。通常の回帰テストとは別に確認してください。

```python
from pathlib import Path
from solvers import shock

for preset in shock.SPEC["presets"]:
    inputs = dict(preset["values"])
    folder = Path("build") / "shock" / inputs["case"]
    folder.mkdir(parents=True, exist_ok=True)
    result = shock.solve(inputs, folder, lambda fraction, phase: None)
    print(preset["name"], result["metrics"], result["checks"])
```

---

# A pressure-history tracer and finite-increment energy accounting for supersonic engineering flows

**Abstract.** We solve three ideal-gas problems with a single finite-volume transport implementation. A passive density retains the isentropic reference pressure. Two balances distinguish pressure work, numerical viscosity, flux corrections, finite-step effects and boundary terms. The balances close independently of analytic verification profiles. A real-arithmetic theorem bounds the excess energy introduced by one conservative binary average. Its rational majorant also permits an audit of the final convex combinations in every accepted transient step. A steady supersonic wedge, a diaphragm tube and four matched vortex controls exhibit different sensitivities to resolution. Comparison with measured nitrogen wave speeds exposes a further discrepancy at fixed physics.

## 1. Model and scope

This is the single-gas, zero-source specialization of the KASUMI finite-volume transport model. It inherits the cellwise energy contraction and the use of paired controls. See the repository's [face-level accounting](../../research/proofs/formal/FaceHeat.lean), [material heating definition](../../research/proofs/formal/HeatSplit.lean) and [distinction between discrete trajectories](../../research/proofs/formal/CompareFV.lean). The code here adds spatial marching, a transported reference, face corrections for reconstructed states and a bounded averaging diagnostic. [Transport kernel](../solvers/shock_core.py) · [case setup and measurements](../solvers/shock_cases.py) · [independent references](../solvers/shock_reference.py) · [integer arithmetic](../solvers/shock_bounds.py) · [SI reporting](../solvers/shock_report.py).

Take reference length $L$, static pressure $p_0$, temperature $T_0$ and gas constant $R$. Define $V_0=\sqrt{R T_0}$, $\rho_0=p_0/V_0^2$ and $t_0=L/V_0$. Variables below are nondimensional. Let $V=(u,v)$ and use a constant specific-heat ratio $1<\gamma\le2$. The implemented input range is $1.1\le\gamma\le1.67$. The two-dimensional Euler variables and directional flux are

$$
Q=(\rho,\rho V,E,z),\qquad
F_d(Q)=(\rho V_d,\ \rho V_d V+p e_d,\ (E+p)V_d,\ zV_d),\qquad
E=\frac{p}{\gamma-1}+\frac{\rho |V|^2}{2}.
$$

The tracer starts as $z=p^{1/\gamma}$ for material without prior shock heating. In a smooth adiabatic flow $Dp/Dt=-\gamma p\nabla\cdot V$, so $p^{1/\gamma}$ satisfies a continuity equation. We advance $z$ conservatively through all waves. Its ratio to density follows a material element, and $p_c=z^\gamma$ then gives the pressure of the same material compressed isentropically to the current density. We never refresh $z$ from the computed pressure. The two energy densities are

$$
I=E-\frac{\rho |V|^2}{2},\qquad f(z)=\frac{z^\gamma}{\gamma-1},\qquad H=I-f(z).
$$

The displayed temperature reference is $T_0 p_c/\rho$. The signed excess per unit mass is $V_0^2 H/\rho$. The entropy indicator is $R\log(p/p_c)/(\gamma-1)$ in J/(kg K). A stationary contact with different densities and equal initial pressure has equal $z$. Pure density diffusion there leaves $H$ unchanged. At a shock the jump in $H$ includes irreversibility. It can also include mixing within a grid cell. Subsequent compression of previously heated gas changes $H$. No sign clipping is applied. Subtracting isentropic compression from shock thermal energy has precedent in [Ryu et al. (2003)](https://doi.org/10.1086/376723).

## 2. Fluxes, integration and supersonic branch

For transient flow we advance $\partial_t Q+\sum_d\partial_d F_d=0$. The baseline uses a cell-centred local [Rusanov flux](https://doi.org/10.1016/0041-5553(62)90062-9) with $\alpha=\max_{L,R}(|V_d|+c)$, $c^2=\gamma p/\rho$. The higher-resolution option uses limited primitive reconstruction with slopes $\operatorname{minmod}(1.5\delta_-,(\delta_-+\delta_+)/2,1.5\delta_+)$ and the contact-resolving [HLLC flux](https://doi.org/10.1007/BF01414629). The two outside wave speeds are the minimum left-going and maximum right-going acoustic speeds of the two reconstructed states. For a transonic interface with a nonpositive star pressure or a contact outside the two-wave fan we use [HLL](https://doi.org/10.1137/1025002). The tracer follows the same star density scaling. Rates in both directions are taken from the same stage.

The wedge uses wall-tangent distance $s$ and outward normal distance $n$. Marching is an established supersonic technique, as reviewed in [NASA's space-marching study](https://ntrs.nasa.gov/citations/20220010190). We integrate $\partial_s F_s+\partial_n F_n=0$ using $F_s$ as the conserved marching variable. Write $F_s=(j,m,\ell,e,k)$ and

$$
A=m/j,\quad v=\ell/j,\quad h=e/j-v^2/2,\qquad
u=\frac{\gamma A+\sqrt{\gamma^2 A^2-2(\gamma^2-1)h}}{\gamma+1},
\qquad
\rho=j/u,\quad p=m-ju,\quad z=k/u.
$$

The plus root must have $u>c$. Transverse acoustic slopes are

$$
\lambda_\pm=\frac{uv\pm c\sqrt{u^2+v^2-c^2}}{u^2-c^2}.
$$

Use their two-sided bounds for HLL or the largest absolute slope on the adjacent cells for Rusanov. The slip wall mirrors $v$, the outer boundary holds the inlet state and the entire initial station is uniform. An attached-shock preflight excludes detached solutions, predicted downstream Mach below 1.02, inadequate streamwise inlet speed and shock heights at or above $0.9 L$. No postshock state enters the initialization, wall flux or spatial advance. There are $N$ normal cells and $N+1$ recorded stations at $s/L=0,1/N,\ldots,1$. Away from sonic degeneration, the cost is proportional to $N^2$. The marching state uses $O(N)$ values and the saved field uses $O(N^2)$.

All cases use [two-stage SSP Runge–Kutta](https://www.cfm.brown.edu/people/sg/SSP1.pdf). The transient Courant factor is 0.43 on the sum of directional speed bounds divided by the respective cell sizes. The spatial factor is 0.45 on the largest absolute transverse slope. Both Euler stages and the final state must have positive density, pressure and tracer. An invalid reconstructed step retries at first order and subsequently halves the increment if needed. No discarded flux enters an accepted balance. Exhausting the retry budget fails the solve.

## 3. Two independently contracted balances

Let $w=1$, $\pi=0$ in time and $w=u$, $\pi=p$ in space. Write $j=\rho w$ and the advanced vector as

$$
q=(j,\ j u+\pi,\ j v,\ Iw+j|V|^2/2+\pi u,\ zw).
$$

At a cell state $A$, let $\phi_A=(|V_A|^2/2,-u_A,-v_A,1)$ act on the first four components, $b=f'$, $\chi=bz-f=z^\gamma$ and $B(y|x)=f(y)-f(x)-b(x)(y-x)$. For a finite update $A\to B$ (with $\delta$ meaning final minus initial), expansion gives

$$
\delta(Iw) = \phi_A \cdot \delta q
  - \tfrac12 j_B |\delta V|^2 - \pi_B\,\delta u,
$$

$$
\delta(Hw) = \phi_A \cdot \delta q - b_A\,\delta(zw)
  - \tfrac12 j_B |\delta V|^2 - \pi_B\,\delta u
  + \chi_A\,\delta w - w_B B(z_B|z_A).
$$

These identities require neither an exact solution nor a smooth velocity. Both Euler increments $A\to B\to C$ enter at half weight. For the final combination $q_D=(q_A+q_C)/2$, apply the same identities from $D$ to $A$ and from $D$ to $C$, each with weight $-1/2$. Their linear terms cancel in exact arithmetic. The kinetic and tracer corrections contribute to `stage` and `stage_z`. Terms involving $\pi$ and $\delta w$ contribute to `stream` and `stream_h`.

Take the transverse face normal along $v$, with right-minus-left jump $[\,]$ and arithmetic mean $\overline{\cdot}$. For a cell-centred Rusanov flux set $l=v_L+\alpha w_L$ and $k=\alpha w_R-v_R$. On the supersonic marching branch the two acoustic slopes enclose $v/u$. Thus $l,k\ge0$. The internal-face contributions split into

$$
W_I=-\bar p[v],\qquad W_H=-(\bar p-\bar\chi)[v],\quad
D_V=\frac{l\rho_L+k\rho_R}{4}|[V]|^2,\qquad
D_z=\frac{l B(z_L|z_R)+k B(z_R|z_L)}{2}.
$$

Both $D_V$ and $D_z$ are nonnegative in real arithmetic. Spatial marching adds signed couplings $C_I=\alpha[u][\pi]/2$ and $C_H=C_I+\alpha[w][\chi]/2$. If $F$ is the numerical flux used by the update, evaluate the difference $\delta F=F-F_{\rm LLF}$ from a separate cell-centred reconstruction of the local Rusanov flux. The other signed face corrections are

$$
K_I=[V]\cdot(\bar V\,\delta F_\rho-\delta F_m),\qquad
K_H=K_I-[b]\,\delta F_z.
$$

We do not define either correction by subtracting the other budget entries from the observed energy change. With face measure and accepted step weights understood, the identity checked for the excess is

$$
\Delta\int H w+\Phi_H =
 W_H+D_V+D_z+C_H+K_H+W_{\parallel,H}+T_V+T_z .
$$

The analogous expression for $I$ omits $D_z,T_z$ and uses the internal-energy terms. The boundary contractions are $\phi_i\cdot F$ and $\phi_i\cdot F-b_i F_z+\chi_i v_i$, evaluated on the interior cell with outward sign. The $\chi v$ potential telescopes. The UI uses a separate advective convention $A_H=(H/\rho)_{\rm donor}F_\rho$, which is zero at a slip wall. The displayed net excess is $\Delta\int Hw+\int A_H$. Its right side therefore contains the boundary adjustment $\int A_H-\Phi_H$. `shock-budget.json` carries both conventions. In particular, a numerical viscosity term that remains finite at a shock cannot be equated to an error in physical heating.

## 4. What is bounded without a reference solution

For a binary **equal-volume average of physical conserved vectors**, define $G=H((Q_a+Q_b)/2)-(H(Q_a)+H(Q_b))/2$. Let $r,s$ be the positive densities, $a,b$ the positive tracer samples and $d$ the velocity difference. Exact cancellation of the total-energy terms gives

$$
G=\frac{rs}{4(r+s)}|d|^2+\frac{f(a)+f(b)}2-f\left(\frac{a+b}2\right).
$$

Since $f''(z)=\gamma z^{\gamma-2}$, for $1<\gamma\le2$ we have

$$
0\le G\le
\frac{r+s}{16}|d|^2+
\frac{\gamma\min(a,b)^{\gamma-2}}8(a-b)^2
\le \frac{r+s}{16}|d|^2+
\frac{\gamma\max(1,1/\min(a,b))}8(a-b)^2 .
$$

The velocity bound follows from $(r-s)^2\ge0$. For the scalar term apply midpoint convexity to both $f$ and $M z^2/2-f(z)$ with $M=\gamma\min(a,b)^{\gamma-2}$. This includes arbitrary two-component velocities with no Mach parameter in the inequality.

**Adjacent-cell test.** The code treats each binary64 input as an exact dyadic rational, chooses a common denominator and compares the last majorants by integer cross multiplication. The JSON stores the maximum as a numerator and denominator, the maximizing index and a binary64 ceiling. The sampled pairs lie on the physical exit cross section of a wedge, along the tube, or along x in every vortex row. This is a bound on the extra excess from *one proposed coarsening operation*. It does not enclose the error already present in the state.

**Actual transient stage pairs.** Every accepted main transient step also supplies its primitive states $A,C$ to the audit. This audit reconstructs the two physical conserved vectors over the reals, including momentum $\rho V$. The real-arithmetic excess of their equal blend is a nonnegative part of the finite-step correction. For a power-of-two lattice $s_0$, let $k=\lfloor s_0 x\rfloor$ and $j=\lfloor s_0 y\rfloor$. Use $0$ for identical samples, otherwise

$$
(x-y)^2\le (|k-j|+1)^2/s_0^2 .
$$

For each component accumulate the integer numerators over cells, obtaining $U,V_s,Z$. Let $r_+$ be the largest sampled density and $z_-$ the smallest tracer at this step. An upper bound on the sum before volume weighting is

$$
B_k=\frac{r_+(U+V_s)+\gamma\max(1,1/z_-)Z}{8s_0^2}.
$$

An integer guard proves that the largest permitted squared bin difference times the cell count fits in a signed 64-bit accumulator. Scaling is by exact powers of two on the finite representable range. Each $B_k$ is evaluated by rational arithmetic and rounded up in units of $2^{-60}$ before summation. Finally the code applies the exact rational SI weight from the supplied pressure and length, divided by the cell count and, for the half-height planar domain, by two. The exported packet in `blend.csv` permits a separate summation. The last average is part of the budget and must not be counted a second time.

In the default tube the recorded blend contribution is 656.16 J/m² and its ceiling is 2,500.47 J/m² when displayed upward to two decimals. The corresponding vortex values are 39.60 and 78.98 J/m. A large positive blend can cancel much of the preceding negative tangent defects. The final net correction can have either sign. The bound is deliberately limited to reconstructed primitive samples. It excludes binary64 conversion errors in the finite-volume update, the negative Euler-stage defects and all other solution errors. Spatial marching combines flux vectors, so we do not apply the physical-state blend theorem to that operation.

## 5. Independent verification procedures

### Steady ramp

An inlet at angle $-\theta$ to the wall meets a reflected slip condition. The solver returns the normal load $\int (p_w-p_0)\,ds$ and its streamwise component after multiplication by $\sin\theta$. It also returns the clockwise moment about the tip. The pressure force uses the actual wall momentum flux summed through both stages. The measured shock angle comes from a least-squares line through mid-pressure crossings over $0.4\le s/L\le1$, then rotation by $\theta$.

For verification the weak branch solves

$$
\tan\theta = 2\cot\beta\,\frac{M^2\sin^2\beta-1}{M^2(\gamma+\cos 2\beta)+2}.
$$

With $m=M^2\sin^2\beta$, the pressure ratio is $P=1+2\gamma(m-1)/(\gamma+1)$ and the compression ratio is $r=(\gamma+1)m/((\gamma-1)m+2)$. Downstream $M_2^2=(1+(\gamma-1)m/2)/[(\gamma m-(\gamma-1)/2)\sin^2(\beta-\theta)]$. The reference integral in W/m is $p_0 L V_0 M_2\sqrt{\gamma P/r}\tan(\beta-\theta)(P-r^\gamma)/(\gamma-1)$. The field comparison uses the fraction of each normal cell covered by the ideal downstream state at every recorded station except the inlet.

### Diaphragm release

We use the [Sod shock-tube problem](https://doi.org/10.1016/0021-9991(78)90023-2) and variations with right pressure $p_R\le1$ and density $\rho_R>0$. The initial discontinuity is projected by its left and right volume fractions, including on odd grids. Both ends use constant extrapolation for early times. A separate calculation restricts the duration to retain margin from the boundaries and provides reference quantities. The root of

$$
\frac{2\sqrt{\gamma}}{\gamma-1}(p_*^{(\gamma-1)/(2\gamma)}-1)
 +(p_*-p_R)\sqrt{\frac{2}{(\gamma+1)\rho_R (p_*+k p_R)}}=0,\qquad
 k=\frac{\gamma-1}{\gamma+1},
$$

gives $u_*$ from the second term. The right-star compression is $r=(p_*+k p_R)/(k p_*+p_R)$ and the shock speed is $S=\sqrt{[(\gamma+1)p_*+(\gamma-1)p_R]/(2\rho_R)}$. The reference integral in J/m² is $p_0 L (S-u_*)t(p_*-p_R r^\gamma)/(\gamma-1)$ with dimensionless $t$. Pressure, density, momentum, total energy and tracer are independently integrated over exact cell intervals. Within the rarefaction the sound-speed ratio is affine in $x$, so all required integrals reduce to powers of this ratio. Comparing $H$ of the exact cell means with the exact integral exposes the nonlinear projection effect.

Three virtual gauges sample static pressure by spatial linear interpolation. The time of first crossing of half the measured pressure step is obtained by linear interpolation in time. The reported time-of-flight Mach number averages the three pairwise speeds and divides by the initial driven-gas sound speed. No reference amplitude or reference speed is supplied to this estimator.

### Single-front postprocessing

The raw energy integral and a separate estimate are always retained when the jump is resolved. The latter assumes one shock and a nearly uniform postshock band. Locate the pressure half-height front and the wall or approximate contact. For the tube the initial contact estimate is the original diaphragm position plus peak velocity times elapsed time. Take the mean state in the middle half of the resulting band. For an undisturbed pressure $p_b$ and measured postshock pressure $p_2$, an equivalent front is

$$
x_p=x_a+\frac{\int_{x_a}^{1}(p-p_b)\,dx}{p_2-p_b}.
$$

For the wedge $x_a=0$ across the exit normal. For the tube $x_a$ is the nearest cell boundary to the band midpoint. Multiply the excess of the measured mean state by $x_p u_2$ for the ramp or $x_p-(0.5+u_2t)$ for the tube. This pressure-area estimator is sensitive to multiple waves and nonuniform downstream states. It never replaces the finite-volume solution or its checks.

### Shock and compact vortex

The initial normal shock at $x=0.5$ has Rankine–Hugoniot data, with $z=\rho$ on both sides so the downstream gas retains its earlier history. A compact isentropic vortex starts at $(0.32,0)$ with radius $0.13$. In radius units set $X,Y$ relative to the centre, $k=\max(0,1-X^2-Y^2)$ and $C=\sqrt{7}(7/6)^3\sigma$. Add $\sqrt{\gamma}C k^3(-Y,X)$ to the incoming velocity. Then

$$
\tau=1-(\gamma-1)C^2 k^7/14,\qquad
\rho=\tau^{1/(\gamma-1)},\quad p=\rho\tau,\quad z=\rho.
$$

Radial pressure balance gives this temperature ratio and the peak swirl speed is $\sigma$ times the inlet sound speed. The domain is $[0,1]\times[-1/4,1/4]$, periodic across the short direction. The inlet is prescribed and the outlet extrapolates the state. The default run stops after $0.33$ convective lengths or sooner to reduce outlet interference. The two controls without swirl use the exact y-invariant reduction, with the same integrated width. All four share the step sequence, including rejected trials. The contrast for a measured $Y$ is $\mathcal C(Y)=Y_{11}-Y_{10}-Y_{01}+Y_{00}$, with the shock switch first. The smooth control is checked against a translating isentropic vortex, and the planar control against the stationary jump. There is no assumed reference field for their interaction. See also [published shock–vortex work](https://www.jstage.jst.go.jp/article/jsmeb/44/4/44_4_536/_article/-char/en) for a separate physical configuration.

## 6. Results and adverse findings

All default examples use $p_0=101325$ Pa, $T_0=288.15$ K, $R=287.05$ J/(kg K), $\gamma=1.4$ and $L=1$ m. No pressure or heating correction was fitted to a reference profile. The default wedge has $M=2.5$ and $\theta=15^\circ$. The [NASA NPARC verification case](https://www.grc.nasa.gov/www/wind/valid/wedge/wedge.html) gives $\beta=36.94490^\circ$, $M_2=1.873526$ and $p_2/p_1=2.467500$. These are theory targets, independent of the measured pressure comparison below.

| Wedge N | Mean wall ratio | Angle (°) | Exit $M_2$ | Pressure relative L1 (%) | Raw excess error (%) | Area estimate error (%) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 96 | 2.466716 | 36.948093 | 1.873513 | 0.551 | 4.416 | 0.264 |
| 192 | 2.467091 | 36.943099 | 1.873552 | 0.283 | 2.224 | 0.070 |
| 384 | 2.467294 | 36.945445 | 1.873524 | 0.143 | 1.106 | 0.016 |
| 768 | 2.467401 | 36.944830 | 1.873524 | 0.072 | 0.554 | 0.019 |

At $N=192$ the integrated mean wall pressure is 249,978 Pa and the gauge load is 148,653 N/m. The raw excess is 5.482 MW/m against 5.362 MW/m from the jump. At that resolution the first-order option gives 9.674% raw excess error. Additional turns at $(M,\theta,\gamma)=(2,10^\circ,1.4),(3.5,8^\circ,1.3),(5,22^\circ,1.4)$ give 1.781%, 3.528% and 0.441% raw excess error at $N=384$. The middle case misses the 10% screen at $N=96$ with 14.067%.

The default tube has $(p_R,\rho_R)=(0.1,0.125)$ and $t/t_0=0.2$. The exact star pressure is 30,714.665 Pa, the front is at 0.850431 m and the integral is 665.569 J/m².

| Tube N | $p_2$ (Pa) | Front (m) | Pressure relative L1 (%) | Raw (J/m²) | Raw error (%) | Area estimate (J/m²) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 160 | 30,723.484 | 0.851122 | 0.454 | 790.492 | 18.769 | 676.813 |
| 320 | 30,717.011 | 0.850808 | 0.222 | 728.325 | 9.429 | 666.247 |
| 640 | 30,715.237 | 0.850627 | 0.106 | 697.026 | 4.726 | 666.862 |
| 1024 | 30,714.953 | 0.850556 | 0.066 | 685.265 | 2.959 | 666.253 |

At $N=320$ the +62.756 J/m² discrepancy splits into +6.694 J/m² from projection and +56.062 J/m² relative to the projected exact states. The Rusanov velocity diffusion diagnostic is 1,603.824 J/m² in this run. Using it as the heat error would overstate the discrepancy by a factor above 25. The pressure-area estimates are closer here but their errors do not decrease monotonically. The first-order method at $N=640$ still misses the raw heat target by a wide margin with 52.171% error.

The vortex comparison uses $M=2$ and $\sigma=0.25$. Pressure L1 in the third column compares the transported vortex **without a shock** against smooth translation. The fourth column compares **the shock alone** against a stationary jump. The last columns involve the combined flow.

| Vortex N | Mean $\lvert\mathcal C(p)\rvert$ (Pa) | Smooth pressure error (%) | Planar heat error (%) | $\mathcal C(H_{\rm net})$ (J/m) | Combined net (J/m) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 1733.03 | 0.08555 | 7.844 | +0.361 | 9354.09 |
| 96 | 1679.71 | 0.03674 | 5.269 | +0.396 | 9119.48 |
| 128 | 1602.30 | 0.01877 | 3.934 | −1.344 | 8997.71 |
| 192 | 1637.51 | 0.00732 | 2.633 | −4.953 | 8878.91 |
| 256 | 1630.61 | 0.00385 | 1.976 | −1.954 | 8824.34 |
| 320 | 1651.92 | 0.00237 | 1.580 | −6.599 | 8785.23 |

The pressure contrast peaks at approximately 95 kPa on the coarsest grid and 272 kPa on the finest. A small front displacement generates a large pointwise pressure difference, so the mean absolute contrast is also reported. The sign of the energy contrast changes between $N=96$ and $128$. At $N=192$ the first-order result is +44.005 J/m, opposite in sign to the reconstructed result. **These computations do not resolve the sign of the physical interaction heat.** The smooth and shock-only controls cannot remove a numerical error that changes when the two features interact.

### External measurement comparison

[Olson, Liu, Ahmed and Douglass (2018), Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC5997295/) report nitrogen shock speeds measured in a dual-diaphragm facility. See the [NIST publication entry](https://www.nist.gov/publications/towards-traceable-transient-pressure-metrology). We take the first event of each pressure group, rows 1, 4, 7 and 10, without tuning the flow model. The inputs in [the reproducible test](../tests/test_shock.py) use the respective driver and driven pressures and equal initial temperatures. The density ratio equals the pressure ratio. We assume $\gamma=1.4$, $R=296.8$ J/(kg K), $T=293.15$ K, a single instantaneous diaphragm and a 4 m ideal domain to avoid end effects. We retain the 1.17, 1.37 and 1.57 m gauge distances from the start of the driven section. Observations end at 3.52 ms. The actual buffer venting, finite rupture, side walls and driver geometry are omitted.

| Event | Measured Mach ± reported $k=1$ | Ideal | N = 256 | N = 512 | N = 1024 | Last grid vs measurement (%) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1.268 ± 0.009 | 1.301920 | 1.302074 | 1.301221 | 1.301679 | +2.656 |
| 4 | 1.302 ± 0.003 | 1.336511 | 1.337336 | 1.335834 | 1.336218 | +2.628 |
| 7 | 1.439 ± 0.002 | 1.494869 | 1.495492 | 1.494064 | 1.494524 | +3.859 |
| 10 | 1.492 ± 0.007 | 1.539905 | 1.541012 | 1.539022 | 1.539578 | +3.189 |

All four finest-grid speeds are within 0.024% of the ideal calculation. All four exceed the experimental interval shown. A pressure-input sensitivity calculation changes both fill pressures by 1 kPa in opposite directions, corresponding to 0.01% of the reported 10 MPa full scale. The lowest resulting ideal speeds are 1.29846, 1.33309, 1.49151 and 1.53652. This perturbation alone does not explain the differences. The design omits several facility processes, so these data do not identify a unique cause. The intervals reflect the reported Mach uncertainties. A combined uncertainty analysis of model and experiment remains open.

### Numerical acceptance and scope

We check each conserved component and both contractions against a nondimensional residual tolerance of $5\times10^{-11}$. For start $A$, end $B$, signed boundary contraction $\Phi$ and summed source $S$ the reported ratio is

$$
|B-A+\Phi-S|/\max(1,|A|+|B|+|\Phi|+|S|).
$$

Across 47 runs, including all matched control paths, the maximum of the five conservative residuals was $3.16\times10^{-15}$ and the maximum energy-contraction residual was $1.75\times10^{-14}$. There were no rejected steps in that matrix. The regression tests separately force a rejected update and compare the accepted state and every ledger entry against an independent first-order step.

The engineering screens include 1% wall pressure, $0.2^\circ$ angle, 2% pressure L1, 2% tube downstream pressure, 3% tube density L1, 2 cells of wave travel, 2% gauge speed, 10% raw single-shock excess and 5% for the single-front estimator. The smooth vortex pressure screen is 0.3%. The screens test these benchmark cases. Device certification requires separate evidence. **31 of 47 runs passed all numerical screens.** The 16 misses comprise the first-order wedge at 96, all three first-order tubes, both first-order vortex controls, the reconstructed tube at 160, the four nitrogen tests at 128 and 256, and the Mach 3.5 additional ramp at 96. No failed screen is discarded. Laboratory differences are listed separately because a grid check cannot establish physical validation.

## 7. Formal evidence and boundaries

The listing below is the source extracted by `tests/test_shock.py --lean`. With a Lean 4.19.0 environment and compiled mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, invoke the checker from a shell where `lean` and its dependencies are on the search paths. A prepared Lake project can supply those paths.

```sh
ROOT="$PWD"
cd "$MATHLIB_PROJECT"
lake env "$ROOT/build/runtime/bin/python" "$ROOT/tests/test_shock.py" --lean
```

The checker runs the existing [dependency audit](../../research/proofs/Audit.lean.in) and an independent [kernel replay](../../research/proofs/Replay.lean) over every safe local declaration. The verified listing has 12 named theorems. The audit and kernel replay each counted 17 safe declarations, including 13 theorem declarations with generated helpers, and no omissions. The only recorded axioms were `propext`, `Quot.sound` and `Classical.choice`. The proof covers the contraction identities, the nonnegative local baseline terms given nonnegative wave coefficients, the merge bounds, and the integer-bin majorant. It does not verify Python, the floating-point environment, boundary modelling, convergence of the full solver, or an all-Mach multiphase theorem. Prior work already establishes the underlying flux and shock-heating concepts. No claim of priority is made.

<details>
<summary>Lean 4 source for the real-arithmetic statements</summary>

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kasumi.ShockMerge
open Set Real

theorem midpoint_of_curvature (f d k : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hk : ∀ x ∈ Icc a b, HasDerivAt d (k x) x)
    (hn : ∀ x ∈ Icc a b, 0 ≤ k x) :
    0 ≤ (f a + f b) / 2 - f ((a+b)/2) := by
  rcases hab.eq_or_lt with hab | hab
  · subst b
    rw [add_self_div_two, add_self_div_two, sub_self]
  let m := (a+b)/2
  have am : a < m := by dsimp [m]; linarith
  have mb : m < b := by dsimp [m]; linarith
  have cm : ContinuousOn f (Icc a b) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have mono : MonotoneOn d (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx ↦ (hk x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hk x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hn x (interior_subset hx))
  have la : Icc a m ⊆ Icc a b := Icc_subset_Icc_right mb.le
  have lb : Icc m b ⊆ Icc a b := Icc_subset_Icc_left am.le
  obtain ⟨x, hx, dx⟩ := exists_hasDerivAt_eq_slope f d am (cm.mono la)
    (fun t ht ↦ hd t (la (Ioo_subset_Icc_self ht)))
  obtain ⟨y, hy, dy⟩ := exists_hasDerivAt_eq_slope f d mb (cm.mono lb)
    (fun t ht ↦ hd t (lb (Ioo_subset_Icc_self ht)))
  have hxy := mono (la (Ioo_subset_Icc_self hx)) (lb (Ioo_subset_Icc_self hy))
    (hx.2.trans hy.1).le
  rw [dx, dy, show b-m = m-a by dsimp [m]; ring] at hxy
  have hi := (div_le_div_iff_of_pos_right (sub_pos.mpr am)).mp hxy
  change 0 ≤ (f a + f b) / 2 - f m
  linarith

def cold (g z : ℝ) := z ^ g / (g-1)

theorem cold_ordered {g a b : ℝ} (hg : 1 < g) (hg' : g ≤ 2)
    (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ (cold g a + cold g b)/2 - cold g ((a+b)/2) ∧
    (cold g a + cold g b)/2 - cold g ((a+b)/2) ≤ g * a^(g-2) * (a-b)^2 / 8 := by
  let d := fun z : ℝ ↦ g*z^(g-1)/(g-1)
  let k := fun z : ℝ ↦ g*z^(g-2)
  have hp : 0 < g := by linarith
  have hd : ∀ x ∈ Icc a b, HasDerivAt (cold g) (d x) x :=
    fun _ _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hg.le)).div_const _
  have hk : ∀ x ∈ Icc a b, HasDerivAt d (k x) x := by
    intro x hx
    have hx' : 0 < x := ha.trans_le hx.1
    have h := ((Real.hasDerivAt_rpow_const (x := x) (p := g-1)
      (Or.inl hx'.ne')).const_mul g).div_const (g-1)
    convert h using 1
    dsimp [k]
    rw [show g-1-1 = g-2 by ring]
    field_simp [(sub_pos.mpr hg).ne']
    ring
  constructor
  · exact midpoint_of_curvature (cold g) d k hab hd hk
      (fun _ hx ↦ (mul_pos hp (Real.rpow_pos_of_pos (ha.trans_le hx.1) _)).le)
  have q := midpoint_of_curvature (fun x ↦ k a*x^2/2 - cold g x)
      (fun x ↦ k a*x - d x) (fun x ↦ k a - k x) hab
      (by
        intro x hx
        convert (((hasDerivAt_pow 2 x).const_mul (k a)).div_const 2).sub (hd x hx) using 1
        norm_num
        ring)
      (by
        intro x hx
        convert ((hasDerivAt_id' x).const_mul (k a)).sub (hk x hx) using 1
        ring)
      (fun x hx ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha hx.1 (sub_nonpos.mpr hg')) hp.le))
  dsimp [k] at q
  linarith

theorem cold_gap {g a b : ℝ} (hg : 1 < g) (hg' : g ≤ 2)
    (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (cold g a + cold g b)/2 - cold g ((a+b)/2) ∧
    (cold g a + cold g b)/2 - cold g ((a+b)/2)
      ≤ g * (min a b)^(g-2) * (a-b)^2 / 8 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact cold_ordered hg hg' ha h
  · rw [min_eq_right h, add_comm (cold g a), add_comm a b, show (a-b)^2 = (b-a)^2 by ring]
    exact cold_ordered hg hg' hb h

def excess (g r mx my e z : ℝ) := e - (mx^2 + my^2) / (2*r) - cold g z

def merge (g r s u v w t e f a b : ℝ) :=
  excess g ((r+s)/2) ((r*u+s*w)/2) ((r*v+s*t)/2) ((e+f)/2) ((a+b)/2)
    - (excess g r (r*u) (r*v) e a + excess g s (s*w) (s*t) f b)/2

theorem merge_bounds {g r s a b : ℝ} (hg : 1 < g) (hg' : g ≤ 2)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (u v w t e f : ℝ) :
    0 ≤ merge g r s u v w t e f a b ∧
    merge g r s u v w t e f a b ≤
      (r+s)*((u-w)^2 + (v-t)^2)/16 + g * (min a b)^(g-2) * (a-b)^2 / 8 := by
  have hrs : 0 < r+s := add_pos hr hs
  have identity : merge g r s u v w t e f a b =
      r*s/(4*(r+s))*((u-w)^2 + (v-t)^2)
        + ((cold g a + cold g b)/2 - cold g ((a+b)/2)) := by
    unfold merge excess
    field_simp [hr.ne', hs.ne', hrs.ne']
    ring
  have coeff : r*s/(4*(r+s)) ≤ (r+s)/16 := by
    rw [div_le_iff₀ (by positivity : 0 < 4*(r+s))]
    nlinarith only [sq_nonneg (r-s)]
  obtain ⟨lo, hi⟩ := cold_gap hg hg' ha hb
  rw [identity]
  constructor
  · exact add_nonneg (by positivity) lo
  · apply add_le_add _ hi
    rw [show (r+s)*((u-w)^2 + (v-t)^2)/16 =
        (r+s)/16*((u-w)^2 + (v-t)^2) by ring]
    exact mul_le_mul_of_nonneg_right coeff (add_nonneg (sq_nonneg _) (sq_nonneg _))

def b (g z : ℝ) := g*z^(g-1)/(g-1)

theorem pressure_dual {g z : ℝ} (hg : 1 < g) (hz : 0 < z) :
    b g z * z - cold g z = z ^ g := by
  unfold b cold
  have hx : z^(g-1)*z = z^g := by
    rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  field_simp [(sub_pos.mpr hg).ne']
  rw [mul_assoc g, hx]
  ring

theorem cold_support {g x y : ℝ} (hg : 1 < g) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ cold g y - cold g x - b g x * (y-x) := by
  have hb : MonotoneOn (b g) (Ioi 0) := by
    intro a ha c _ hac
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le hac (sub_nonneg.mpr hg.le)) (by linarith))
      (sub_nonneg.mpr hg.le)
  have hd (z : ℝ) : HasDerivAt (cold g) (b g z) z :=
    (Real.hasDerivAt_rpow_const (Or.inr hg.le)).div_const _
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨m, hm, eq⟩ := exists_hasDerivAt_eq_slope (cold g) (b g) h
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt) (fun z _ ↦ hd z)
    have he := hb (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans hm.1)) hm.1.le
    rw [eq] at he
    exact sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr h)).mp he)
  · subst y
    simp
  · obtain ⟨m, hm, eq⟩ := exists_hasDerivAt_eq_slope (cold g) (b g) h
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt) (fun z _ ↦ hd z)
    have he := hb (mem_Ioi.mpr (hy.trans hm.1)) (mem_Ioi.mpr hx) hm.2.le
    rw [eq] at he
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp he]

theorem tangent (j J u U v V z Z w W p P i I h H d : ℝ) :
    (I-H)*W - (i-h)*w =
      (u^2+v^2)/2*(J-j) - u*(J*U+P-(j*u+p)) - v*(J*V-j*v)
      + ((I*W + J*(U^2+V^2)/2 + P*U) - (i*w + j*(u^2+v^2)/2 + p*u))
      - d*(Z*W-z*w) - J*((U-u)^2+(V-v)^2)/2 - P*(U-u)
      + (d*z-h)*(W-w) - W*(H-h-d*(Z-z)) := by ring

theorem face (r R u U v V z Z w W p P t T h H d D a : ℝ) :
    let l := v+a*w
    let k := a*W-V
    let c := d*z-h
    let C := D*Z-H
    let mass := (l*r-k*R)/2
    let mx := (l*r*u-k*R*U+a*(t-T))/2
    let my := (l*r*v-k*R*V+p+P)/2
    let fz := (l*z-k*Z)/2
    (U-u)*((U+u)*mass/2-mx) + (V-v)*((V+v)*mass/2-my)
       - (D-d)*fz + C*V-c*v =
      -(p+P-c-C)*(V-v)/2 + (l*r+k*R)*((U-u)^2+(V-v)^2)/4
      + (l*(h-H-D*(z-Z)) + k*(H-h-d*(Z-z)))/2
      + a*((U-u)*(T-t)+(W-w)*(C-c))/2 := by
  dsimp
  ring

theorem dissipation {g r R z Z l k : ℝ} (hg : 1 < g)
    (hr : 0 < r) (hR : 0 < R) (hz : 0 < z) (hZ : 0 < Z)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (u U v V : ℝ) :
    0 ≤ (l*r+k*R)*((U-u)^2+(V-v)^2)/4 ∧
    0 ≤ (l*(cold g z-cold g Z-b g Z*(z-Z)) +
         k*(cold g Z-cold g z-b g z*(Z-z)))/2 := by
  exact ⟨by positivity, div_nonneg (add_nonneg
      (mul_nonneg hl (cold_support hg hZ hz)) (mul_nonneg hk (cold_support hg hz hZ)))
      (by norm_num)⟩

theorem rational_cap {g r s a b : ℝ} (hg : 1 < g) (hg' : g ≤ 2)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (u v w t e f : ℝ) :
    0 ≤ merge g r s u v w t e f a b ∧
    merge g r s u v w t e f a b ≤
      (r+s)*((u-w)^2 + (v-t)^2)/16 + g * max 1 (1/min a b) * (a-b)^2 / 8 := by
  have h := merge_bounds hg hg' hr hs ha hb u v w t e f
  have hz : 0 < min a b := lt_min ha hb
  have hc : (min a b)^(g-2) ≤ max 1 (1/min a b) := by
    rcases le_total 1 (min a b) with h1 | h1
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (sub_nonpos.mpr hg')).trans
        (le_max_left _ _)
    · have h2 := Real.rpow_le_rpow_of_exponent_ge hz h1
          (show (-1 : ℝ) ≤ g-2 by linarith)
      rw [Real.rpow_neg_one] at h2
      rw [one_div]
      exact h2.trans (le_max_right _ _)
  exact ⟨h.1, h.2.trans <| add_le_add le_rfl <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) (sq_nonneg _))
    (by norm_num)⟩

theorem packet_sq {x y s k j : ℝ} (hs : 0 < s)
    (hx : k ≤ s*x) (hx' : s*x < k+1) (hy : j ≤ s*y) (hy' : s*y < j+1) :
    (x-y)^2 ≤ (|k-j|+1)^2/s^2 := by
  rw [← div_pow, ← sq_abs (x-y)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [le_div_iff₀ hs]
  have h : |x-y| * s = |s*x-s*y| := by
    rw [← mul_sub, abs_mul, abs_of_pos hs, mul_comm]
  rw [h, abs_le]
  constructor
  · linarith only [hx, hy', neg_le_abs (k-j)]
  · linarith only [hy, hx', le_abs_self (k-j)]

theorem packet_cap {g r s a b top low u v w t du dv dz : ℝ}
    (hg : 1 < g) (hg' : g ≤ 2) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ top) (hs' : s ≤ top) (hl : 0 < low) (ha : low ≤ a) (hb : low ≤ b)
    (hu : (u-w)^2 ≤ du) (hv : (v-t)^2 ≤ dv) (hz : (a-b)^2 ≤ dz) (e f : ℝ) :
    0 ≤ merge g r s u v w t e f a b ∧
    merge g r s u v w t e f a b ≤
      (top*(du+dv) + g * max 1 (1/low)*dz)/8 := by
  have h := rational_cap hg hg' hr hs (hl.trans_le ha) (hl.trans_le hb) u v w t e f
  have vel : (r+s)*((u-w)^2+(v-t)^2) ≤ (2*top)*(du+dv) :=
    mul_le_mul (by linarith) (add_le_add hu hv) (by positivity) (by linarith)
  have m : max 1 (1 / min a b) ≤ max 1 (1/low) :=
    max_le_max le_rfl (one_div_le_one_div_of_le hl (le_min ha hb))
  have pg : 0 ≤ g := by linarith
  have scalar := mul_le_mul (mul_le_mul_of_nonneg_left m pg) hz (sq_nonneg _)
    (mul_nonneg pg (le_trans zero_le_one (le_max_left _ _)))
  exact ⟨h.1, by linarith only [h.2, vel, scalar]⟩

#print axioms Kasumi.ShockMerge.midpoint_of_curvature
#print axioms Kasumi.ShockMerge.cold_ordered
#print axioms Kasumi.ShockMerge.cold_gap
#print axioms Kasumi.ShockMerge.merge_bounds
#print axioms Kasumi.ShockMerge.pressure_dual
#print axioms Kasumi.ShockMerge.cold_support
#print axioms Kasumi.ShockMerge.tangent
#print axioms Kasumi.ShockMerge.face
#print axioms Kasumi.ShockMerge.dissipation
#print axioms Kasumi.ShockMerge.rational_cap
#print axioms Kasumi.ShockMerge.packet_sq
#print axioms Kasumi.ShockMerge.packet_cap
end Kasumi.ShockMerge
```

</details>
