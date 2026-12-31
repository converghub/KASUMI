# Shock heating inferred from a normal velocity jump

**Priority remains open.** The downstream-density heat defect, its exact dependence on normal Mach number, and its weak-shock cubic all have precedents. [Ryu et al., Eq. (3) (F03)](https://arxiv.org/pdf/astro-ph/0305164v1#page=9) define the same flux for an ideal gas. [Kang et al., Appendix A (F04)](https://arxiv.org/pdf/0704.1521v1#page=14) give the efficiency from which both endpoint constants follow. An earlier [Lean identity for $\gamma=2$ (L05)](https://github.com/drakestapleton/omega-principia/blob/165c3a385a16606b105ce454b177927302cb2622/proofs/FluidMechanicsRankineHugoniotLaw.lean#L569-L604) even contains the cubic factor in that special case. The more specific question is how much heat is compatible with a known material, upstream density and normal velocity drop **when upstream pressure is missing**. The exact range, injective inverse, and estimates uniform in shock strength provide testable claims for that question.

## What the instruments would have to measure

Consider a compressive shock in a single material. In its rest frame let $V>0$ and $V/r$ be the upstream and downstream normal speeds, $\rho$ the upstream density, $r>1$ the density ratio, and $u=V(1-1/r)$ the positive velocity drop. Let $P=p+p_\infty>0$ be upstream effective pressure, $d>0$ the pressure rise, $\gamma>1$ the caloric exponent and $J=\rho V$ the mass flux. Both sides obey the same [stiffened-gas equation of state](../../proofs/formal/StiffPhase.lean). The measured thermal quantity in [the model](../../proofs/formal/ImpactHeat.lean) is energy per area per time,

$$
q=J\bigl(e_2-e(r\rho,s_1)\bigr)
  =\frac{V}{r(\gamma-1)}\bigl(P+d-Pr^\gamma\bigr).
$$

The reference state is the isentropic compression of the incoming gas to **downstream density**. The specific energy offsets $p_\infty/(r\rho)$ and $e_{\rm ref}$ cancel at that density. This permits the same ideal-gas formulas in effective pressure. The total thermal flux change also contains reversible work. Measuring the downstream temperature alone would not supply $q$.

[Anbu Serene Raj et al. (F01)](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/pseudosteady-shock-refractions-over-an-airwater-interface/C104BE41658B1D7CB93CAB039E2812AB) give the shifted thermodynamics, isentropic relation and jump conditions. In terms of the upstream shock-relative normal Mach number $N=V/\sqrt{\gamma P/\rho}>1$, put

$$
w=1-N^{-2},\qquad \alpha=\frac{2}{\gamma+1},\qquad
r=(1-\alpha w)^{-1},\qquad
u=\alpha wV,\qquad d=\rho Vu .
$$

The piston construction in [Fitzpatrick, Eqs. (14.127)–(14.131) (F02)](https://farside.ph.utexas.edu/teaching/336L/Fluid/node200.html) already relates these speeds and compression. [Vazza et al., Eq. (7) (F05)](https://arxiv.org/pdf/0808.0609v2#page=7) use the equivalent signed velocity jump with coefficient $3/4$ and the upstream sound speed to estimate shock Mach numbers. Removing that sound-speed input changes what can be inferred. The jump survives a common normal boost. $N$ is a relative speed ratio and need not equal the laboratory Mach number.

### Relation to earlier KASUMI papers

[WP 21, §2](../../papers/continuum.typ) already chooses this thermodynamic reference, as does [WP 24, §§3–4](../../papers/coupled.typ). In Theorem 3 of WP 24 the transverse sound speed $a(y)$ varies while $N$ remains fixed. There $\rho=1/a(y)^2$ and $u=Na(y)(1-1/r)$, so both $B$ and the shock heat $H$ are proportional to $a(y)$. Their ratio is precisely the constant $C$ considered here. If shock strength varies across a surface, the ratio of integrated heat to integrated predictor gives a $B$-weighted average of local corrections, assuming both integrals exist and the denominator is positive. Such an average cannot in general locate the individual strengths.

## Which older formulas coincide?

| Source | Comparison at the same pair of states |
|---|---|
| [Ryu et al. (F03)](https://arxiv.org/pdf/astro-ph/0305164v1#page=9) and [Schaal & Springel, Eqs. (6)–(9) (F06)](https://arxiv.org/pdf/1407.4117v2#page=5) | In the ideal gas, their energy densities are $p_i/(\gamma-1)$. Multiplying the pressure defect divided by $\gamma-1$ by the downstream velocity gives exactly $q$. They divide by the upstream kinetic flux $\rho V^3/2$. |
| [Springel, Eqs. (53)–(60) (F07)](https://arxiv.org/pdf/0901.4107v3#page=20) and [Meenakshi et al., Eqs. (11)–(16) (F08)](https://arxiv.org/pdf/2603.26882v2#page=4) | With $K_i=p_i/\rho_i^\gamma$, the dissipative rate $J\rho_2^{\gamma-1}(K_2-K_1)/(\gamma-1)$ is again $q$ for the ideal gas. Both studies also discuss spurious numerical heating. Their separation of adiabatic and dissipative terms predates this calculation. |
| [Cranmer, Eqs. (17)–(19) (F09)](https://arxiv.org/pdf/0906.2772v1#page=8) | The finite-shock temperature difference multiplied by $c_v$ in Eq. (18) is $q/J$. Converting this to heating per volume in a wave train involves a passage time. |
| [Rafikov, Eqs. (5)–(9), (13)–(14) (F10)](https://arxiv.org/pdf/1601.03009v1#page=2) | The postshock gas is expanded isentropically to the **original** density. Thus $J\,dQ/dm=r^{1-\gamma}q$ for an ideal gas. The factor approaches one for weak shocks and $[(\gamma-1)/(\gamma+1)]^{\gamma-1}$ in the strong limit. |
| [Ulmschneider, §§2, 6 (F12)](https://www.ita.uni-heidelberg.de/~ulm/papers/1990uHeidelberg.pdf#page=9) | The example compares a cubic in $r-1$ with entropy-based heating per volume over a wave period. Its finite-amplitude discrepancies cannot be transferred to a cubic in $u$ for the downstream energy defect. |

### The change of normalization

Let $\delta=q/(\rho V^3/2)$ and $\tau=(P+d)/P$. The no-cosmic-ray formulas of [Kang et al., Eqs. (A13)–(A14) (F04)](https://arxiv.org/pdf/0704.1521v1#page=14) and [Schaal & Springel (F06)](https://arxiv.org/pdf/1407.4117v2#page=5) amount to

$$
\delta=\frac{2(\tau-r^\gamma)}{\gamma(\gamma-1)N^2r},
\qquad
\tau=\frac{2\gamma N^2-(\gamma-1)}{\gamma+1}.
$$

Use the appendix for this comparison. Eq. (1) in the Kang et al. arXiv v1 text prints a squared speed in the denominator. A kinetic energy **flux** needs a cube, as in [Schaal & Springel, Eq. (7) (F06)](https://arxiv.org/pdf/1407.4117v2#page=5). Define

$$
B=\frac{\gamma+1}{12}\rho u^3,\quad C=\frac{q}{B},\quad
\delta_\infty=\frac{4}{(\gamma+1)^2}.
\qquad
C=\frac{6\delta}{(\gamma+1)(1-1/r)^3}
 =\frac{3\delta}{\delta_\infty w^3}.
$$

- **Weak limit.** In [Lindborg, Eqs. (2.11)–(2.14) (F11)](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/note-on-acoustic-turbulence/DEA95DC62A51818181F274EBE324DA09) the leading entropy increment divided by $c_v$ is $(\gamma^2-1)(d/P)^3/(12\gamma^2)$ for an ideal gas. With $u/c_1\sim d/(\gamma P)$ and $q/J\sim T_1\Delta s$, this gives $q\sim B$.
- **Strong limit.** The older efficiency formula gives $\delta\to\delta_\infty$, hence $C\to3$. For $\gamma=5/3$ the limiting efficiency is $9/16$. At $N=2$ the same gas has $r=16/7$, $\delta\simeq0.1543191$ and $C\simeq1.9508981$.
- **Between the limits.** Increasing $\delta$ alone gives no monotonicity for $\delta/w^3$. The [strict order and full range](../../proofs/formal/ImpactFluxLaw.lean) give the equivalent double inequality $\delta_\infty w^3/3<\delta<\delta_\infty w^3$ at every finite $N>1$. Both constants hold sharply for each exponent separately.

For a **fixed upstream state**, $K=\rho V^2=\gamma P+(\gamma+1)d/2$ and $w=1-\gamma P/K$. Consequently all $d>0$ are covered exactly once. The [two equivalent predictors](../../proofs/formal/ImpactFluxJump.lean) satisfy

$$
B=\frac{(\gamma+1)d^3}{12K\sqrt{\rho K}}
  =\frac{\gamma+1}{12}\rho u^3.
$$

At this fixed state, $q$ scales as $d^3$ for small rises and $q\sim d^{3/2}/\sqrt{2(\gamma+1)\rho}$ for large rises. The pressure-jump and velocity-jump versions of a “cubic law” can therefore describe very different behavior.

## An inverse experiment

Hold $u>0$, $\rho$ and the entire equation of state fixed. Every $0<w<1$ gives exactly one pair of pressures through

$$
V=\frac{u}{\alpha w},\qquad d=\frac{\rho u^2}{\alpha w},
\qquad P=\frac{\rho u^2(1-w)}{\gamma\alpha^2w^2},\qquad p=P-p_\infty .
$$

The [construction](../../proofs/formal/ImpactFluxPiston.lean) and [inverse theorem](../../proofs/formal/ImpactFluxIdentify.lean) therefore give the **open** attainable interval $B<q<3B$, with a unique pair $(p,d)$ for each heat in the interval. The [minimax result](../../proofs/formal/ImpactFluxRisk.lean) follows directly. For any estimate $z$, the supremum of the absolute error is $B+|z-2B|$. The unique best estimate is $2B$. Neither extreme flux is attained.

This experiment permits any positive effective pressure. At fixed $u$ the weak endpoint requires $P\to\infty$ and $d\to\infty$. At the strong endpoint $P\to0$ and $d\to\rho u^2/\alpha$. Imposing $p\ge0$ with $p_\infty>0$ cuts off the strong end. A bound on pressure or on upstream sound speed also changes the admissible interval. The [uniform inverse estimate](../../proofs/formal/ImpactFluxModulus.lean) bounds the error in $w$ by twice the error in $C$ at fixed $\gamma$. The [optimal slope](../../proofs/formal/ImpactFluxLocal.lean) improves the multiplier to $(\gamma+1)/\gamma$. Recovering $N=(1-w)^{-1/2}$ near $w=1$ or $P$ near $w=0$ can still be ill-conditioned.

## Where the analysis uses established mathematics

The [curvature comparison](../../proofs/formal/ImpactFluxSlope.lean) transfers monotonicity twice by [Cauchy's mean-value theorem](../../proofs/formal/ImpactFluxTransfer.lean). The general zero-endpoint rule is classical, as reviewed by [Pinelis, §1 (M01)](https://pages.mtu.edu/~ipinelis/lhosp/borwein.pdf#page=3). There is another way to compare with older results using the coefficients from [the bounded Mach coordinate](../../proofs/formal/ImpactFluxMach.lean) and [the recurrence](../../proofs/formal/ImpactFluxSeries.lean).

Let $b_0=2$ and $R_n=b_{n+1}/b_n=[2+(n+1)\alpha]/(n+4)$. For $0<w<1$,

$$
C=3-(1-w)\sum_{k=0}^{\infty} b_k w^k
 =1+\sum_{k=1}^{\infty}(b_{k-1}-b_k)w^k .
$$

Every $R_n$ is strictly between zero and one. Positivity of the last series coefficients proves strict increase. Equivalently, [Biernacki & Krzyż, Lemma 1 (M02)](https://bc.umcs.pl/Content/30632/PDF/czas4050_9_1955_8.pdf#page=2) applies to the ratio of $\sum b_kw^k$ and the geometric series with all coefficients one. At fixed $w$, increasing $\gamma$ decreases $\alpha$ and hence every $b_k$ with $k\ge1$. This explains the [material order](../../proofs/formal/ImpactFluxOrder.lean) at fixed shock Mach. The discarded mass in the second series after degree $n$ is $b_n$, since $b_n\le6/(n+3)$. This accounts for the [sharp polynomial error](../../proofs/formal/ImpactFluxLocal.lean) on the closed interval, including the limiting values at zero and one.

### Rational enclosures and earlier tail bounds

For $x=\alpha w$, $a=\gamma+2+n$ and $c=4+n$, the [Gauss series (M03)](https://dlmf.nist.gov/15.2#E1) gives

$$
\frac{\sum_{k=n}^\infty b_kw^k}{b_n w^n}
={}_2F_1(1,a;c;x).
$$

Indeed the consecutive term ratios on the right are $x(a+j)/(c+j)$ for $j\ge0$. They lie between $x$ and $xa/c=R_n w$. Thus the normalized tail lies between the two geometric sums $1/(1-x)$ and $1/(1-xa/c)$. The order reverses at $\gamma=2$. Multiplication by $-(1-w)b_nw^n$ reverses the order again in the flux.

| Prior estimate | Exact specialization and scope |
|---|---|
| [Karp, Theorem 7 and Corollary 2 (M04)](https://arxiv.org/pdf/1409.3071v1#page=8) | For $1<\gamma\le2$, use one upper and one lower shape parameter, $a\le c$, and $\sigma=1$. The first lower bound is $1/(1-xa/c)$. The first upper bound is $1+(a/c)x/(1-x)$, which isolates one term before bounding the remainder geometrically. |
| [Johansson, §4.1, proof of Theorem 1 (M05)](https://arxiv.org/pdf/1606.06977v2#page=7) | For $\gamma\ge2$, pairing $a$ with $c$ gives the majorizing ratio $x(1+\lvert a-c\rvert/c)=xa/c$. The other upper parameter, one, cancels the factorial. |
| [FLINT, Theorem 1 and Lemma 2 (M06)](https://flintlib.org/doc/algorithms/special-functions/hypergeometric.html#thm-tail) | For real positive $a,c$, taking the starting index zero in Lemma 2 bounds $(a+j)/(c+j)$ above by $\max(1,a/c)$. Swapping $a,c$ and taking reciprocals gives the lower bound. Both ratio estimates thus have a general precedent. |

This comparison uses conventional special functions to explain the overlap. The [Lean enclosures](../../proofs/formal/ImpactFluxEnclose.lean) use a [differential residual](../../proofs/formal/ImpactFluxODE.lean) for a single real power. The [nested intervals](../../proofs/formal/ImpactFluxNested.lean) and [uniform width](../../proofs/formal/ImpactFluxRemainder.lean) apply after multiplication by the factor $1-w$ in $C$. A claim of priority for geometric truncation, ratio monotonicity or general hypergeometric bounds would be unjustified.

## Existing Lean work on shocks

- [M4TH, scalar shock reduction (L01)](https://github.com/Alektronnik/M4TH/blob/48b4b234249d5d8adc9ac7ea875c46fa8b80db3e/ConservationLaws/ConservationLaws/ShockReduction.lean#L312-L346) reduces the weak integral of a traveling step to a jump residual. [PDEAtlas, system planar shocks (L02)](https://github.com/lean-dojo/PDEAtlas/blob/214af299c1321427e04441c92d96e1a242f38920/PDE/Hyperbolic/ConservationLaw/System/PlanarShock.lean#L116-L188) includes vector Rankine–Hugoniot and entropy criteria for two constant states in one space dimension.
- [PDEAtlas, p-system (L03)](https://github.com/lean-dojo/PDEAtlas/blob/214af299c1321427e04441c92d96e1a242f38920/PDE/Hyperbolic/ConservationLaw/System/PSystem/Shock.lean#L314-L387) expresses mechanical entropy production by a stress quadrature error and proves strict dissipation under stress and strain assumptions. Its [cubic example (L04)](https://github.com/lean-dojo/PDEAtlas/blob/214af299c1321427e04441c92d96e1a242f38920/PDE/Examples/Hyperbolic/ConservationLaw/System/ShockCurve/Cubic.lean#L33-L98) has scalar conservation flux $v^3/3$ and concerns a quadratic shock-speed error. The caloric calculation here compares two internal energies at a common density.
- [Stapleton, §3 (L05)](https://github.com/drakestapleton/omega-principia/blob/165c3a385a16606b105ce454b177927302cb2622/proofs/FluidMechanicsRankineHugoniotLaw.lean#L569-L604) gives integer identities after clearing denominators, including the compression ceiling and the numerator governing the entropy derivative. A particularly close overlap occurs at $\gamma=2$. Put $N^2=m/n$ with positive integers $m>n$. The cubic identity at lines 587–590 gives

  $$
  \tau-r^2=\frac{4(m-n)^3}{3n(m+2n)^2}.
  $$

  Substitution into $q/B$ yields $C=3m/(m+2n)=r$. Thus the special-case cubic cancellation already has a machine-readable algebraic precedent. The cited declaration quantifies over integers. The [full range theorem](../../proofs/formal/ImpactFluxEndpoint.lean) uses all real $\gamma>1$ and real compression ratios.

## Search scope and limitations

The [source register](priority-sources.tsv) records equation numbers, versions and review dates. Searches covered indexed articles and arXiv full text on shock thermalization efficiency, heating after isentropic compression or release, weak and strong acoustic shocks, piston and particle velocities, and cubic velocity jumps. The mathematical search also covered monotone ratios, positive hypergeometric series and rigorous remainders. The proof search combined Rankine–Hugoniot, shock, entropy and stiffened gas with Lean, Coq, Rocq and Isabelle. For the cited Lean projects the check was of pinned source statements. No third-party build or kernel audit was performed.

No reviewed source stated the entire fixed-velocity range and inverse with the same normalization and guarantees. Search coverage is incomplete, especially for unindexed proceedings, private repositories and differently parameterized inequalities. These results assume the single-material jump laws and exact input data. Applying them to a computed shock requires separate control of trace errors, front location, material modeling and any additional transport across the front. The analysis alone cannot identify all heat sources or bound a general three-dimensional coupled solution.
