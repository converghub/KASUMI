# Identifiability and conditional validation of coupled energy balances on moving space-time cells

**KASUMI research note, 2 January 2027.** Preprint. The derivation, implementation and manuscript used AI assistance. No priority claim is made. [Japanese summary](README.md) · [Proof entry point](../../examples/validation_limits.lean) · [Audit](audit.txt)

## Abstract

We construct a one-parameter family of solutions of an open three-dimensional mixture balance system. A moving gas shock, transverse vorticity, a frictional material sheet and viscoelastic shear coexist. Aggregate thermal and total energy currents, the initial and side values, and every tested heat balance coincide. Nevertheless, one constituent energy at an interior spatial point changes by $3a/16$. We determine the exact minimax radius for that value under a bound on a normal Fourier residual. We also prove a distinct ambiguity in the stress split and give sufficient conditions for local validation of a closed residual representation. All statements refer to explicitly specified solution and observation classes.

## 1. Model and question

The independent variable is $(t,x_1,x_2,x_3)$. A finite partition carries piecewise smooth component fields, with oriented internal faces measured on a separate space. The [bulk equations](../../proofs/formal/GeneralBulk.lean) include mass, three momentum rows, total energy, three Piola constraints and nine deformation evolution rows. The [solution predicate](../../proofs/formal/GeneralSystem.lean) also requires paired exchanges, nonnegative dissipations and a zero net supply of exchanged power. [Compatibility](../../proofs/formal/GeneralConservative.lean) imposes transmission of the deformation currents. All integrations below use admissible tests with finite heat integrals.

For fixed stage readouts $d_s,d_t,d_f$, write $G$ for tested thermal growth, $O$ for its outward transport and $P$ for reversible work. The tested budget is

$$
H_{\rm shock}+H_{\rm drag}+H_{\rm fluid}+H_{\rm solid}+H_{\rm slip}
 +(d_s-G)+(d_t-d_s)+(d_f-d_t)=d_f+O-P.
$$

The first five terms are nonnegative on nonnegative tests. The last three are signed differences. Interpreting them as discretization and stopping errors requires matched stage measurements. The balance equations leave constitutive information unspecified. We ask whether these observations nevertheless determine constituent energy.

There are distinct issues in other models. For example, [a two-dimensional full Euler Riemann problem](https://arxiv.org/abs/1805.11354) admits multiple entropy-admissible weak solutions for certain two-shock data. [Work on a compressible viscous fluid coupled to a three-dimensional viscoelastic solid](https://arxiv.org/abs/2108.03042) establishes weak existence up to collision under specified material hypotheses. Neither result implies the statements proved here.

## 2. Equal measurements with different interior energies

**Theorem 1.** Fix a laboratory Mach number $M\ge0$, relative upstream normal Mach number $Q>1$ and transverse vorticity parameters $Y,Z\in\mathbb R$. For the observation map defined in [Scope.observe](../../examples/validation_limits.lean), every real-valued predictor and every finite radius depending on those observations fail on some member of the open solution class.

**Construction.** Use the [moving planar example](../../proofs/formal/GeneralActive.lean) and its shear overlay with amplitudes $1,1$. Its eleven components comprise a gas shock, two interacting shear constituents and eight shear components. The subsystems share a moving cut and have no inter-subsystem pair forces. The gas at the chosen event retains upstream curl $(0,Y,Z)$ and downstream curl $(0,Y/R,Z/R)$, with density ratio $R=3Q^2/(Q^2+2)$. Define $s=M-Q$, $r=x_1-st$ and

$$
\psi=a\, t^2 r^2(1-r^2)^2(1-x_2^2)(1-x_3^2),\qquad
J=(\partial_1\psi,-\partial_t\psi,0,0).
$$

Its space-time divergence is zero. Every component of $J$ vanishes at $t=0$, on the cut $r=0$ and on all six side surfaces of the moving box $|r|,|x_2|,|x_3|\le1$. The ambient geometry is all space. These are data restrictions on the solution and do not assert boundary well-posedness of a separate bounded-domain problem. [Polynomial proof](../../examples/box_pulse.lean)

Given $J$, set $e'=e+J_0/\rho$ and $q'=q+J_{\rm space}-J_0 v$. Both thermal and total energy currents gain exactly $J$. Apply opposite signs to the two unit-density shear constituents. The increments cancel pointwise. Every face state, mechanical field and tested budget remains unchanged. The [current transformation](../../examples/thermal_current.lean) preserves the conservative laws and [the common nonnegative test](../../examples/open_twins.lean#L114) is supported inside the box for $0<t<1$, with all five physical integrals strictly positive.

At $(t,x)=(1,s+1/2,0,0)$ the first perturbed constituent gains $3a/16$ in specific internal energy. The predictor sees all fields except the constituent energy and heat flux in the interior. It also sees their prescribed values, both aggregate energy currents and all eight readings for every test and every fixed readout. Its output and radius are constant as $a$ varies. Taking $a$ unrestricted proves [the obstruction](../../examples/validation_limits.lean#L51). This unbounded case imposes no lower bound on internal energy. The transformation fixes entropy and generally violates a previously chosen caloric closure or heat-flux law.

## 3. A sharp positive-energy recovery problem

**Theorem 2.** Restrict to $|a|\le1/8$. Both changed energies stay positive on the closed moving box over $0\le t\le1$. In the normalized shear model let $F=q_1+\partial_1 e$ on the plus side at $(1,s,0,0)$. For a known bound $|F|\le\varepsilon$, $\varepsilon\ge0$, the minimax absolute error for the value in Theorem 1 is

$$
\mathcal R(\varepsilon)=\frac{3}{16}\min\left(\frac18,\frac{\varepsilon}{2}\right).
$$

**Proof.** On this box the energy perturbation is at most $4|a|$ in absolute value. The original shear energies exceed this bound. The current vanishes on the cut, but its time component has normal derivative $2a$ there at the stated event. Thus $F=2a$. A signed measurement recovers the energy correction as $3F/32$. The exact normal Fourier law eliminates this one mode. With only a bound, the unperturbed value attains the displayed radius. The opposite endpoints of the admissible amplitude interval give identical readings, so even a nonlinear predictor from the common eight readings incurs at least that error on one endpoint. [Positivity, recovery and sharpness](../../examples/open_twins.lean#L174)

## 4. A separate stress ambiguity

Write the total stress as $\sigma=-pI+\tau+E$, with elastic part $E$. Adding $b$ to pressure and $bI$ to viscous stress preserves $\sigma$. Viscous heating increases by $b\,\nabla\cdot v$, while compression work decreases by this amount. If $b=\lambda m\nabla\cdot v$ with a nonnegative mask $m$ vanishing at prescribed data and $\lambda\ge0$, the gain is nonnegative. Assuming integrability and positive weighted gain in the observed class, it can exceed any finite prediction and radius. This requires a region of nonzero divergence and is independent of the shear example. Prescribing the viscous trace removes the ambiguity for known total and elastic stress. The pressure error is bounded by one third of the sum of the three trace error bounds. [Hypotheses and proof](../../examples/stress_shift.lean#L254)

## 5. Conditional validation of a chosen system

For a chart of fields in a finite product of complete normed spaces consider a correction $u\mapsto u-R(u)$ in a product of closed balls of radii $r$ around $c$. Blocks may be infinite-dimensional. [Physical residuals](../../examples/coupled_validation.lean) are indexed by every cell point, face and prescribed datum. A sum of absolute and one-sided face violations vanishes exactly when the [trace law](../../examples/trace_residual.lean) holds on its domain.

**Theorem 3.** Suppose geometric first variations, regularity, positivity and trace prerequisites hold throughout the chart. Bound each physical defect by a multiple of $\|R\|$. Conversely, bound each member of a separating family of linear probes of $R$ by a multiple of the absolute value of a designated physical row. Multiple signed probes may use one nonnegative face row. On a locally finite closed convex cover assume branch derivatives with

$$
\|(v-DR(x)v)_i\|\le\sum_j A_{ij}\|v_j\|,\quad
\|R(c)_i\|+(Ar)_i\le r_i,\quad A\ge0,\quad
A^n{\bf1}\le k{\bf1},\quad 0\le k<1 .
$$

There is a unique coordinate in the tube satisfying all pointwise rows. Its field solves the weak system and the eight-term balance. For a trial $z$ in that tube, any component bound satisfying $\|R(z)_i\|+(Ab)_i\le b_i$ encloses the solution relative to $z$. With branch derivative weights $w_{ij}\ge0$ for the readouts and evaluation errors $\eta_i$, the individual errors are at most $\sum_j w_{ij} b_j+\eta_i$.

The [switching proof](../../examples/switching_result.lean) propagates local estimates along segments without enumerating crossings. An explicit contact feedback example has one-step gain 2 and two-step gain $1/2$. The theorem requires a single-valued correction and does not cover arbitrary discontinuous changes of geometry. The chart, residual comparisons and derivative bounds must be constructed for the actual closure. Uniqueness concerns pointwise roots represented in the tube.

## 6. Verification boundary

[Lean audit](audit.txt) covers all eight new files and their import closure. The [CAE study](../../../kasumi-cae/evidence/refined/README.md) separately checks the 1,318 final inequalities for 117 archived inputs. These numerical screens do not construct the chart required by Theorem 3. General existence, uniqueness and field-wide discretization bounds for arbitrary fluid-solid interfaces with specified constitutive laws remain open here.
