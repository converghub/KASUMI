# How many readings separate the heat sources and numerical errors?

**Priority remains open.** Signed splits of numerical error, cancellation between errors, identification of thermal sources, and worst-case design for bounded noise all have substantial precedents. For sampling compare [Baranowski, Proposition 1 and Theorem 1 (O13)](https://arxiv.org/pdf/2610.26326v1#page=4) and [Filmus, Moran and Nesterova, Main Theorems 1–2 (O22)](https://arxiv.org/pdf/2605.19625v1#page=2). For error attribution, compare [Flynt and Mavriplis, §II.E (N03)](https://scientific-sims.com/HOME/assets/papers/Flynt_Paper_2014.pdf#page=6) and [Chaudhry, Estep and Tavener, Theorem 3 (N06)](https://arxiv.org/pdf/2111.00606v2#page=14). The specific questions worth testing against these precedents are which stopped outputs match the optimum for all output grids, when a zero total hides three strictly nonzero errors, and when a finite collection of smooth, width-limited thermal windows attains the sharp error of the entire observation family.

## What varies in the comparison

Write $x=(H,D,F,S,L)$ for integrated shock heating, drag, fluid viscosity, solid viscosity and interfacial slip on **one** reference band. The numerical target adds three signed differences $X,Y,Z$ in that order for space, time and incomplete iteration. In both models compared below, the last three entries are specified linear functions of the first five once the discretization and stopping rule are fixed. Recovering eight entries from five readings is consistent with this five-dimensional structure. It gives no procedure for eight independent unknowns.

| Available data | What a scalar reading supplies | Exact target |
|---|---|---|
| One stopped run and two runs with zero velocity sweeps | Three changes of internal energy in the reduced finite-volume system | $X,Y,Z$ for the first run |
| Two thermal windows and those three runs | Two weighted sums of the five heats and three computed changes | $H,D,F,S,L,X,Y,Z$ |
| Two thermal windows and three specially chosen runs | Measurements on two time partitions and the coarsest layer mesh | All eight entries for every target grid, from the same five numbers |
| Five thermal windows | Five weighted sums, without any measured numerical increment | All five heats and the three model-dependent entries obtained from them |

A **thermal window** here gives [`thermalRead`](../../proofs/formal/ImpactCylinderRimLens.lean), a net internal-energy balance less work over a co-moving spacetime region. It already requires more information than a thermometer supplies. A **run** uses a specified numerical model, including source and outflow information for the same unknown state. One cannot manufacture those three numbers from the two thermal windows alone. The inverses use no externally supplied exact solution of the coupled PDE. They do use the exact response laws of this constructed family, the clock and the measurement geometry.

The aperture results concern a cylindrical arc of radius $R>0$, positive surface tension and a band $-R/2\le a<b\le R/2$. The stationary-front condition in the underlying frame is `r.D = 0`, unrelated to our symbol $D$ for drag. Laboratory motion is allowed. [`InteriorRun`](../../proofs/formal/ImpactCylinderRimRetune.lean) imposes a strict duration bound, an ordering of material exponents and the pressure margin $\sigma/R<1/\gamma$ with surface tension $\sigma$. The duration is shorter than [`solidTime`](../../proofs/formal/ImpactFiberWindow.lean), which includes viscosity, stiffness, shear and material restrictions. The [alternative solutions](../../proofs/formal/ImpactCylinderRimPhysical.lean) keep the designated pressure parameters, material, wave, viscosity, Mach and curl observations and integrated mechanical transfers fixed as specified there. They can vary a profile and drive parameters. Existence of an open neighborhood of physically realized heat vectors is the crucial input for lower bounds. A class with the full drive and profile prescribed can have much less uncertainty.

[`arbitrary_mach`](../../proofs/formal/ImpactLensExactMach.lean) constructs examples for any laboratory Mach number $M\ge0$, upstream shock-relative normal Mach number $N>1$, prescribed curl component, positive radius and positive duration, choosing a compatible drive, arc, frame and profile. These are [trace readings](../../proofs/formal/ImpactCylinderRimMach.lean) at [`wavePoint`](../../proofs/formal/ImpactCylinderRimTrace.lean), with co-moving transverse coordinate $-1/2$. The construction sets the tension to $R/(2\gamma)$ for gas exponent $\gamma>1$. Its freedom to tune the drive with duration matters.

The [sheared gas branches](../../proofs/formal/CoupledFront.lean) meet at a [planar shock](../../proofs/formal/ImpactCurvedGraph.lean). The curved surface is a separate [capillary contact](../../proofs/formal/ImpactRimMesh.lean). It carries traction and zero intrinsic heat in this construction. The pressure offset [changes reversible work](../../proofs/formal/ImpactOffsetFront.lean) and [`heats_eq`](../../proofs/formal/ImpactRimHeat.lean) identifies the five heat functionals with those of the underlying layered construction. The observation matrix cannot be assumed to hold for a generic moving shock, an arbitrary vortex field or an independently prescribed free boundary.

## From the heat balance to a cancellation test

The [three differences](../../proofs/formal/FiveTerms.lean) compare the continuum storage change with the semidiscrete one, then with fully solved backward Euler, then with the stopped path. [The combined balance](../../proofs/formal/CoupledBalance.lean) sums them with $H,D,F,S,L$. Choosing different intermediate states can change individual terms while keeping their sum. The iteration term equals residual work alone exactly when the accompanying drift vanishes. The [shock flux](../../proofs/formal/FrontHeat.lean) multiplies the mass flux by the [irreversible energy increment](../../proofs/formal/StiffPhase.lean) at the downstream density.

The [port model](../../proofs/formal/ImpactPortCell.lean) has one open cell, two unit masses with opposite velocities, linear relaxation and a prescribed energy outflow. Its layer quadrature has $m\ge1$ midpoints **per layer**. It represents the matched integrated balance of this family. A mesh of three-dimensional shock-capturing cells solving for the shock, interface and displacement from initial data would require further analysis.

Measure time in units of the relaxation time. Let $T$ denote the common observation duration, $n\ge1$ the time-step count, $h=T/n$ and $j$ the number of iterations per step. With a positive velocity scale $u$, shear factor $C$, viscosity $\nu$ and stiffness $k$, the [matching assumptions](../../proofs/formal/ImpactPortMatch.lean) give zero continuum storage change and

$$
D=u^2(1-e^{-2T}),\qquad F=C\nu T/3,\qquad S=7C(\nu-kT/2)T/3 .
$$

[`match_band`](../../proofs/formal/ImpactPortBand.lean) links those assumptions to the actual band budget. For positive $C,\nu,k$ and $0<T\le\nu/k$ this gives $7F/2\le S<7F$, also used in [`signs`](../../proofs/formal/ImpactSurveyEvidence.lean). The [outflow rate](../../proofs/formal/ImpactPortDrain.lean) is $2u^2 e^{-2t}+C(2\nu-kt)/(12m^2)$. The factor $1/(12m^2)$ comes from [midpoint integration of a quadratic](../../proofs/formal/ImpactPortMidpoint.lean). The outflow law contains the exact exponential, an important modeling input.

A [sweep](../../proofs/formal/ImpactPortIteration.lean) for a step starting from $x_0$ replaces $v$ by $v-((1+h)v-x_0)/(1+h)^2$, starting with $v=x_0$. Set

$$
\lambda_j=\left(\frac{h}{1+h}\right)^j,\quad \beta=\frac1{1+h},\quad
\theta_j=\frac{1+h\lambda_j}{1+h},\quad
A_j=\frac{1-\theta_j^{2n}}{1-e^{-2T}},\quad
B=\frac{1-\beta^{2n}}{1-e^{-2T}},\quad c(h)=\frac{2h}{e^{2h}-1}.
$$

In [`factorization`](../../proofs/formal/ImpactPortLift.lean) and [`signed_lift`](../../proofs/formal/ImpactPortSigns.lean), the signed entries are

$$
X=-\frac{F/4+S/28}{m^2}<0,\qquad
Y=(B-c(h))D+\frac{F/4-S/28}{nm^2}>0,\qquad
Z=(A_j-B)D<0 .
$$

The [time estimate](../../proofs/formal/ImpactPortRate.lean) $hc(h)/2\le B-c(h)<\min(h,1)$ and [iteration estimate](../../proofs/formal/ImpactPortLoss.lean) $-\lambda_j<A_j-B<0$ quantify the signs. By [`read_sum`](../../proofs/formal/ImpactPortOutput.lean), the actual computed internal-energy change $y(m,n,j)$ equals $X+Y+Z$. Adding outward transfer and subtracting work gives the sum of all eight terms. The change by itself is neither total heating nor a norm of the error in the field.

For fixed $F,S>0$, a zero change requires

$$
 A_j>c(h),\qquad
 D=\frac{(1-1/n)F/4+(1+1/n)S/28}{m^2(A_j-c(h))}.
$$

These conditions also suffice. [`criterion`](../../proofs/formal/ImpactPortBlind.lean) realizes the cancellation by an alternative with the other four heats unchanged precisely when $A_j>c(h)$. Two or more sweeps suffice for this **possibility** at every positive step. One sweep in one step works exactly above the positive root of $(2+3h+2h^2)e^{2h}=2(1+h)^4$, [bracketed](../../proofs/formal/ImpactPortRoot.lean) between $0.353092495$ and $0.353092496$. These statements do not predict a zero total for every drive. Holding the drive fixed and doubling $m$ moves the change strictly upward under [`detect`](../../proofs/formal/ImpactPortOutput.lean).

### What is already established about error attribution

| Prior result | Consequence for interpreting the port model |
|---|---|
| [Estep, Tavener and Wildey, Theorem 4.1 (N01)](https://www.math.colostate.edu/~tavener/manuscripts/wildey/EstepTavenerWildey-2009.pdf#page=4) | A transient conjugate heat-transfer problem already has a seven-term representation including time, space, iteration and transfer errors. Splitting coupled thermal errors has a long history. |
| [Selim, Logg and Larson, Eq. (19) (N02)](https://arxiv.org/pdf/1205.3096v1#page=8) | An exact signed split into spatial and temporal terms and a lack-of-orthogonality term is available for an incompressible flow splitting method. Its third term can include splitting effects. The identity uses a dual solution before computable estimates are introduced. |
| [Steiner and Noelle, Theorem 1 and Eq. (18) (N13)](https://www.igpm.rwth-aachen.de/Download/reports/pdf/IGPM295.pdf#page=8) | In a compressible-flow application the adjoint residual splits into space and time contributions. Nonlinear boundary and linearization terms also appear in the output-error identity. The list of contributions depends on the governing and discrete equations. |
| [Flynt and Mavriplis, Eqs (30)–(36) (N03)](https://scientific-sims.com/HOME/assets/papers/Flynt_Paper_2014.pdf#page=6) | A particularly close match in the **names of the three errors**. They estimate space, time and incomplete-convergence effects on an unsteady output by a discrete adjoint and additive linearization. They discuss interactions omitted in that approximation. |
| [Di Pietro et al., Corollary 4.5 (N04)](https://who.rocq.inria.fr/Martin.Vohralik/Files/Pub_JCP_14.pdf#page=17) and [Di Pietro, Vohralík and Yousef, Corollary 5.4 (N05)](https://who.rocq.inria.fr/Martin.Vohralik/Files/Pub_CMA_14.pdf#page=14) | Multiphase Darcy flow, including a thermal model, already has nonnegative estimates for spatial, temporal, linearization and algebraic contributions controlling an error measure. A norm upper bound answers a different question from inversion for signed contributions. |
| [Chaudhry et al., Eq. (55) and p.15 (N06)](https://arxiv.org/pdf/2111.00606v2#page=14), [Eça et al. (N07)](https://www.marin.nl/en/publications/numerical-errors-in-unsteady-flow-simulations) and [Chu, Eq. (5) (N08)](https://arxiv.org/pdf/0811.2847v2#page=5) | Space-time parallel iterations provide a signed error representation and a case where more iterations reduce cancellation and increase total error. Interference is also studied in manufactured flows. Time-step selection can cancel leading truncation terms. Here the cancellation test concerns the **full finite signed change** for a specified scalar mode, including its realization by a physical alternative. |
| [Giesselmann and Sikstel, Theorem 3.2 (N09)](https://arxiv.org/pdf/2305.01340v1#page=14) and [Giesselmann et al., §5 (N10)](https://arxiv.org/pdf/2604.01200v1#page=10) | State-error estimates are available for one-dimensional systems with small total variation and for specified multidimensional convection–diffusion equations. The bound on the recovered budget entries here cannot be substituted for those solution-norm estimates. |

### Physical and numerical heating

- [Komen et al., Eq. (44) (E01)](https://research.tue.nl/files/191011614/1_s2.0_S0010465520300047_main.pdf#page=16) discuss multiple contributions to the residual of a turbulent kinetic energy balance, including iteration and discretization. [Yigit et al., Eqs (1)–(3) (E02)](https://link.springer.com/article/10.1007/s10494-020-00190-6) evaluate numerical contributions to kinetic energy and thermal variance budgets. Thermal variance, kinetic energy and internal energy are distinct observables.
- [Sanderse and Trias, Eqs (54), (58) and (71) (E03)](https://ir.cwi.nl/pub/33613/33613.pdf#page=10) match the discrete viscous loss of kinetic energy with internal heating. [Thuburn, Fig. 6 (E04)](https://gmd.copernicus.org/articles/18/3331/2025/gmd-18-3331-2025.pdf#page=17) studies a global energy discrepancy. In [Thuburn, Sections 3 and 6 (E05)](https://agupubs.onlinelibrary.wiley.com/doi/full/10.1029/2026MS005938), tracer diagnostics partition numerical energy losses and expose uncertainty in local attribution even with a closed global accounting identity. Conservation alone gives little evidence that each inferred contribution is correct.
- [Matsumoto and Suzuki, Eqs (24)–(26) and Appendix B (E06)](https://arxiv.org/pdf/1402.0316v2#page=13) extract heating diagnostics from discrete MHD increments and test their limits for different waves. [Shi et al., Eqs (1)–(3) (E07)](https://arxiv.org/pdf/2002.00674v2#page=2) separate dissipative and adiabatic temperature changes by entropy and density changes. The thermodynamic choice behind the shock entry has a separate [comparison with same-volume isentropic baselines](../caloric/prior-art.md). This record takes that choice as part of the model.

## Three computed readings

Use $j>0$. Let $(y_0,y_1,y_2)$ denote $y(m,n,j), y(m,n,0), y(m,2n,0)$ with the **same duration**. Zero sweeps freeze velocity but leave the right-endpoint energy debit active. Thus $A_0=0$. Subtracting the two runs at the same time step eliminates both layer moments and the debit, giving $D=(y_0-y_1)/A_j$. The remaining steps are an exact two-level extrapolation after accounting for this $D$. With $\rho=(2c(h/2)-c(h))/A_j$ and $\eta=B/A_j$,

$$
 \begin{pmatrix} X\\Y\\Z\end{pmatrix}
 =
 \begin{pmatrix}
 \rho&-1-\rho&2\\
 \eta-\rho&2-\eta+\rho&-2\\
 1-\eta&\eta-1&0
 \end{pmatrix}
 \begin{pmatrix}y_0\\y_1\\y_2\end{pmatrix}.
$$

[`separate`](../../proofs/formal/ImpactPortThree.lean) applies this inverse to the paths. The sum of its outputs is always $y_0$, including for inconsistent or noisy data. That algebraic conservation check cannot certify that the inputs came from an admissible system.

For row $w$ and input errors bounded independently by $d_i$, the sharp perturbation of this linear formula is $\sum_i \lvert w_i\rvert d_i$. [`box` and `witness`](../../proofs/formal/ImpactPortLinear.lean) give the upper bound and an extremizing sign vector. Independently bounded here means that the whole Cartesian product is allowed. No probability model is involved.

- [The gain comparison](../../proofs/formal/ImpactPortAmplify.lean) bounds $\rho$ by its $n=j=1$ value, $2(1+h)^4 e^{-h}/(2+3h+2h^2)$. Its [maximum](../../proofs/formal/ImpactPortPeak.lean) is $32/(7e)$ at $h=1$.
- Under $\lambda_j\le1/2$, [`optimum`](../../proofs/formal/ImpactPortWorst.lean) gives the least **uniform infinity-norm Lipschitz constant of this inverse** over the stated $h,n,j$. It is $3+64/(7e)\approx6.36347$, attained on the spatial row at $h=n=j=1$. Taking $j\ge h$ suffices for the decay condition by [`decay_sufficient`](../../proofs/formal/ImpactPortCap.lean). Some restriction matters. From the displayed formulas, if $n=j=1$ and $h\to\infty$ then $A_1\sim 2/h$ and $B\to1$, so the absolute row sum for $Z$, $2(\eta-1)$, diverges.
- [`optimal_three`](../../proofs/formal/ImpactPortOptimalTriple.lean) addresses a distinct lower bound. For a fixed interior experiment and fixed $m,n,j$, each row cost is also unavoidable for any decoder when the error box is sufficiently small. Nearby physical alternatives can give the same observed vector while requiring opposite corrections. The permitted smallness may depend on the experiment and discretization.

The extrapolation principle has direct precedents. [Sidi, Definition 1.2 (N11)](https://asidi.cswp.cs.technion.ac.il/wp-content/uploads/sites/142/2023/03/P006_JIMA.GREP_.pdf#page=2) solves for a limit and coefficients of prescribed error functions. [Sidi, Eq. (1.3) and Theorem 2.4 (N12)](https://asidi.cswp.cs.technion.ac.il/wp-content/uploads/sites/142/2023/03/P044a_Numer.Math_.FGREP_.pdf#page=8) uses sums of absolute coefficients to study stability. Here the exact finite response space follows from the dissipative mode, the layer quadrature and the specified stopping map. Outside that space there may be an additional model error. The uniform constant bounds perturbations of the three scalars and does not bound this extra error.

### What two thermal measurements add

For $p>0$ take two windows whose widths on the active layer are $1$ and $1+p$, in half-width units. Their outputs are $z_0=H+U$ and $z_1=H+(1+p)U$ with $U=D+F+S+L$. Hence $U=(z_1-z_0)/p$ and $H=z_0-U$. Put

$$
 a_0=-m^2X,\qquad b_0=nm^2\bigl(Y-(B-c(h))D\bigr).
$$

Then $F=2(a_0+b_0)$, $S=14(a_0-b_0)$ and $L=U-D-F-S$. [`physical_mixed`](../../proofs/formal/ImpactPortMixed.lean) ties this inverse to the five actual readings. [`optimal_mixed`](../../proofs/formal/ImpactPortLocal.lean) gives the small-noise componentwise minimax radii from the **composed** matrix. Replacing each intermediate by an independent interval discards cancellations.

There is a conditioning cost. Holding $y_0,y_1$ fixed, a perturbation $\delta$ of $y_2$ changes $X$ by $2\delta$, $Y$ by $-2\delta$ and $F$ by $-4(n+1)m^2\delta$. This follows by substitution in [`layersFrom`](../../proofs/formal/ImpactPortMix.lean). Even very accurate separation of the three errors can be a poor way to infer the physical heats on a fine target mesh. The factor $6.36347$ applies only to the three signed errors in the specified decay regime.

## Which three runs are worth computing?

There is a second, distinct experiment. Its measurement grids can differ from **every** grid on which answers will be requested. For fixed $T,p>0$ the complete observation family in [`Channel`](../../proofs/formal/ImpactDesignAccess.lean) comprises the same two thermal integrals and every increment $y(m,n,j)$ with $m,n\ge1$ and $j\ge0$. The only thermal data in this family are the two constant widths. In this section $t,r\ge0$ denote absolute error budgets. Allow errors up to $t$ on either integral. For each computed increment the permitted absolute error $e_{mnj}$ may satisfy

$$
 r/m^2\le e_{mnj}\le r .
$$

This includes uniform noise and noise decreasing like the midpoint defect. The lower inequality concerns the **allowed bound**, never the realized perturbation. An exact reply is always permitted. One report assigns one number to each channel, so re-querying it adds no information.

[`minimax`](../../proofs/formal/ImpactDesignMinimax.lean) compares access to the entire family with a [fixed plan](../../proofs/formal/ImpactDesignAccess.lean) of five scalar readings. Both give the same minimum worst-case error

$$
 R_{\rm mix}=\max\bigl((1+2/p)t,\ 2t/p+16r\bigr)
            =2t/p+\max(t,16r)
$$

over **all eight entries on all target grids simultaneously**. Sharpness holds for interior experiments and sufficiently small $t,r$, including zero, with a common smallness threshold over the grids and the allowed choices of $e$. The upper bound holds for all nonnegative budgets. The change between the two active bounds occurs at $t=16r$. These are deterministic maximum errors. No averaging or independence in the probabilistic sense enters this statement.

### A finite design and a matching pair

1. Keep the two thermal readings. Use one midpoint per layer for each computed reading. The three triples $(m,n,j)$ are $(1,1,5\lceil T\rceil)$, $(1,1,0)$ and $(1,n_*,j_*)$. The [schedule](../../proofs/formal/ImpactDesignSchedule.lean) takes $(n_*,j_*)=(64,2)$ for $T\le7/4$ and $(\max(8,\lceil 2T\rceil),0)$ otherwise. The rational implementation of the schedule is compared with the real one in [`scheduled`](../../proofs/formal/ImpactSurveySchedule.lean). Thus **two time partitions** suffice. The first two runs use different iteration counts on the same partition. This is a bound on readings. Work per reading can grow with $T$.
2. Let $b_*, -c_*, z_*$ denote the three coefficients $A_j-c(h)$ of $D$ and write $u_*=(1-1/n_*)/4$, $v_*=(1+1/n_*)/28$. The rows on $(D,F,S)$ are $(b_*,0,-1/14)$, $(-c_*,0,-1/14)$ and $(z_*,-u_*,-v_*)$. For readings $w_0,w_1,w_2$, [`tripleBack`](../../proofs/formal/ImpactDesignWeights.lean) returns

$$
 D=\frac{w_0-w_1}{b_*+c_*},\qquad
 S=-14(w_1+c_*D),\qquad
 F=\frac{z_*D-w_2-v_*S}{u_*}.
$$

3. Use the two windows for $H,U$ as before. The estimates for $D,F,S$ have errors at most $8r,16r,14r$ respectively. The important cancellation is in the **single composed row** for their sum. [`combined_price`](../../proofs/formal/ImpactDesignCompensation.lean) bounds its error by $16r$, giving $2t/p+16r$ for $L$. [`discretization`](../../proofs/formal/ImpactDesignUniform.lean) bounds errors in $X,Y,Z$ by $9r/2,25r/2,8r$ even at large steps. Thus the numerical entries do not raise the maximum. [`finite_upper`](../../proofs/formal/ImpactDesignPhysical.lean) carries this calculation to the physical readings and target.
4. For the reverse inequality take the direction

$$
 v=\bigl((1+2/p)t,\ 0,\ 2r,\ 14r,\ -(2t/p+16r)\bigr).
$$

Its two thermal responses are $t,-t$. Every possible computed output responds by $-r/m^2$, because the drag perturbation vanishes and $2u_*+14v_*=1$ holds for **any** step count. See [`action`](../../proofs/formal/ImpactDesignAdversary.lean). This direction explains both the factor $16$ and the permitted decrease of noise with $m$. The physical alternatives with heats $x\pm v$ from [`twins`](../../proofs/formal/ImpactDesignTwins.lean) admit the same central report. Their shock and slip coordinates impose both lower bounds even for a nonlinear decoder. More accurate fine-grid observations outside the stated range can exclude this pair.

[`five`](../../proofs/formal/ImpactDesignFive.lean) also gives five as the minimum query budget for any one target grid, allowing arbitrary deterministic decision trees. Along a noiseless base path, a deficient observation matrix leaves a heat direction unseen, as in [`deficient`](../../proofs/formal/ImpactDesignRank.lean). All the computed rows vanish on the shock and slip axes. Both constant thermal widths are needed for rank five. The formal membership clause concerns the path returned by [`visited`](../../proofs/formal/ImpactCylinderRimSurvey.lean), which pads an early exit with the flat channel.

These upper bounds also have an application to the inputs in [`combined_bound`](../../proofs/formal/ImpactSurveyScans.lean), subject to the legality and open-interval hypotheses there. Restricting the admissible data can exclude the pairs used for sharpness. The minimax statement concerns the larger family in [`good`](../../proofs/formal/ImpactDesignPhysical.lean). The separate [`stopped_bound`](../../proofs/formal/ImpactSurveyTarget.lean) uses the target-grid triple and its own three error bounds.

## Five thermal windows and a sharp threshold

Let $g$ be a $C^1$ half-width with $1\le g(y)\le 1+p$ at every transverse coordinate, where $p>0$. A [window](../../proofs/formal/ImpactCylinderRimLens.lean) uses axial bounds $-g(y)$ and $g(y)$ in the co-moving frame. On the reference band, [`shape_response`](../../proofs/formal/ImpactCylinderRimResponse.lean) gives the row

$$
 a(g)=\left(
 1,\ \frac12\int_0^2 g(y)\,dy,\quad
 3\int_0^1 y^2g(y)\,dy,\quad
 \frac37\int_1^2 y^2g(y)\,dy,\quad
 g(1)\right).
$$

The reading is $a(g)\cdot x$. The shock term has unit weight for every window. The slip term is a trace at $1$, so its weight can be changed with a narrow transition that has little effect on the integral weights. [`shape_scaled`](../../proofs/formal/ImpactCylinderRimRank.lean) shows why changing frame or moving to an allowed shorter band only rescales these rows. [`View`](../../proofs/formal/ImpactCylinderRimViews.lean) restricts the width at the seam alone. The threshold below uses the stronger **everywhere** bound in [`CappedView`](../../proofs/formal/ImpactCylinderRimEnvelope.lean).

Define

$$
 d_1=\sqrt[3]{1/2},\quad d_2=\sqrt[3]{9/2},\quad
 C_*=d_1+d_2-2,\quad p_*=\frac2{C_*}-2.
$$

For sufficiently small $\epsilon>0$, each reported window value may differ by at most $\epsilon$, with **one value assigned to each query**, including repeated queries. Error is measured by the largest absolute discrepancy over all target entries. For interior experiments with unknown amplitude, [`minimax`](../../proofs/formal/ImpactOpticsMinimax.lean) gives the same least worst-case radius on each port grid separately and on all port grids simultaneously. With unrestricted access to the capped thermal readings this radius is

$$
 R_*=\epsilon\max\left(1+\frac2p,\frac2{p C_*}\right).
$$

By [`phase`](../../proofs/formal/ImpactOpticsFinite.lean), even for **one** target grid a deterministic procedure with at most $\ell$ queries, possibly chosen from earlier answers, achieves $R_*$ **if and only if** $\ell\ge5$ and $p>p_*$. When this holds, one fixed layout works for all grids by [`choose_five`](../../proofs/formal/ImpactOpticsFinite.lean). Here $2.497776576\le p_*<2.497776577$ by [`near_threshold`](../../proofs/formal/ImpactLensExactChecks.lean). For $p\le p_*$, [`near`](../../proofs/formal/ImpactOpticsMinimax.lean) gives five windows approaching the optimal factor arbitrarily closely, uniformly in the target grid. No finite budget attains it at small positive noise. Noiseless recovery has no such width threshold. The [exact window readings](../../proofs/formal/ImpactLensExactPhysical.lean) determine the heats using a legal nonsingular layout for any $p>0$. The [five-query lower bound](../../proofs/formal/ImpactPortCount.lean) applies even to the larger `View` class. That file also treats a separate four-query problem with exactly known amplitude.

**Why earlier results have step restrictions.** [`finite_phase`](../../proofs/formal/ImpactCylinderRimPhase.lean) and [`capped_minimax`](../../proofs/formal/ImpactCylinderRimGlobal.lean) concern the earlier [normalized path model](../../proofs/formal/ImpactCylinderRimFactor.lean). There $\beta=(1+h)^{-1}$, $s$ is the terminal value of a [normalized path](../../proofs/formal/ImpactRelax.lean) starting at one and bounded in magnitude by one and the [signed entries](../../proofs/formal/ImpactCylinderRimRatios.lean) are

$$
 (X,Y,Z)=D\left(1,\frac{e^{-2T}-\beta^{2n}}{1-e^{-2T}},\frac{\beta^{2n}-s^2}{1-e^{-2T}}\right).
$$

The stated terminal restriction is $\beta^n\le\lvert s\rvert\le1$. In particular, the spatial entry here equals the drag, whereas the port entry is a negative layer correction. For the port model above, [`joint`](../../proofs/formal/ImpactPortPrice.lean) proves this same optimum and threshold if $B-c(h)+2/(7m^2n)\le1$. This holds for $h\le1$ by [`safe_unit`](../../proofs/formal/ImpactPortGain.lean) and makes the map from five heats to eight entries an [isometry in the maximum norm](../../proofs/formal/ImpactPortDistance.lean). The single-window replacement below removes this step restriction for ordinary capped measurements. The amplitude-informed comparison in `joint` also changes the observation class to `View`.

**An explicit coarse-step result at $p=3$.** For the port model, the broad template controls $D+F/4-S/28$ as well as the five heats. The additional row has absolute sum $595786628/(3\cdot123044589)<5/3$ after normalization by $p$, by [`combined_exact`](../../proofs/formal/ImpactOpticsBroad.lean). [`propagate`](../../proofs/formal/ImpactOpticsCorners.lean) uses this extra constraint at the corner of the time coefficients. Consequently [`all_broad`](../../proofs/formal/ImpactOpticsBroad.lean), combined with [`calibrated`](../../proofs/formal/ImpactLensExactPhysical.lean) and [`matched_full`](../../proofs/formal/ImpactDesignPhysical.lean), controls all eight entries on **every** grid by $5\epsilon/3$. Compare [`lower_all_steps`](../../proofs/formal/ImpactPortPrice.lean) for the matching lower bound under the small-noise and interior hypotheses, and [`thermal_bound`](../../proofs/formal/ImpactSurveyScans.lean) for the application to admissible survey inputs.

For the normalized path model with general admissible terminal amplitude $s$, let $G$ be the maximum of one and the magnitudes of the time and solve gains, as in [`penalty`](../../proofs/formal/ImpactLensExactWeight.lean). In [`finite_all_paths`](../../proofs/formal/ImpactLensExactPhase.lean), the drag factor becomes $2G/(p C_*)$ and finite attainment requires $(p+2)/G-2>p_*$ as well as five queries. [`common_iff`](../../proofs/formal/ImpactLensExactCommon.lean) gives the corresponding common design condition with [the worst path penalty](../../proofs/formal/ImpactLensExactHorizon.lean) $\max(1,1/((1+T)^2(1-e^{-2T})))$ for the template sequence. The distinction is material. [`broad_failure`](../../proofs/formal/ImpactLensExact.lean) shows a path at $T=7/20$ on which the broad layout at $p=3$ cannot deliver $5\epsilon/3$ for the normalized target. The separately constructed shared design does so.

### Why the threshold is strict

1. The two constant widths recover the shock component with row cost $1+2/p$. The shock and slip direction $(1+2/p,0,0,0,-2/p)$ gives responses of magnitude at most one for every admissible width. Small opposite perturbations force that cost.
2. On a layer $[u,w]$ the cut point $d$ satisfies $2d^3=u^3+w^3$. Equivalently it bisects the measure $y^2\,dy$. Thus $\operatorname{sign}(d-y)$ annihilates the quadratic moment, and the residual $1/2-y^2/(2d^2)$ changes sign there. This is also the elementary $L^1$ approximation of the constant $1/2$ by a multiple of $y^2$. The zero signed moment certifies optimality by the inequality $\int \lvert f\rvert\ge\int\operatorname{sign}(d-y)f$. The cube roots alone are a consequence of this median calculation.
3. Set $a_1=-1/(6d_1^2)$ and $a_2=-7/(6d_2^2)$. The [drag direction](../../proofs/formal/ImpactCylinderRimFloor.lean) is $(-(1+p/2)(1+a_1+a_2),1,a_1,a_2,0)$. Pairing it with the window gives the integral on each layer of $g-(1+p/2)$ times the corresponding residual, summed over both layers. The two residuals have absolute integrals $d_1-1/2$ and $d_2-3/2$. This bounds the absolute response by $pC_*/2$. [Equality on either layer](../../proofs/formal/ImpactCylinderRimStrict.lean) would require switching between the two extremal widths at an interior cut, inconsistent with continuity. Every permitted window therefore has [a strict gap](../../proofs/formal/ImpactCylinderRimSlack.lean). The maximum over the finitely many windows along a fixed answer path still has a strict gap. [`adaptive_gap`](../../proofs/formal/ImpactCylinderRimGap.lean) exploits that slack to produce a larger ambiguity. At $p=p_*$ the two lower bounds tie, and this obstruction still applies.
4. The supremum is approachable because no common slope bound is imposed. [Smoothed cuts](../../proofs/formal/ImpactCylinderRimAsymptotic.lean) converge to ideal rows. [`limitSignal`](../../proofs/formal/ImpactCylinderRimEnvelope.lean) uses a countable sequence and componentwise limit superiors, which preserve the absolute noise bound even if the noise has no limit. This is a mathematical attainment result for unrestricted data. It does not specify a finite stopping rule for taking a limit superior.
5. Above threshold the shock bound dominates strictly, leaving room to use finite-width ramps. [Clamped cubic ramps](../../proofs/formal/ImpactLensExactRamp.lean) give explicit [layouts](../../proofs/formal/ImpactLensExactShape.lean). The [broad and fine rational templates](../../proofs/formal/ImpactLensExactExamples.lean) achieve factors $5/3$ at $p=3$ and $9/5$ at $p=5/2$, respectively, for recovery of the five heats. Their respective triples of ramp width and two cut centers are $(1/10,3/4,33/20)$ and $(1/2000,1587/2000,1651/1000)$. Both factors transfer under the port isometry condition. The [rational test](../../proofs/formal/ImpactLensExactThreshold.lean) and [search](../../proofs/formal/ImpactLensExactDesign.lean) select the first successful member of a specified template sequence. This index does not minimize manufacturing cost over all possible shapes.

### Removing the step restriction for general apertures

Let $J_c$ rise from zero to one on $[c-\Delta/2,c+\Delta/2]$ by the clamped cubic, and put $l=1-\Delta/2$, $u=1+\Delta/2$. For centers $a',b'$, take $g=1+pM$ for each of the five original [masks](../../proofs/formal/ImpactLensExactShape.lean) $M$ in order.

$$
 0,\quad 1,\quad 1-J_{a'}+J_u-J_{b'},\quad J_{a'}-J_l+J_{b'},\quad 1-J_l .
$$

A single window change gives a common family for all target grids. Keep the first four rows of a [dyadic template](../../proofs/formal/ImpactLensExactBisection.lean). For ramp width $\Delta=2^{-k}\le 1/16$, replace the fifth window by [the third mask of a second template](../../proofs/formal/ImpactOpticsDevice.lean) with the same ramp width and centers $1-3\Delta/2,9/8$. In the limit the mask covers the lower layer and the first eighth of the upper layer. Its extra weights on $(D,F,S)$ before multiplying by $p$ are $9/16,1,31/512$. Its extra slip weight remains zero.

Write the original inverse as $M/p$. If $q^\top$ gives the new reading in terms of the old five and $e$ is the last unit vector, the new numerator is

$$
 M+(Me)(e^\top-q^\top)/(q^\top e).
$$

This is the [row update](../../proofs/formal/ImpactOpticsExchange.lean) for a single replacement, a classical operation discussed by [Hager, Eq. (2) and p.223 (O23)](https://web.tecnico.ulisboa.pt/~mcasquilho/acad/or/ftp/1989SIAM_Hager.pdf#page=3). The model-specific issue is controlling six row sums with five observations. The [limiting pivot](../../proofs/formal/ImpactOpticsLimit.lean) is $481/512$. For the limiting numerator at formal parameter zero, multiplication by $C_*$ gives a matrix affine in $C_*$. [`guard_normalized`](../../proofs/formal/ImpactOpticsEndpoints.lean) bounds the five rows and the combination for $D+F/4-S/28$ by 2 using the endpoints $0,9/20$ and convexity. Only the shock row changes with $p$ in the numerator. Division is performed only for $p>0$.

For any $K>2/C_*$, [`eventually_safe`](../../proofs/formal/ImpactOpticsApproach.lean) and [`eventually_fits`](../../proofs/formal/ImpactOpticsDevice.lean) give legal finite designs for all sufficiently large $k$. Their [amplification bound](../../proofs/formal/ImpactOpticsBudget.lean) is $\max(p+2,K)/p$. If $p>p_*$ take $K=p+2$. Below or at the threshold, one can approach the sharp value this way. The [limit reconstruction](../../proofs/formal/ImpactOpticsSequence.lean) from a countable sequence achieves it for unrestricted data, matching the [`lower_all_steps`](../../proofs/formal/ImpactPortPrice.lean) bound. [`simultaneous_long` and `simultaneous_five`](../../proofs/formal/ImpactOpticsExperiment.lean) transfer both bounds to the physical experiment with a single set of readings for every port grid.

An independent rational calculation illustrates the resolution involved. Form each $a(g)$ using the [cubic](../../proofs/formal/ImpactCylinderRimRamp.lean) $3z^2-2z^3$ on the unit transition interval, clamped outside it. Use the two [`cutAt`](../../proofs/formal/ImpactLensExactBisection.lean) centers at depth $k$ in the first template. For the resulting observation matrix $A$, compute $p A^{-1}$ and take the maximum absolute row sum over the four non-shock rows and their extra combination for $D+F/4-S/28$. The figures below are strict rational upper bounds on this maximum, each less than $p+2$. The independent calculation was followed by [four Lean checks of the same upper bounds](../../proofs/formal/ImpactOpticsChecks.lean). These are sufficient depths. [The exact search](../../proofs/formal/ImpactOpticsSearch.lean) returns the first passing depth of the specified sequence for admissible rational input.

| Width budget $p$ | Example depth $k$ | Strict upper bound before division by $p$ |
|---|---|---|
| $3$ | 5 | $4.789$ |
| $2.5$ | 12 | $4.49942$ |
| $2.498$ | 16 | $4.49797$ |
| $2.497776577$ | 34 | $4.4977765767$ |

The last example uses a ramp only $2^{-34}$ of a layer thick. No minimal depth is asserted. The ideal count of five gives little information about manufacturing tolerance.

With **exact amplitude** and the broader `View` class, [`simultaneous_four`](../../proofs/formal/ImpactOpticsKnown.lean) attains $(1+2/p)\epsilon$ on all grids. This is minimax for every $p>0$ at sufficiently small noise by [`minimax`](../../proofs/formal/ImpactOpticsMinimax.lean). [`known_dimension`](../../proofs/formal/ImpactOpticsDimension.lean) rules out three readings for sufficiently small target error. Hence exactly four queries suffice at the optimum even with small positive noise, as in the second clause of [`phase`](../../proofs/formal/ImpactOpticsFinite.lean). This changes both the prior information and the restrictions on the windows.

### Comparing the two five-reading experiments

At $p=3$ and equal budgets $r=t$, the mixed optimum is $50t/3$, ten times the thermal optimum $5t/3$. With $r\le t/16$ the mixed design also reaches $5t/3$. The units and calibration of the two kinds of error are critical when comparing these designs.

Here is a direct algebraic check on the scope of that crossover, separate from the cited Lean statements. Suppose one enlarges the experiment to **all** capped thermal windows and all computed increments with respective error allowances $t$ and at most $r$. If $r\le t/16$, the five mixed readings still guarantee $(1+2/p)t$ for any $p>0$. The direction $t(1+2/p,0,0,0,-2/p)$ perturbs every capped thermal reading by at most $t$, also after band rescaling, and every computed increment by exactly zero. For small enough $t$ the two opposite physical alternatives therefore still force $(1+2/p)t$. This argument uses the same interior hypothesis. It leaves the optimum for the enlarged experiment at larger $r$ undecided in general.

The theorem counts scalar observations under a fixed absolute noise allowance. It does not charge area, transition slope, bandwidth, acquisition time, cancellation in computing the flux less work, or the cost of solving the underlying flow. Those costs can change a hardware design problem substantially.

## The closest mathematical comparisons

### Bounded uncertainty and optimal sampling

A finite set of rows gives a data matrix $A$. To recover the scalar $c^\top x$ from $Ax+e$ with $\lvert e_i\rvert\le d_i$, a reproducing row $w$ satisfies $A^\top w=c$ and has worst perturbation $\sum_i d_i\lvert w_i\rvert$. When all $d_i>0$, minimizing this sum is the dual of maximizing $c^\top v$ subject to $\lvert(Av)_i\rvert\le d_i$. On an unrestricted linear space the states $x_0\pm v$ then give the same noisy report $Ax_0$. On a physical family the same lower bound needs these states to be allowed, which is why [`physical_interior`](../../proofs/formal/ImpactCylinderRimPhysical.lean) and [`feasible_box`](../../proofs/formal/ImpactPortLocal.lean) matter. For maximum component error, separately chosen rows can be stacked once the observation set is fixed.

- [Ettehad and Foucart, Theorem 4 (O01)](https://arxiv.org/pdf/2004.00192v1#page=10) give the subspace reproduction principle with a dual-norm noise cost. [Foucart and Hengartner, Theorem 1 (O11)](https://arxiv.org/pdf/2406.14418v1#page=8) obtain globally optimal linear scalar recovery from several fidelity levels with symmetric convex model sets. Combining information from models or solvers of different quality is an established idea. Here the computed increments have a specified joint dependence on the same heats as the thermal integrals.
- [Plaskota and Siedlecki, §3 (O02)](https://arxiv.org/pdf/2303.16328v1#page=5) fix a zero-response path to obtain a bounded-noise lower bound. The [survey model](../../proofs/formal/ImpactCylinderRimSurvey.lean) uses a similar fixed-path argument at a physically attainable response. This reasoning does not settle arbitrary randomized strategies or nonlinear experiments.
- [Sagnol, Theorem 2.1 (O03)](https://arxiv.org/pdf/0912.5467v3#page=6) states Elfving's geometric characterization by a signed convex hull. For a finite row set, the gauge of a target in the convex hull of the signed rows equals the minimum sum of absolute reproducing coefficients. Elfving's objective is statistical variance. Translating the convex geometry to deterministic boxes does not import the statistical noise law.
- [Belforte, Bohez and Effendy, §2.2 (O04)](https://nazrul.staff.ugm.ac.id/ICPR21_nazrul-belforte_et_al.pdf#page=3) summarize the distinction between fitting a parameter vector and retaining its worst-case coordinate uncertainty with a smallest sampling set. [Tanaskovic, Fagiano and Morari, Corollary 3.1 (O05)](https://fagiano.faculty.polimi.it/docs/papers/InputDesign_Automatica_2014.pdf#page=7) characterize a minimal worst-case radius using attainable regressors of a constrained linear system. The duration needed to generate those regressors is a separate design question.
- [Belforte and Gay, Theorems 1–2 (O18)](https://skoge.folk.ntnu.no/prost/proceedings/ifac2002/data/content/00714/714.pdf#page=5) ask when a change of polynomial basis preserves an optimal schedule. Their [Hammerstein identification paper, Theorem 1 (O19)](https://iris.unito.it/bitstream/2318/120237/1/International_Journal_Control_2003.pdf#page=5) constructs a finite input sequence from optimal levels of a nonlinear block under a minimality assumption. Minimizing every parameter interval simultaneously is more demanding than minimizing the largest interval for a prescribed list of targets. A new set of coordinates can change the answer.
- [Kitamura and Fujisaki, Theorems 1–2 (O20)](https://www.jstage.jst.go.jp/article/sicetr1965/41/2/41_2_111/_pdf#page=2) study regressors divided into two groups by amplitude, with a deterministic bound under persistent excitation, including estimates of the sizes of the disturbance and parameter variation. In the mixed experiment here $t,r$ must already be justified by measurement or computation. The reconstruction supplies no such calibration.

### When can finitely many observations achieve the optimum?

[Baranowski, Proposition 1 and Theorems 1–3 (O13)](https://arxiv.org/pdf/2610.26326v1#page=4) is especially close in objective. For an observable continuous scalar-output linear time-varying system with $d$ states and delays in a compact interval, $d$ samples suffice for exact reconstruction and at most $d^2$ match the minimax radius of the whole continuous history in the maximum norm. The preprint gives a sharpness example, a sufficient condition under strict total positivity for $d$ samples to match every coordinate optimum, and a three-state family needing four samples.

To see which part follows from convexity, take a positive amplification bound $k$ and the set $A$ of permissible thermal rows. For uniform noise, a **finite linear** reconstruction of a scalar target $c^\top x$ at cost at most $k$ exists exactly when $c/k$ belongs to the convex hull of $\{\pm a\mid a\in A\}$. Indeed, the absolute coefficients divided by $k$ are the weights, and one can put any unused weight on zero by averaging opposite rows. Conversely a convex combination gives the reproducing coefficients. For finitely many targets take the union of the supports. This argument supplies neither a common support of size five nor an impossibility theorem for adaptive strategies.

The obstruction at and below $p_*$ is consistent with that theory. In finite dimensions, a compact row set has a compact signed convex hull. Here the allowable **image of smooth windows in row space** misses a supporting face. The strict inequality for every row, together with the limiting inverse at the lower bound, makes the gap visible. More explicitly, if the row set were compact then the continuous absolute response to the drag direction would have a maximum strictly below $pC_*/2$. Scaling that direction by a slightly larger factor would contradict the countable upper bound when drag dominates or ties. The smooth width class is not closed under limits that create jumps.

The five-query result above threshold concerns this specific family of rows. The compact-delay theorem has different hypotheses. The same five rows can control all coordinates at the **largest** unavoidable cost. No claim is made that each coordinate separately has the best possible margin among all designs. In the mixed experiment, the cost depends on the channel, the allowable output grids form a discrete set, and the target includes infinitely many dependent coordinates. The explicit three-run choice and the common lower-bound direction account for exact attainment in this case.

[Alberti and Santacesaria, Theorem 2 (O14)](https://arxiv.org/pdf/1906.10028v3#page=7) prove finite-measurement Lipschitz stability under approximation hypotheses. Retaining some stability constant and attaining the exact optimum are different demands.

[Filmus, Moran and Nesterova, Main Theorems 1–2 (O22)](https://arxiv.org/pdf/2605.19625v1#page=2) give another close comparison. They allow deterministic adaptive unit-direction queries with errors bounded by $\delta$ and use Euclidean reconstruction error. At fixed dimension $d\ge2$ the limiting optimum is $\sqrt{2d/(d+1)}\,\delta$. For positive noise the excess error at optimal finite budget stays positive and eventually decays doubly exponentially. This follows from their asymptotic lower bound together with monotonicity in the number of queries. Thus compactness of the query set alone does not guarantee finite attainment for other losses.

There is a useful distinction here. In the thermal problem at or below threshold, [`arbitrarily_close`](../../proofs/formal/ImpactCylinderRimPhase.lean) already gives **zero excess at the level of the infimum over five-query strategies**. Every individual finite strategy still has strictly positive excess at small positive noise. Finer window transitions can reduce the excess without increasing the sample count.

The historical search also found [Belforte, Bona and Frediani (O15)](https://doi.org/10.1109/TAC.1987.1104535), [Micchelli (O16)](https://doi.org/10.1007/978-1-4615-9552-6_2) and [Belforte and Gay (O17)](https://doi.org/10.1080/00207170210159131). Metadata and citations were verified. The details of their original proofs require further comparison, in particular before claiming novelty for a support-size or optimal-design argument.

### Sensor shapes, moments and inverse heat problems

| Reference | Related result and scope |
|---|---|
| [Maday and Mula, Lemmas 3–4 (O06)](https://arxiv.org/pdf/1512.00683v1#page=6) and [Gong et al., Proposition 3.1 (O07)](https://arxiv.org/pdf/1906.00810v1#page=10) | Generalized interpolation selects functionals determining a reduced space. Noisy data assimilation separates sensitivity to measurement errors, approximation and bias. Here the five-dimensional response space is exact for the specified family, and the optimization is for bounded scalar perturbations. |
| [Privat, Trélat and Zuazua, Theorem 1 (O08)](https://arxiv.org/pdf/1403.6445v1#page=12) | Parabolic sensor-shape optimization with randomized initial data can stabilize at a finite spectral truncation. Spectral truncation counts modes, whereas the finite budget here counts scalar observations. |
| [Privat, Trélat and Zuazua, Theorem 1 (O21)](https://verso.mat.uam.es/web/ezuazua/documentos_public/archivos/publicaciones/optimobswave.pdf#page=5) | For the one-dimensional wave problem they maximize the infimum over modes of the integral of $\sin^2(jx)$ on a set of length $q\pi$. The supremum $q\pi/2$ is attained exactly at $q=1/2$ for $0<q<1$. This is a precedent for a sharp attainment condition in sensor design. The geometry is a measurable subset, and the objective tests all Fourier modes. |
| [Lazarev and Lieb, Theorem 1.1 (O09)](https://arxiv.org/pdf/1205.5059v3#page=1) | Hobby–Rice sign changes annihilate finitely many moments. A smooth analogue uses complex phases of unit modulus. The physical windows here must stay real and positive in a prescribed range, and equality of the dual bound forces extremal widths. |
| [Huynh, Pieper and Walter, Theorem 6.1 (O10)](https://arxiv.org/pdf/2308.01055v2#page=17) | Sensor placement for sparse point sources under Gaussian noise uses an expected reconstruction loss. That design objective differs from deterministic worst-coordinate error. |
| [Hào et al., Theorem 2.1 (T01)](https://www.sciencedirect.com/science/article/pii/S0377042714000107/pdf#page=2) | Simultaneous source identification uses space and time integrals of temperature, an extra scalar normalization, compatibility assumptions and a short time horizon. These integral data include functions of time or position. Two such functions cannot be counted as two real numbers. |
| [Hiranaka, Fig. 2 (T02)](https://www.imeko.org/publications/tc10-2019/IMEKO-TC10-2019-017.pdf#page=2) and [Groz et al., Figs 7 and 9–11 (T03)](https://www.mdpi.com/2076-3417/9/24/5464) | Multiple thermal inputs are inferred through a storage model or through temperature fields with depth and noise limitations. An apparatus returning the work-corrected window integral would need its own calibration, including the work term. |
| [Binev et al., Theorem 3.1 (O12)](https://arxiv.org/pdf/2301.05540v2#page=9) | State reconstruction from incomplete information can account for numerical tolerances. Here the inverse directly targets integrated budget entries. Extending it to field reconstruction would change the unknown and error norm. |

## What a priority claim would require

There are mechanized precedents at several levels. [Boldo et al., Theorems 4.1, 5.1–5.2 and §6 (F01)](https://arxiv.org/pdf/1212.6641v3#page=19) include convergence, rounding and the C program for a one-dimensional wave equation. [M4TH (F02)](https://github.com/Alektronnik/M4TH/blob/591b26c45c4469a1192494bf092d5bf4028658e0/ConservationLaws/ConservationLaws/ShockReduction.lean#L311-L346) contains a Lean reduction of a travelling scalar jump to Rankine–Hugoniot. The [Noether (F03)](https://github.com/pmocz/noether/blob/d6966dc1896ae3275ab79eaa540943e68287d632/README.md#L45-L129) and [Lanyon advection–diffusion (F04)](https://github.com/lanyonai/AdvectionDiffusion/blob/2937d566129f45999b9faeec6b37675be81cab19/README.md#L1-L29) projects report formal work on numerical algorithms, and [NavierStokesAndEuler (F05)](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/README.md#L1-L31) concerns smooth solutions of different fluid equations. Public project descriptions and source statements were inspected, without rebuilding these external developments. A real-arithmetic theorem about a decoder cannot itself certify a floating-point implementation, input calibration or hardware.

The most specific comparison targets are the following.

1. For the matched relaxation and quadratic layers, three specified stopped increments determine all three signed differences, including a sharp uniform perturbation constant and a separate local attainability argument.
2. With two additional thermal integrals, those same increments determine five physical heats and the entire eight-term balance. The physical noise cost can grow with mesh refinement.
3. When the measurement grids are free, two fixed thermal integrals and three preselected computations attain $2t/p+\max(t,16r)$ jointly for all eight entries and every target grid. This matches even the experiment with all possible computations in the stated noise range.
4. For the five-mode co-moving width family, a sharp distinction between finite attainment and arbitrarily close approximation occurs at a computable positive aperture, including strict nonattainment at equality. Replacing one window controls the additional combination needed to retain the same radius on every port grid. With exact amplitude and the seam-only width restriction the sharp count is four.

I found no identical combination of hypotheses, conclusions and constants in the material checked. This is a limited negative search result. It does not establish priority in the underlying mathematics or in formalization. Different bases can recast the same inverse as interpolation, bounded-error regression or experiment design. Any stronger claim should first exclude those equivalents and compare the historical papers flagged above.

### How to reproduce the comparison

Search date **30 December 2026 UTC**. The [source register](priority-sources.tsv) records the edition, locator, link and verification level. Of 51 entries, 43 are papers checked at the cited sections, four are pinned public code or project records, one is an abstract, and three are historical leads checked at the metadata level. For the 21 links to arXiv PDFs, versioned downloads were checked byte for byte against the copies used for the comparison. Page and equation numbers refer to the linked copy. Where a preprint also lists a publication DOI, the published numbering may differ. Some publishers exposed indexed text or abstracts only. Claims are limited to those portions. Searches used the web, arXiv titles and full-text discovery, publisher and author copies, selected Crossref metadata and public repositories. Discovery summaries were followed to primary texts before mathematical claims were used.

A selection of the exact queries follows. These show the search vocabulary. Individual references were also traced through citations and author publication lists.

| Topic | Search | Query |
|---|---|---|
| Error splitting | Web | `Mavriplis error estimation control temporal algebraic discretization errors method adjoint unsteady AIAA` |
| Thermal multiphase estimates | Web | `"multiphase compositional flows" "thermal" di pietro poster pdf` |
| Cancellation | Web | `"a posteriori" space time iteration errors operator decomposition adjoint error representation Estep cancellation algebraic error` |
| Stopping rule | Web | `"zero-iteration" extrapolation algebraic error estimation "backward Euler" stopped solver space time error` |
| Extrapolation | Web | `generalized Richardson extrapolation error model linear systems exactness amplification condition sum absolute values of coefficients Sidi convergence pdf` |
| Numerical energy loss | Web | `"numerical dissipation" "iteration errors" kinetic energy discrete contributions algorithmic dissipation estimation iterative errors explicit formula Komen Hopman` |
| Thermal inverse problem | Web | `simultaneous estimation heat generation multiple heat sources inverse measurements optimal sensor placement source coefficients linear system time dependent` |
| Sampling history | Web | `"optimal sampling design" linear deterministic noise optimal experiment design exactly n measurements Chebyshev convex hull Micchelli Belforte` |
| Worst-case reconstruction | Web | `"minimax state reconstruction" finite samples worst-case bounded noise sharp bounds Baranowski observation` |
| Adaptive queries | arXiv full text | `infinity-norm bounded observation errors inverse problem optimal algorithms finite sampling Chebyshev projection extremal deterministic noise worst case identification multichannel robust vector-valued` |
| Multiple fidelities | arXiv full text | `multi-fidelity optimal recovery deterministic noisy observations regularization simulation model discrepancy scalar quantities interest Foucart` |
| Observation shapes | Web | `"Optimal observation of the one-dimensional wave equation" "reached" L optimal set pdf observability Privat Trelat Zuazua` |
| Proof assistants | arXiv full text | `Lean 4 formalization Euler Navier Stokes conservation law entropy solution shock weak equations finite volume energy estimate` |
| Japanese follow-up | Web | `セットメンバーシップ 最悪時 同定 実験計画 有界雑音 ミニマックス 推定 サンプリング センサ` |

This is a targeted review. It does not cover every thesis, patent, paywalled article, repository revision or language. The links above point to individual Lean modules. For verification, the [aperture roots](roots.txt) cover the window result and the conditional port transfer. The [survey roots](../survey/roots.txt) include the local inversion, the free choice of measurement grids and the coarse-step extension at $p=3$. For arbitrary apertures and all grids, include the [general minimax module](../../proofs/formal/ImpactOpticsMinimax.lean) and its dependencies. Check each relevant audit and the [research verification instructions](../../README.md) before attributing a declaration to a particular audit.
