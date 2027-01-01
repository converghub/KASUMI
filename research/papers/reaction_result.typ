#import "style.typ": *
#show: paper.with(
  id: "Fluid and solid mechanics",
  title: "How solid stiffness affects the water",
  short: "Acceleration, heat and moving shock traces",
  date: "1 January 2027",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let verified(..names) = block(above:8pt,below:6pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(names.pos().join("  /  "))
])
#set text(size:12.65pt)
#set par(leading:9.5pt,spacing:11pt)
#show math.equation: set text(size:12.2pt)

#label[1   /   A controlled change of one material property]
#v(3pt)
A sphere straddles the waterline. A vortex turns in the gas. A compressed gas stream pushes on the right boundary. At time one, save the positions, velocities and heat. Start the next step twice from these data. What changes if the sphere loses its shear elasticity?

#image("../records/reaction_result/section.pdf",width:100%)
#caption[Figure 1.][Reference cells at time 1.5. Arrows show in-plane cell velocities with length proportional to the square root of speed. The green segments use the vertical displacement of shared water faces. The two histories use zero baselines and separate scales. Each number gives a peak over time.]

#lead[Scope.][A compressed solid can produce different water levels from identical data. In layered flow, heat speeds up shear relaxation. Pressure work reduces shock vorticity and reverses the surface ordering. The tank is a separate grid study.]

The two grid interventions isolate different terms. One removes the shear modulus and the other removes only the off-diagonal elastic rows. The grid comparison subtracts residual-based error allowances for both solves. Its strongest limitation is visible in the data. As the one-step observation time shrinks by a factor of eight, the maximum difference in inlet pressure jumps drops by nearly nine orders of magnitude. A spatially implicit solve alone cannot establish a propagation speed.

#verified("instantaneous", "frozen_response", "coupled_run", "port_intervention")
#mini[Research preprint. AI assisted the derivations, verification, implementation and writing. No priority claim.]

#sc(2,[The weak equation on moving material])
A compact reference body $K subset RR^3$ is the closure of its interior. Measurable material labels specify gas, liquid and solid, with solid taking precedence on overlaps. Write $d V$ for volume restricted to $K$, $d m$ for mass with positive piecewise constant density, and $d nu$ for rigidity times reference volume on the solid. The three labels share one placement $chi(t,X)$. Define
$ F = nabla_X chi, quad J = det F, quad
  W(F) = 1/2 norm("dev"(F^T F))^2, quad S(F) = (partial_F W) F^T. $
The norm here is Frobenius. The volumetric stored energy per reference volume is $p_0/J$. The uniform exterior pressure is $p_e = p_0/(1+c t)^6$. We use physically admissible configurations with positive Jacobian and a positive dilation factor. For a spatial vector test $f$ of class $C^1$, define the two stress projections
$ T(f) &= integral S(F) : nabla f(chi) dif nu, \
  P(f) &= integral (p_0/J - p_e J) "div" f(chi) dif V. $
Each integrand must be integrable. Under joint continuity of position, velocity and acceleration and the two material derivative identities on a common time neighbourhood, the weak momentum equation at that time is equivalent to
$ integral a(X) dot f(chi(X)) dif m(X) = P(f) - T(f). $
Indeed, differentiating the tested momentum produces the same transport term as the weak equation. Their difference isolates acceleration. For $f(y)=y$ homogeneity gives $T(f)=4 integral W dif nu$.

== An observable that removes pressure
Suppose $F = I + s e_1 ⊗ e_2$ on the shear measure, with $s=g'(chi_2)$ and $g$ continuously differentiable. Test with $f(y) = g(y_2)e_1$. Its divergence vanishes. Then
$ integral a_1 g(chi_2) dif m = - integral (2s^2 + 4s^4/3) dif nu. $
Squaring the right side gives a lower bound on the product of $integral g(chi_2)^2 dif m$ and $integral |a|^2 dif m$. A nonzero shear on positive shear measure forces a nonzero acceleration. This conclusion holds for every motion satisfying the stated hypotheses.

#verified("momentum_iff", "acceleration_moment", "simple_shear_response")
#verified("shear_forces_acceleration", "shear_acceleration_bound", "local_acceleration")

#sc(3,[When does an acceleration field exist?])
At one time fix a continuous placement and write $rho = chi_∗ m$ for the current mass measure. The Hilbert space $H = L^2(rho, RR^3)$ uses the Euclidean inner product. Denote the class of a test by $psi_f$ and its net applied work by $L_f=P(f)-T(f)$.

#lead[Theorem 1.][For finite stress projections in the integrability sense of Section 2 and $C ≥ 0$, there is a unique spatial acceleration $A in H$ satisfying $norm(A) ≤ C$ and $⟨A, psi_f⟩ = L_f$ for every test if and only if every finite set of coefficients satisfies
$ abs(sum_f u_f L_f) ≤ C norm(sum_f u_f psi_f). $
Equivalently, every finite set of tests has a simultaneous fit of norm at most the same $C$. The fit may vary with the set.]

#proof[The inequality makes work a well-defined bounded linear functional on the probe span. A vanishing combination must have vanishing work. Extend the functional, apply Riesz representation and project to the closed span. To prove uniqueness in all of $H$, pair the difference of two solutions with each constant vector times any smooth compactly supported scalar test. Local integrability and separation by these tests imply equality of each component almost everywhere. Conversely, Cauchy–Schwarz applied to the fit on the support of the coefficients gives the inequality.]

If $chi$ is injective on $K$, the image of $K$ is a closed embedded copy of the labels. A continuous material acceleration extends to spatial coordinates by Tietze extension. Uniqueness for two such lifts pulls back to almost-everywhere equality. Full mass support and continuity give equality at *every* material point, including the boundary.

== What finite data can certify
For $d = sum_f u_f psi_f$ and a valid uniform $C$, polarization gives
$ norm(A-d)^2 ≤ C^2+norm(d)^2-2 sum_f u_f L_f. $
Finding $C$ for all tests is essential. The finite grid experiment does not supply this continuum constant.

#verified("representation", "field_unique", "instantaneous", "finite_criterion")
#verified("spatial_lift", "material_unique", "acceleration_enclosure", "force_obstruction")

#sc(4,[Where can changing stiffness act immediately?])
At a fixed configuration multiply the shear measure by $r ≥ 0$. This changes only the rigidity in the original body. The mass measure, pressure term and test space stay fixed. Suppose that two different values $r$ and $s$ admit spatial responses $A_r$ and $A_s$.

#lead[Theorem 2.][Assume the base stresses have integrable projections. All nonnegative multipliers $q$ admit a unique response given by
$ A_q = A_r + (q-r)/(s-r) (A_s-A_r). $
If stored shear energy is positive, $A_r ≠ A_s$. Yet on every open set carrying no transported shear measure these accelerations coincide almost everywhere with respect to current mass.]

#proof[Subtract the two moment equations. The difference obeys
$ ⟨A_r-A_s, psi_f⟩ = (s-r) T(f). $
Substitution gives the claimed line, and Theorem 1's separation argument gives uniqueness. With the identity probe the norm inequality reads
$ 4 abs(s-r) integral W dif nu ≤ norm(A_r-A_s) norm(psi_"id"). $
For a compactly supported smooth test inside a shear-free open set, its gradient vanishes on almost every transported shear label. The right side of the moment difference vanishes. Applying local separation component by component proves equality there.]

== What this tells us about the water
The theorem separates an instantaneous change in the elastic force from changes in pressure and geometry over time. A material interface may carry a singular force that prevents the boundedness in Theorem 1. The locality statement gives no boundary traction law. In particular it cannot justify changing the pressure everywhere instantaneously when stiffness changes.

A single admissible multiplier alone does not allow interpolation. Existence for any two distinct values is a hypothesis. No global evolution, persistence of the test bound or avoidance of self-contact follows.

#verified("scale_shear", "changed_stress", "response_difference", "modulus_line")
#verified("modulus_norm", "shear_changes_response", "outside_solid", "frozen_response")

#sc(5,[An accelerating solid does work on a fluid])
For an exact time-dependent check we use a separate, plane-parallel Kelvin–Voigt model. Below $y=0$ take a prestrained solid of density 1, shear modulus 2 and viscosity 1. Above the plane two interpenetrating viscous phases each have density and viscosity $1/2$. The only velocity component is along $x$. With $E=exp(-t)$, set
$ v_s &= E exp(y), quad epsilon = -v_s, quad tau_s = 2 epsilon + partial_y v_s, \
  v_± &= E (1/2 cos y - sin y ± 1/4), quad tau_± = 1/2 partial_y v_±. $
For each phase the particle map is $(X-v(t,Y),Y,Z)$. It has Jacobian one and time derivative $(v,0,0)$. Its inverse adds $v$ back. Every material set has its boundary transported by this homeomorphism. Horizontal planes are fixed as sets. Tangential velocities can differ across the contact.

== Momentum and traction
The elastic and viscous contributions to $partial_y tau_s$ are $-2v_s$ and $v_s$. Their sum gives the actual acceleration $partial_t v_s = -v_s$. The fluid equations read
$ 1/2 partial_t v_± = partial_y tau_± + (v_∓ - v_±)/4. $
At the interface $tau_s = tau_+ + tau_-$, where the fluid tractions are $2(v_+-v_s)$ and $(2/3)(v_- - v_s)$. Both fluid velocities accelerate and their shear gradients at the contact equal $-E$.

#lead[Exact transfer per unit area.][The solid delivers $E^2$. The two fluid phases receive $E^2/2$ in mechanical work. Slip converts the remaining $E^2/2$ to heat. In the bulk, viscous heating is $(partial_y v_s)^2$ below and $sum_± (partial_y v_±)^2/2$ above. Drag adds $E^2/16$.]

Integrating the four production terms in time gives local thermal energies. Their time derivatives close the bulk and surface balances. The construction has no normal free-surface motion and no shock. The oscillatory upper half-space has no finite total-energy claim.

#verified("particle_rates", "solid_map", "transported", "horizontal", "active_elasticity")
#verified("momentum_s", "momentum_1", "momentum_2", "slip_law", "interface_power")
#verified("fluid_response", "transfer", "total_balance")

#sc(6,[The moving receiver sets the shock strength])
For the finite model, choose an inward coordinate at each inlet. The reservoir has unit density, sound speed one, pressure $1/2$ and ideal-gas exponent two. Its velocity is $(U,b,d)$. The receiver's inward speed $z$ is part of the solution. For $r=max(U-z,0)$ put
$ M = (3r + sqrt(9r^2+16))/4, quad p_J = M r, quad D=U-M. $
When $r>0$, a front of speed $D$ has upstream relative Mach number $M>1$. The downstream trace is
$ rho_2 = (3M^2)/(M^2+2), quad p_2 = 1/2+p_J, quad v_2 = (z,b,d). $
These states satisfy conservation of mass, the three momentum components and energy, with strict entropy production. Within the specified admissibility class, conservation and the prescribed downstream normal speed determine the trace and front speed uniquely. The identity $2M^2=3r M+2$ is useful in all of these checks.

== Heating and compression
Write $H$ for irreversible shock heat and $R$ for the reversible part of the jump in internal-energy flux per area. For this gas,
$ H = (p_J r (M^2-1))/(2(M^2+2)), quad R = M/2 (rho_2 - 1), \
  P_"in" = p_J z + r/2 (1+p_J) = p_J z + R + H. $
This accounting combines the work of the pressure jump on the receiver and the change of internal-energy flux at the trace. Only $H$ enters the irreversible heating channels. When $U≤z$, the closure assigns zero pressure jump and zero fluxes. We have made no expansion-wave model on this branch.

#lead[Location matters.][The inlet law is local. The grid interior evolves reference-volume strains and face velocities. It does not track a shock surface inside the tank. Tangential speeds cancel from the jumps, while the initial vortex can influence the inlet through the solved velocities. In the tank, $z = -w_x$ and the pressure jump applies an inward force through the transpose of that same row.]

The formulas have no upper Mach cutoff for compression. The piecewise inlet, bulk linearization and finite precision each limit the physical interpretation of a run.

#verified("piston_rh", "piston_admissible", "piston_unique", "piston_entropy")
#verified("piston_heat", "piston_power", "inlet_trace", "inlet_split", "active_port")

#sc(7,[One solve for all the face velocities])
Let $B$ be any finite real matrix. The unknown face displacements and velocities are $x,v$. For step size $h>0$ solve for a midpoint $w$, then set $x'=x+h w$ and $v'=2w-v$. Each row sees $s=(B x)_j$, $z=(B w)_j$ and $t=s+h z$. With nonnegative row coefficients $k,q,d,A$ define
$ W(s) &= k s^2/2 + q s^4/4, \
  T(s,t) &= k(s+t)/2 + q(s+t)(s^2+t^2)/4, \
  f_j &= T(s,t) + d z - A p_J (U-z). $
Here $p_J$ is the pressure function of signed relative speed in Section 6. The product $T(s,t)(t-s)$ is exactly $W(t)-W(s)$. For a solid edge with $k=mu n^2$ and $q=2 mu n^4/3$, the energy is $mu/2$ times the simple-shear energy of Section 2 at strain $n s$. This is a rowwise match. The general three-dimensional deformation energy is different.

#lead[Theorem 3.][For every positive step, every starting state and every finite incidence matrix, with $m_i ≥ m_∗ > 0$, the residual
$ F(w) = 2 "diag"(m)(w-v) + h B^T f $
has one and only one zero. No restriction on step size relative to stiffness enters the theorem.]

#proof[The secant stress is nondecreasing in the second argument, damping is passive, and the load decreases with receiver speed. Transposing the incidence matrix preserves the work pairing. Thus
$ (F(w)-F(y)) dot (w-y) ≥ 2 m_∗ norm(w-y)^2. $
Integrate each scalar force from zero to its row speed. Add $h$ times the sum of these integrals to $sum_i m_i (w_i-v_i)^2$. The directional derivative of this continuous action is the residual pairing. On a sufficiently large sphere the radial derivative is positive. A minimum on the closed ball is therefore interior, giving a root. Strong monotonicity gives uniqueness.]

The implementation uses damped Newton steps with preconditioned conjugate gradients. It checks the accepted vector afterwards. The existence proof gives no iteration count for that algorithm.

#verified("secant_work", "shear_exact", "action_line", "strong", "root_of_action", "well_posed")

#sc(8,[Heat feeds back into the same motion])
Every row belongs to one of four dissipative channels. Its production is $d_j z_j^2$. The fifth channel is $A_j H_j$ at shock inlets. Write $Q$ for the sum of all five rates. The distribution matrix $S$ has nonnegative entries and column sums one. With unit heat capacity, use
$ theta'_c = theta_c + h sum_j S_(c j) (d_j z_j^2 + A_j H_j), \
  d_j = d_j^0 (1 + beta sum_c S_(c j) max(theta_c,0)). $
Here $beta ≥ 0$. Temperature denotes a nondimensional accumulated internal energy. The damping uses the start of the step. This one-step lag is part of the model. Positive heating can increase damping on another row sharing a cell. If the affected row has nonzero speed in the colder solve, increased damping can change the motion even at fixed $x,v$.

== A signed balance for an arbitrary trial
Let $K$ be kinetic plus stored energy, $E=K+sum_c theta_c$ and use area-weighted sums over the inlets. The secant identity gives
$ K' - K + h(Q + sum_j A_j R_j)
   = h sum_j A_j P_("in",j) + F(w) dot w. $
The last term is signed numerical work. It may cool or heat the computation. Reversible compression stays outside $Q$. For an exact orbit the temperature update absorbs $h Q$ in $E$ and the residual vanishes.

#lead[Theorem 4.][The temperature-coupled orbit exists uniquely at every integer step. Its cell energies never decrease. With $u_j=max(U_j,0)$ the total satisfies
$ E_N ≤ E_0 + N h sum_j A_j u_j p_J (2u_j). $]

The key inequality is $H(r) ≤ p_J (r) r/2$ for positive compression. Pressure work offsets even a large heat flux when the receiver moves outward. On a recorded orbit add the accumulated residual work and the signed mismatch of the recorded cell heat increments with $h Q$. The bound permits rounded temperatures in the damping law.

#verified("port_balance", "net_inlet_limit", "trajectory", "growth", "warming")
#verified("computed_growth", "recorded_balance", "shared_feedback", "changed_motion")

#sc(9,[Measuring a change from one common state])
The tank has dimensions $2 times 1 times 1$, with $n=12$ cells per unit. A sphere of diameter 0.46 at $(1.29,0.44,0.50)$ crosses a waterline at 0.50. Cell centers determine material membership. The assembled problem has 3,456 cells, 88 solid cells, 262 gas-water faces, 72 inlets, 9,720 velocity components and 23,181 rows. An initial discrete curl in the gas has zero grid divergence. The nominal incident Mach number is 1.08. Solved inlet Mach numbers range approximately from 1.027 to 1.055.

== Two interventions
At $t=1$, after 24 steps, use the same recorded displacement, velocity and sampled heat for all trials.

+ *Remove the shear modulus.* Set $mu$ from 6 to 0, holding the volumetric row coefficient $lambda=48$ fixed. The normal springs $2mu$ also vanish. The effective bulk modulus under isotropic strain changes from 52 to 48.
+ *Remove only off-diagonal elastic rows.* Retain every normal and volumetric term. This isolates edge elasticity in the chosen grid axes. It is an anisotropic comparison.

Both trials retain mass, viscosity, slip, drag, gravity, inlet law and stored heat. Initial elastic energy changes. The pressure jump is measured at the midpoint. Velocities, curl and surface displacement refer to the endpoint.

== A certificate independent of the iteration history
For any candidate $w$ with $norm(F(w)) ≤ 2 m_∗ e$, the exact midpoint $w^*$ has $norm(w-w^*) ≤ e$. A row error is at most $e sum_i abs(B_(j i))$. Monotonicity bounds pressure and shock heating at the interval endpoints. Squaring a speed interval uses zero as its minimum if the interval crosses zero.

For trials $w,y$ with radii $e,d$, each exact midpoint difference is at least
$ delta_i = max(0,abs(w_i-y_i)-e-d). $
Endpoint displacement and velocity differences are bounded below by $h delta_i$ and $2 delta_i$. On two compressing traces the pressure difference is at least the inlet midpoint speed difference.

#verified("norm_bound", "certified", "enclosed", "row_bracket", "intervention", "pressure_gap")

#sc(10,[Five channels in a single tank run])
#image("../records/reaction_result/heats.pdf",width:100%)
#caption[Figure 2.][Cumulative heating through time 1.5, integrated through the depth of the tank. Each panel uses a logarithmic scale relative to its own maximum. Zero is white. At lower right the velocity bound applies to one midpoint solve restarted at the recorded state.]

#table(columns:(1.4fr,1fr,1fr),align:(left,right,right),
  [Channel],[Cumulative amount],[Rate difference bound],
  [Shock irreversibility],[$2.63709 times 10^(-5)$],[$1.555 times 10^(-13)$],
  [Gas-water drag],[$7.45177 times 10^(-5)$],[$9.530 times 10^(-9)$],
  [Fluid viscosity],[$1.12357 times 10^(-4)$],[$7.046 times 10^(-8)$],
  [Solid viscosity],[$5.11756 times 10^(-7)$],[$1.614 times 10^(-7)$],
  [Solid slip],[$1.10616 times 10^(-5)$],[$8.587 times 10^(-7)$],
)
#caption[Table 1.][Middle column gives rounded production in the original 36 steps. Right column gives conservative absolute differences of the two exact grid rates, integrated over the tank, with only off-diagonal elasticity removed for one step of length $1/24$ from time one. These columns have different units.]

For the full run the largest certified local midpoint error is below $4.37 times 10^(-10)$. Total recorded energy ends near 0.002129 with upper bound 0.018522. The accumulated signed residual work is about $6.62 times 10^(-15)$ and the net heat update defect is about $5.74 times 10^(-21)$. Neither quantity controls all accumulated field errors.

The computed water displacement peaks at 0.02028. Halving the time step from the initial state changes the final surface field by up to $4.10 times 10^(-5)$, a diagnostic of time sensitivity. The reference grid keeps its connectivity throughout.

#sc(11,[Duration of the observed response])
#lead[Resolved in the discrete model.][With only edge elasticity removed, $h=1/24$ gives differences exceeding $1.557 times 10^(-6)$ in one waterline displacement, $3.433 times 10^(-4)$ in one water velocity and $3.153 times 10^(-4)$ in a gas curl component. At gas vertex $(19,9,6)$, both velocity-gradient discriminants are negative and their intervals are separated by more than $9.802 times 10^(-7)$.]

#table(columns:(.75fr,1fr,1fr,1fr),align:(left,right,right,right),
  [Duration],[Remove $mu$],[Edges only],[Surface, edges only],
  [$1/24$],[$1.51148 times 10^(-8)$],[$1.27683 times 10^(-9)$],[$1.5579 times 10^(-6)$],
  [$1/48$],[$4.13849 times 10^(-11)$],[$4.78237 times 10^(-12)$],[$3.4261 times 10^(-7)$],
  [$1/96$],[$3.02157 times 10^(-14)$],[$4.68872 times 10^(-15)$],[$3.3264 times 10^(-8)$],
  [$1/192$],[$1.79806 times 10^(-17)$],[$2.01053 times 10^(-18)$],[$2.0000 times 10^(-9)$],
)
#caption[Table 2.][Maximum absolute change of inlet pressure jump at the step midpoint, rounded from intervals, and a lower bound on endpoint surface displacement change. Every row starts at time one. End times and midpoint times differ. This is not a fixed-time convergence study.]

The production run stores velocities on a $2^(-40)$ lattice. At that precision the three shorter steps give zero lower bounds for the inlet pressure contrast. We reevaluate the residual with integer arithmetic, solve for small corrections by conjugate gradients, then check both candidates on a $2^(-96)$ lattice. The state and physically sampled coefficients stay fixed. The final check uses integer square-root bounds and outward-rounded rational intervals. All five rate differences are positive in magnitude at every tested duration for both interventions.

== Verification boundary
Lean 4.19.0 replayed 240 modules with 1680 named source theorems, including 1297 in this study. Python generates and checks the numerical instances separately. The result depends on the assembly and integer implementation. The measured effects are in nondimensional units and can be far smaller than physical modelling errors. No theorem here establishes a discrete-to-continuum error bound for the moving three-phase problem.

#tight[
#ref(1)[D. Breit, M. Kampschulte and S. Schwarzacher. #link("https://arxiv.org/abs/2108.03042")[Compressible fluids interacting with 3D visco-elastic bulk solids]. Existence of weak solutions up to collision for a different fluid and solid system.]
#ref(2)[R. A. Norton and G. R. W. Quispel. #link("https://arxiv.org/abs/1301.4717")[Discrete gradient methods for preserving a first integral of an ordinary differential equation]. Background for the secant identity.]
#ref(3)[G. Lin, C. H. Su and G. E. Karniadakis. #link("https://www.cfm.brown.edu/faculty/gk/pnas_piston.pdf")[The stochastic piston problem]. Background on a moving piston and the distinction between local jumps and wave trajectories.]
]

#sc(12,[What a smooth start requires])
We return to the continuum law of Section 2. The body starts at $chi(0,X)=X$ with velocity $u in C^1$. A *smooth start* means that the placement on the body agrees over some positive initial interval with a jointly $C^2$ extension. All initial values are prescribed only on the material. The mass and momentum balances and energy inequality hold on $[0,T]$ with $T>0$. The argument allows any constant energy allowance. No particle trajectory is prescribed.

#lead[Theorem 5.][Let $p in K$ and $H in C^2(RR^3)$ satisfy $H(p)=0$. Write $n=nabla H(p)$ and $A=nabla u(p)$. Under the patch conditions below, every smooth start satisfies
$ w dot S'_0 n=0 quad "for every" w dot n=0, quad S'_0=2 "dev"(A + A^T). $
Thus the initial stress rate can exert no tangential force on this patch.]

== The geometry tested at a point
Near $p$, $H ≤ 0$ almost everywhere for the shear measure. For each $r>0$ there is a $gamma_r>0$ such that, for all sufficiently small $delta>0$,
$ nu(B_r (p) ∩ {-delta/2 ≤ H ≤ 0}) ≥ gamma_r delta. $
A separate bound $m({abs(H)≤5delta}) ≤ C delta$ holds for $0<delta≤1$ on the entire body. These are hypotheses on reference layers. The interface can curve, and the rest of the solid can have different geometry. The criterion has content when $n ≠ 0$. We use the maximum norm for label balls and the Euclidean product in the stress test.

== Why an acceleration at time zero is insufficient
Initially $F=I$, $J=1$, $S=0$ and the compression and exterior loads agree. The acceleration equation therefore gives $a(0,X)=0$ throughout the body by Section 3. Differentiating $S$ in time and commuting the time and label derivatives gives $S'_0$. The first nonzero term in stress can fail the momentum equation immediately. The next page proves this directly from spatial tests. We require the extension only on a short interval starting at time zero. Later shocks or loss of regularity cannot repair an obstruction already present at the start.

The transfer to a smooth extension uses equality of tested momenta on the interval. Their derivatives agree even at its endpoints. Equality of placements gives equality of gradients almost everywhere by the label return argument. Continuity recovers the initial velocity gradient on the closed body.

#verified("initial_momentum_iff", "tensor_rate", "launch_of_balance", "balance_condition")

#sc(13,[Thin layers and small changes of initial data])
For $w dot n=0$, $n≠0$, extend $w$ to a field $v$ tangent to every level. For fixed $l$ with $D H(p) l=1$, take
$ v(y) = (D H(y) l)w - (D H(y) w)l. $
Multiply it by a smooth cutoff supported within distance $3r$ of $p$ and equal to one within $2r$. Denote this localized field by $b$. Use the spatial test
$ f(y) = g_delta (H(y)) b(y), quad
  g_delta (s) = delta max(9-(s/delta-1)^2,0)^2. $

The term differentiating $g_delta$ contributes no pressure since $D H b=0$. Its slope is nonnegative below $delta/2$ and at least one on $[-delta,delta/2]$. Also $abs(g_delta) ≤ 81delta$ and it vanishes outside $[-2delta,4delta]$.

Set $delta=D t$ with $D>0$ large enough that $abs(H(chi)-H(X))≤delta/2$ uniformly. If the tested stress rate is positive at $p$, the time mean value theorem gives $S(F) : (v(chi) ⊗ nabla H(chi)) ≥ k t$ locally for some $k>0$. Here the current test matrix is held fixed during differentiation. For small $t$ the derivative term has nonnegative sign on the solid and contributes at least $gamma_r delta k t$ in the core. All other terms contain $g_delta$. Their coefficients tend to zero uniformly by compactness, initial stress balance and zero acceleration. If their magnitudes are below $e$, momentum forces
$ gamma_r delta k t ≤ 81(2+mu) C e delta^2, $
where $mu$ is the rigidity. Taking $e$ sufficiently small contradicts this bound. Reversing $w$ rules out a negative rate.

#lead[Theorem 6.][Given any finite set of velocity sensors and any $C^1$ velocity, arbitrarily small changes in values and derivatives on $K$ can exclude every smooth start. The changes preserve every sensor reading and the velocity on the entire level $H=0$.]

Choose a smooth cutoff $phi$ equal to one near $p$, with support missing every sensor except possibly $p$. Add $a phi H w$ with nonzero tangent $w$. At $p$ this changes the tested stress rate by $2a abs(w)^2 abs(n)^2$. At most one coefficient cancels the mismatch. Compactness bounds the change in velocity and derivative uniformly for small $a$. The exclusion holds for all load rates $c$.

For example, start with the uniform translation of Section 15. There are two $C^2$ fields with identical point values on the grid and on the interface. One gives a motion. The other rules out a smooth start. A finite set of velocity readings alone cannot certify such existence. Additional derivative information can rule it out, as shown next.

#tight[
#head[Grid check.] For $ℓ=1/N$ take $u_x (y)=ℓ y max(0,1-(y/ℓ)^2)^3$ with other components zero. This $C^2$ field vanishes on all planes $y=k ℓ$ for integer $k$, yet $partial_y u_x (0)=ℓ$. The variation of this derivative from its base value is bounded by $9y$ for $0≤y≤ℓ$. With exact readings, the next test is inconclusive at spacing $ℓ$ and excludes a smooth start at $ℓ/16$ for $N=2,8,32,128$. These are rational regression examples. Each grid uses its own field.
]

#verified("extend_tangent", "layer_estimate", "flux_positive", "cut_lower")
#verified("keep_readings", "unstable_start", "finite_samples")

#sc(14,[What four velocity readings determine])
Take $K=[-1,1]^3$ with solid below and including $y=0$, water above it through $y=1/2$, and gas above the water. Their volumes are $4,2,2$. The densities are $2,2,1$, with unit pressure scale and rigidity. At every point of the solid top and bottom the layer conditions hold, including at the edges. Use $H=y$ or $H=-1-y$ respectively. Both give the necessary condition
$ s = partial_y u_x (p) + partial_x u_y (p) = 0. $
The bottom is under the exterior pressure. There is no clamping or imposed tangential load.

#lead[Theorem 7.][Measure $u_x$ at $p$ and $p+h e_y$, and $u_y$ at $p$ and $p+h e_x$. Each reading has independent error of magnitude at most $epsilon ≥ 0$. Let $D$ be the sum of the two forward differences. Along each segment the derivative differs from its base value by at most $K_x r$ or $K_y r$ at distance $r$, with $K_x,K_y ≥ 0$. For $h>0$, the set of possible $s$ over all such $C^1$ fields is exactly
$ [(D-R)/h, (D+R)/h], quad R = 4epsilon + (K_x+K_y) h^2/2. $]

For necessity, a one-dimensional derivative estimate costs $K_i h^2/2$ on each segment. For sufficiency, take $z in [-1,1]$. For each pair of readings $a,b$, choose the component profile in its own transverse coordinate
$ a+z epsilon + (b-a-2z epsilon-z K_i h^2/2)/h r + z K_i r^2/2. $
These two quadratics give $h s=D-z R$, including both endpoints. This construction concerns initial velocities. Only a necessary condition for evolution has been tested.

#table(columns:(1fr,1fr,1fr,1fr),align:(center,center,center,center),
  [Spacing],[Error per value],[Variation bounds],[Readings],
  [$1/8$],[$1/1024$],[$2, 0$],[$0, 9/64, 0, 0$])
At the origin, $D=9/64$ and $R=5/256$. The exact interval $[31/32,41/32]$ excludes zero. The initial field $(y+y^2,0,0)$ fits the data. If the interval contains zero, the test is inconclusive. The CAE check uses rational arithmetic and requires the two variation bounds as inputs.

#block(width:100%,height:76pt,above:10pt,below:0pt,[
  #set text(size:9.5pt)
  #place(top+left,dy:1pt)[#label[Observation at three points]]
  #place(top+left,dx:189pt,dy:1pt)[#label[Feasible shear at the origin]]
  #place(top+left,dx:22pt,dy:22pt,line(length:33pt,angle:90deg,stroke:1pt+grey))
  #place(top+left,dx:22pt,dy:55pt,line(length:33pt,stroke:1pt+grey))
  #for (x,y) in ((22pt,22pt),(22pt,55pt),(55pt,55pt)){
    place(top+left,dx:x - 2.8pt,dy:y - 2.8pt,circle(radius:2.8pt,fill:teal))
  }
  #place(top+left,dx:30pt,dy:18pt)[$u_x = 9/64$]
  #place(top+left,dx:2pt,dy:35pt)[$h$]
  #place(top+left,dx:36pt,dy:40pt)[$h$]
  #place(top+left,dx:63pt,dy:51pt)[$u_y = 0$]
  #place(top+left,dx:3pt,dy:64pt)[At $p$, $u_x = u_y = 0$]
  #place(top+left,dx:165pt,dy:9pt,line(length:63pt,angle:90deg,stroke:.5pt+rule))
  #place(top+left,dx:193pt,dy:43pt,line(length:250pt,stroke:.75pt+grey))
  #place(top+left,dx:200pt,dy:28pt,line(length:26pt,angle:90deg,stroke:1.2pt+rust))
  #place(top+left,dx:195pt,dy:58pt)[#text(fill:rust)[0 required]]
  #place(top+left,dx:210pt,dy:19pt)[#mini[Interface condition]]
  #place(top+left,dx:355pt,dy:43pt,line(length:50pt,stroke:5pt+teal))
  #for (x,lab) in ((355pt,"31/32"),(405pt,"41/32")){
    place(top+left,dx:x,dy:36pt,line(length:14pt,angle:90deg,stroke:1pt+teal))
    place(top+left,dx:x - 11pt,dy:58pt,text(fill:teal,weight:"bold",lab))
  }
  #place(top+left,dx:346pt,dy:19pt)[#mini[Exact interval]]
])
#caption[Figure 3.][The two segments have equal length. The shear values consistent with the readings all lie strictly to the right of the value required for a smooth start.]

#verified("three_core", "floor_core", "reading_excludes", "signed_range", "absolute_range")
#verified("sample_obstruction", "realize", "sample_range")

#sc(15,[An exact existence interval and uniqueness])
We now require the full weak balance with zero energy allowance and jointly continuous position and velocity. The initial dilation rate $c$ is the same coefficient as in the exterior pressure $p_0/(1+c t)^6$.

#lead[Theorem 8.][On the cube in Section 14 prescribe
$ u(X)=c X + U + (alpha y + beta y^2)e_x, $
where $U$ is any translation velocity. An evolution with a smooth start exists on $[0,T]$, $T>0$, exactly when
$ alpha=beta=0 quad "and" quad 1+c T > 0. $
In that case the placement is $(1+c t)X + t U$. Every competitor satisfying the full balance and joint continuity with these data has the same placement and velocity on the body. $F$ and $J$ agree almost everywhere at each time.]

The top condition gives $alpha=0$. The bottom condition gives $alpha-2beta=0$. Both tests admit accelerated competitors. The positive branch follows from a wider result for measurable phases in any nonempty body of Section 2.

== Recovering the moving tests from the balance
Let $d$ be a $C^1$ drift with $d(X+a d(X))=d(X)$, zero divergence and $det(I+a nabla d)=1$ for all real $a$. Its gradient vanishes on an open neighbourhood of the closed solid. For initial velocity $c X+d(X)$, the unique motion on the body is $(1+c t)X+t d(X)$ while $1+c t>0$. The previous moving-frame argument applies directly to the original balance. Freeze the scale in a spatial momentum test and subtract the scalar mass test for its dot product with position. Vary the scale along $q(t)=(1+c t)^(-1)$ by a scalar mean value argument under the integral. The two frame identities follow without a material acceleration assumption. Transport preserves interface intersections and scales measurable volumes by $(1+c t)^3$.

On the same cube, a $C^2$ drift of this class may be nonuniform in the fluid. Adding $alpha y e_x$ to its initial velocity permits an evolution on $[0,T]$ with a smooth start exactly when $alpha=0$ and $1+c T>0$. The uniqueness comparison in the compatible case only requires joint continuity and the balances.

#verified("moving_mass", "moving_momentum", "evolution_unique", "evolution_geometry")
#verified("shifted_classification", "quadratic_classification", "quadratic_unique")

#tight[
#ref(4)[D. Coutand and S. Shkoller. #link("https://arxiv.org/abs/math/0407365")[On the motion of an elastic solid inside of an incompressible viscous fluid], Section 5. Stress compatibility in a different viscous system. Our exclusion leaves open solutions with weaker regularity or separate phase maps.]
]

#sc(16,[Compression at a material interface])
A shock arriving from a fluid can accelerate an initially quiescent solid. To follow an actual transmission, take an infinite planar column with material coordinate $X$. All amounts are per unit reference area. The pressure at rest is one. In this section $rho>0$ is the reference density and $0 ≤ mu ≤ 3/4$ is the shear modulus. For $F="diag"(J,1,1)$ the three-dimensional energy of Section 2 and its axial compressive stress reduce to
$ W_mu (J) &= 1/J + mu/3 (J^2-1)^2, \
  P_mu (J) &= 1/J^2 + (4 mu)/3 J(1-J^2). $
For $0<x≤y≤1$, $P_mu (x)-P_mu (y) ≥ y-x$. The pressure law covers $[1,infinity)$, so each material $a$ has a unique continuous inverse $J_a (p)$ on this branch. The normal equations in material coordinates are
$ partial_t J - partial_X u = 0, quad partial_t (rho u) + partial_X p = 0. $

== What is determined by a pressure rise?
For $1≤p<q$, set $x=J_a (p)$ and $y=J_a (q)$. The positive velocity jump $D_a$ and speed magnitude $s_a$ follow by eliminating one unknown from $s_a (x-y)=D_a$ and $rho_a s_a D_a = q-p$.
$ D_a (p,q) = sqrt(((q-p)(x-y))/rho_a), quad s_a (p,q) = (D_a (p,q))/(x-y). $
The irreversible loss of mechanical energy per reference volume swept is
$ L_a (p,q) &= (p+q)/2 (x-y) - (W_mu (y)-W_mu (x)) \
  &= (x-y)^3 (1/(2x^2 y^2) - mu/3 (x+y)) > 0. $
In particular $s_a L_a$ is a positive production rate. The material at the undisturbed side need not be at unit pressure.

#lead[Theorem 9.][Let both density and modulus be nondecreasing from $a$ to $b$, at least one strictly. For any incident pressure $p>1$ behind a right-going shock from rest, the pair of outgoing compressive shocks satisfying the two jump equations with shared pressure and normal velocity is unique and exists.]

Indeed, $D_b (1,p)<D_a (1,p)$. The sum $D_a (p,q)+D_b (1,q)$ is continuous, strictly increasing from $D_b (1,p)$ and unbounded. Its unique intersection with $D_a (1,p)$ gives $q>p$. Increasing the receiving modulus at fixed density raises $q$ and lowers the contact velocity. Uniqueness here compares outgoing two-shock fans.

#verified("reduction", "stiffness", "rankine_hugoniot", "dissipates", "two_shocks")
#verified("match_unique", "resolve", "stronger_reflection")

#sc(17,[A wave enters water and reaches a solid])
The gas occupies $X<0$, water $0<X<1$ and solid $X>1$. The reference densities are $1,2,2$ and the moduli are $0,0,1/2$. At time zero the incident shock has just reached the water. Its trailing gas has pressure $p=4$, velocity $D_g (1,p)$ and stretch $J_g (p)$. Both receiving materials are at rest. The incoming gas is already compressed.

#let tx = json("../records/reaction_result/transmission.json")
#let value(t) = float(t.first())
#let crossing = value(tx.tau)
#let stop = value(tx.T)
#let sg = value(tx.waves.gas_reflected.speed)
#let ss = value(tx.waves.solid_transmitted.speed)
#block(width:100%,height:180pt,above:9pt,below:2pt)[
  #let xp(x) = 322pt + x * 72pt
  #let yp(t) = 148pt - t/stop*127pt
  #let seg(x,t,y,u,c,thick:1.6pt) = place(top+left,line(
    start:(xp(x),yp(t)),end:(xp(y),yp(u)),stroke:thick+c))
  #let tag(x,t,txt,clr:ink) = place(top+left,dx:xp(x),dy:yp(t),text(fill:clr,size:9.6pt,txt))
  #for (a,b,name,shade) in ((-3.8,0,"Gas",rgb("#f3f5f6")),(0,1,"Water",tint),(1,1.74,"Solid",rgb("#f9f2ed"))) {
    place(top+left,dx:xp(a),dy:yp(stop),rect(width:xp(b)-xp(a),height:127pt,fill:shade,stroke:none))
    place(top+left,dx:xp(a),dy:4pt,box(width:xp(b)-xp(a),align(center,label(name))))
  }
  #for (t,txt) in ((0,"0"),(crossing,"0.532"),(stop,"0.837")) {
    seg(-3.8,t,1.74,t,rule,thick:.5pt)
    tag(-4.36,t+.031,txt,clr:grey)
  }
  #for x in (0,1) { seg(x,0,x,stop,grey,thick:.8pt) }
  #seg(0,0,-sg*stop,stop,rust)
  #seg(0,0,1,crossing,teal)
  #seg(1,crossing,0,stop,rust)
  #seg(1,crossing,1+ss*(stop - crossing),stop,teal)
  #for (x,t) in ((0,0),(1,crossing),(0,stop)) {
    place(top+left,dx:xp(x)-3pt,dy:yp(t)-3pt,circle(radius:3pt,fill:ink))
  }
  #tag(-3.5,.31,[Incident gas  ·  $p$])
  #tag(-1.57,.66,[Reflected gas  ·  $q$],clr:rust)
  #tag(.13,.61,[$q$],clr:teal)
  #tag(.74,.77,[$r$],clr:rust)
  #tag(1.12,.78,[$r$],clr:teal)
  #tag(.65,.20,[$1$])
  #tag(1.31,.2,[$1$])
  #tag(-3.8,-.066,[Time increases upwards],clr:grey)
  #tag(-1.57,-.066,[Material label $X$],clr:grey)
  #tag(-.03,-.066,[$0$])
  #tag(.97,-.066,[$1$])
]
#caption[Figure 4.][Shock paths from the computed speeds. Rust indicates reflection and teal transmission. The two vertical lines are material boundaries. Their positions in physical space change.]

The first match gives $q$ in gas and water. At $tau=1/(s_w (1,q))$ the water shock strikes the solid. The second match uses the *same* incident water state and gives pressure $r$ in the water next to the moving solid. The construction ends at $T=tau+1/(s_w (q,r))$ when the second reflected wave arrives at the gas contact.

#lead[Certified pressures.][The two root intervals have widths $10^(-34)$ and $10^(-20)$. Lean checks both endpoints as rational numbers. It bounds each inverse stretch by substituting into $P_mu$, then each square root by squaring with signs checked. The second comparison uses the entire first interval.]

#table(columns:(1.52fr,1fr,1fr),align:(left,right,right),
  [Contact],[Pressure],[Normal velocity],
  [Gas and water],[$4.8551719021$],[$1.0260509578$],
  [Water and solid after impact],[$4.8887396576$],[$1.0209327677$],
)
#caption[Table 3.][Rounded values. The contacts in physical space are at $u_w t$ and $1+u_s max(t-tau,0)$.]

The reflected gas shock persists through both time intervals. The other three waves contribute only during their respective intervals. Integrating their positive mechanical losses gives $0.58494225186$ per unit area through $T≈0.83724524$. This single dissipation has no five-way decomposition in the inviscid column.

#verified("gas_water", "water_solid", "verified_scattering", "contact_paths", "heat_budget")


#sc(18,[Weak balance through a change of waves])
Write $U=(J,rho u,E)$ with $E=W_mu (J)+rho u^2/2$ and $G=(-u,p,p u)$. Brackets mean right trace minus left trace. A moving compression at $z(t)$ satisfies
$ dot(z) [U] = [G] + (0,0,k), quad k=abs(dot(z)) L. $
A material contact has $dot(z)=0$ in label space, shared normal velocity and pressure, and $k=0$. Particle velocity may jump at compression. A classical acceleration field would omit this singular part of the momentum balance.

#lead[Theorem 10.][For two successive changes of material satisfying Theorem 9 and any positive intervening thickness, the ordered construction satisfies the tested balances up to the first return. Each traveling shock dissipates strictly positive mechanical energy. The placement is continuous and strictly increasing in the material label.]

Choose a compactly supported $C^1$ test $phi$ and a right endpoint $B$ beyond its support. Subtract the time-independent far-left state. For any linear combination of the three components the remaining pairing is
$ M_phi (t)= sum_j [U]_j integral_(z_j (t))^B phi(X) dif X. $
On each time interval its derivative is the sum of flux jumps integrated against $phi'$ from each front to $B$, minus the third component of the test applied to $sum_j k_j phi(z_j)$. Integrate in time. At impact, all terms at the common location telescope. Both the initial trace and the crossing trace agree for every component. No extra impulse enters at the event.

== Recovering motion and rotation
Write $R(x)=max(x,0)$. The absolute normal placement is
$ P(t,X)=J_0 X + u_0 t + sum_j [J]_j R(X-z_j (t)). $
Subscripts zero denote the far left. After impact the local clock restarts at zero, so we add $u_0 tau$ back. On each open region $partial_t P=u$ and $partial_X P=J$. Ordered jumps and positive stretch imply strict increase even with coincident fronts.

For a transverse speed $V(X)$ consider $(P,Y+t V,Z)$. The map is injective. The determinant stays $J$. In a fluid, or where $V'=0$ in the solid, the normal force and stored energy are unchanged. The transverse momentum and additional kinetic energy are constant on each label. The local vorticity component $V'/J$ increases in magnitude under compression when $V'≠0$. This shear is transported passively. The result does not address vortex feedback on the shocks.

#verified("weak_interval", "weak_across", "loss_sign", "crossing_trace", "solved")
#verified("increasing", "actual_motion", "layered_gradient", "normal_response", "curl_gain")

#sc(19,[Field error without a sampled reference])
Each state and front in Figure 4 is enclosed in rational intervals. Compare the exact solution with the reconstruction using midpoints of the *printed* intervals and affine front trajectories between endpoints. In each time interval, use the same fraction of elapsed traversal time for both fields. This comparison aligns the two interaction events.

#lead[Theorem 11.][Let the true scalar field be $c+sum_j h_j bold(1)_(X>z_j)$ and its reconstruction have coefficients $tilde(c),tilde(h)_j,tilde(z)_j$. Suppose their absolute differences are bounded by $delta,E_j,D_j$, respectively. On any material window of length $ell$, the spatial $L^1$ error is at most
$ ell delta + sum_j (ell E_j + abs(tilde(h)_j) D_j). $]

The difference of two step indicators is confined to a band of length $abs(z_j-tilde(z)_j)$. Use the two adjoining state radii for $E_j$ and the maximum endpoint radius for $D_j$. The endpoint bound holds throughout each affine trajectory. Integrating stretch from the waterline gives a pointwise placement bound after adding the waterline position radius.

#table(columns:(1.7fr,1fr,1fr),align:(left,left,right),
  [Quantity],[Norm on $[-1,2]$],[Upper bound],
  [Normal pressure],[$L^1$],[$1.07 times 10^(-18)$],
  [Normal velocity],[$L^1$],[$2.66 times 10^(-19)$],
  [Stretch],[$L^1$],[$1.14 times 10^(-19)$],
  [Normal momentum],[$L^1$],[$4.53 times 10^(-19)$],
  [Mechanical energy],[$L^1$],[$4.43 times 10^(-19)$],
  [Normal placement],[Uniform],[$2.07 times 10^(-19)$],
)
#caption[Table 4.][Bounds at every matched progress value in the two intervals of the pressure-four example. Unit reference area. The numerical example sets $V=0$.]

The field check uses the planar constitutive law and the two outgoing shocks at each impact. It requires neither a finer numerical solution nor a sampled exact field. The numbers measure reconstruction error in this family. No bound transfers from this table to the finite tank of Section 9. Lean checks the root intervals and reconstruction inequalities. The evaluation of the remaining interval endpoints runs in Python.

#verified("field_exact", "band_size", "whole_field", "affine_radius", "placement_bound")
#tight[
#ref(5)[P. T. Barton et al. #link("https://doi.org/10.1016/j.jcp.2009.06.014")[Exact and approximate solutions of Riemann problems in non-linear elasticity] (2009).]
#ref(6)[P. T. Barton, B. Obadia and D. Drikakis. #link("https://doi.org/10.1016/j.jcp.2011.07.008")[A conservative level-set based method for compressible solid/fluid problems on fixed grids] (2011). Both studies predate this verification and address broader wave structures.]
]

#sc(20,[A bound from the original grid state])
Return to the finite receiver in Sections 6–11. The comparison path uses the original assembled coefficients, exact real arithmetic and the unrounded thermal law. Let $Delta$ denote exact minus recorded. For mass matrix $M$, incidence $B$, quadratic stiffnesses $k_j$ and smallest mass $m_∗>0$, propagate an upper bound $e$ on
$ sqrt(sum_i M_i (Delta v_i)^2 + sum_j k_j (B Delta x)_j^2). $
Displacement modes invisible to the stiffness are controlled separately. A nonzero quartic coefficient $q_j$ requires $k_j>0$ here. This holds on all 134 quartic rows of the tank.

== One update with thermal feedback
Use recorded midpoint $tilde(w)$ and rounded cell heat for the trial residual $R$. In row $j$ let $s=(B tilde(x))_j$, $z=(B tilde(w))_j$, $t=s+h z$ and $delta=e/sqrt(k_j)$ when $k_j>0$. Let $d^-$ and $d^+$ be the damping values at the two propagated cell heat endpoints. Bound the force discrepancy at *fixed* row speed by the linear spring change and a remainder of magnitude at most
$ A_j = 3 q_j (max(abs(s),abs(t))+delta)^2 delta +
 abs(z) max(abs(tilde(d)-d^-),abs(tilde(d)-d^+)). $
The first term vanishes on linear rows. The second includes the discrepancy from rounding even when the trial damping lies outside the exact damping interval.

#lead[Theorem 12.][With componentwise absolute values on $B$, a sufficient update is
$ e' ≥ e + (norm(R)_2 + h norm(abs(B)^T A)_2)/sqrt(m_∗). $
The endpoint velocity error is at most $e'/sqrt(m_∗)$ on every face. Each midpoint error is at most $b=(e+e')/(2 sqrt(m_∗))$. Add $h b$ to the displacement radius.]

Subtract the two momentum equations and test with the difference of midpoint velocities. Reflection about the midpoint gives the difference of kinetic squares. The linear spring terms telescope. The remaining dependence on midpoint speed is monotone at fixed exact starting strain and temperature. Cauchy–Schwarz bounds the two forcing terms. This avoids multiplying the previous error by a factor determined by the largest linear stiffness.

Use $z ± b sum_i abs(B_(j i))$ for each row. Monotonicity encloses inlet heating. Viscous rates use bounds on damping and squared speed, with zero as the minimum square on intervals containing zero. Nonnegative cell shares propagate the temperature intervals. The same induction encloses every partial sum for all five heat channels.

#verified("spring_work", "increment", "force_error", "step_interval", "certified_trajectory")

#sc(21,[What the full run certifies])
The 36 steps cover time 1.5. The initial data are the recorded lattice state, with zero error relative to that state. At every step the integer check recomputes the residual and all thermal intervals. It propagates the influence of earlier errors on stiffness and damping.

#let orbit = json("../records/reaction_result/orbit.json")
#block(width:100%,height:146pt,above:6pt,below:3pt)[
  #let xp(i) = 28pt + i * 11pt
  #let yp(x) = 119pt - 13.5pt*x
  #for v in (0,2,4,6) {
    place(top+left,dx:10pt,dy:yp(v) - 5pt,mini(str(v)))
    place(top+left,dx:xp(0),dy:yp(v),line(length:396pt,stroke:.5pt+rule))
  }
  #for i in (0,6,12,18,24,30,36) {
    place(top+left,dx:xp(i) - 8pt,dy:126pt,box(width:16pt,align(center,mini(str(i)))))
  }
  #for (key,color) in (("endpoint_velocity_upper",rust),("displacement_upper",teal),("cell_heat_error_upper",ink)) {
    let values = (0,) + orbit.history.map(r => r.at(key)*1e8)
    for i in range(1,37) {
      place(top+left,line(start:(xp(i - 1),yp(values.at(i - 1))),end:(xp(i),yp(values.at(i))),stroke:1.8pt+color))
    }
    place(top+left,dx:xp(36) - 2.5pt,dy:yp(values.last()) - 2.5pt,circle(radius:2.5pt,fill:color))
  }
  #place(top+left,dx:10pt,dy:3pt,text(size:9pt)[Error bound in units of $10^(-8)$])
  #for (x,name,c) in ((163pt,"Face velocity",rust),(251pt,"Displacement",teal),(346pt,"Cell heat",ink)) {
    place(top+left,dx:x,dy:6.5pt,line(length:11pt,stroke:1.8pt+c))
    place(top+left,dx:x+14pt,dy:2pt,text(size:9pt,fill:c,name))
  }
]
#caption[Figure 5.][Uniform upper bounds against the exact discrete path by step. All quantities are nondimensional. The horizontal axis counts steps. The height of a curve bounds the error and does not estimate its sign.]

#table(columns:(1.4fr,1fr,1fr),align:(left,right,right),
  [Cumulative heat],[Lower bound],[Upper bound],
  [Shock],[$2.63708 times 10^(-5)$],[$2.63710 times 10^(-5)$],
  [Gas–liquid drag],[$7.45171 times 10^(-5)$],[$7.45182 times 10^(-5)$],
  [Fluid viscosity],[$1.12354 times 10^(-4)$],[$1.12359 times 10^(-4)$],
  [Solid viscosity],[$5.11643 times 10^(-7)$],[$5.11869 times 10^(-7)$],
  [Solid slip],[$1.10614 times 10^(-5)$],[$1.10618 times 10^(-5)$],
)
#caption[Table 5.][Through the last step, summed over the tank and rounded outwards. Each channel has a strictly positive lower bound. Numerical residual work and recorded heat-update defects remain separate.]

The error in water-face displacement is below $1.13 times 10^(-8)$ using the gravity rows. The fluid pressure bound is $2.87 times 10^(-7)$, the gas curl magnitude bound $5.61 times 10^(-6)$ and the inlet pressure jump bound $7.13 times 10^(-8)$. The minimum linearized volume ratio exceeds 0.92975. This last check does not establish geometric injectivity of a three-dimensional moving mesh.

The inlet is a local gas shock law coupled to a nonlinear solid and a moving water surface. The two transmitted shocks in Figure 4 belong to a different continuum problem. Connecting the two would require a consistent interior shock model, an admissible class of general motions and control of discretization errors.

#verified("surface", "volume_pressure", "gas_curl", "inlet_jump", "extrema_interval")


#sc(22,[One compressed solid, many release waves])
Use the same energy as in Section 16 with a stiffer solid. The gas, water and solid have reference densities $1,4,2$ and shear moduli $0,0,3$. The gas ends at $X=g<0$ and the solid begins at $X=0$. Both fluids have $J=p=1$ and $u=0$. The solid has $J=x=0.68$, $u=U=0.54$. Its pressure law and positive secant speed are
$ P(a) = 1/a^2 + 4a(1-a^2), quad
  S(a,b)^2 = (P(a)-P(b))/(2(b-a)). $
For $a=b$ use the continuous extension. The stiffness inequality still holds through $mu=3$. Indeed, the negative elastic contribution to the secant can occur only for $a^2+a b+b^2<1$. Then $3a b<1$ and both reciprocal terms $1/(a^2 b),1/(a b^2)$ exceed three. The unconditional sign argument for the loss in Section 16 required the smaller modulus.

#lead[Theorem 13.][For every $y in [0.600,0.601] union {x}$ there is an ordered solution of the longitudinal jump balances with the prescribed initial trace. Every traveling jump dissipates strictly. At unit water depth these solutions persist through time one.]

Let $z$ denote the stretch of the solid at its water contact. Write $j(z)=1/sqrt(P(z))$ and $D(z)=sqrt((P(z)-1)(1-j(z))/4)$. The reflected water shock gives contact velocity $-D(z)$. A solid particle first crosses a compression from $x$ to $y$ when $y<x$, then a release to $z$. The single release uses $y=x$. Matching velocities gives
$ F(y,z)= U+(x-y) S(x,y)+(y-z) S(y,z)+D(z)=0. $
On $0.978 ≤ z ≤ 0.982$ the two endpoint signs are strictly positive and negative, respectively. The drop $(z-y) S(y,z)$ increases strictly by squaring, and $D$ decreases. This proves existence and uniqueness of $z$ *given* $y$. For a solid front from $a$ to $b$, the loss per unit swept volume is
$ (a-b)^3 (1/(2a^2 b^2)-(a+b)). $
Both factors are negative for the release. Both are positive for the leading compression. Multiplication by the corresponding positive speed gives the rate.

#verified("root_unique", "release_positive", "leading_positive", "axial_fits", "evolution")

#table(columns:(1.24fr,1.07fr,1fr,1fr),align:(left,right,right,right),
  [Solid pattern],[Stretch $z$],[Pressure],[Velocity],
  [Direct],[$0.980262731$],[$1.19392894$],[$-0.06412355$],
  [Split, $y=0.600$],[$0.980250833$],[$1.19404381$],[$-0.06415919$],
  [Split, $y=0.601$],[$0.980251486$],[$1.19403751$],[$-0.06415723$],
)
#caption[Table 6.][Rounded contact traces common to both water depths up to the second interaction. The sign of velocity places the contact to the left of its initial position.]

#sc(23,[What selects a wave pattern?])
The speed intervals put the split release below $2.04$ and its leading front above $2.06$. The direct release lies below $2.03$. Each solution has the same initial placement $X+(x-1) max(X,0)$, velocity and materials. The coincident jumps at time zero telescope against every spatial probe.

== A pressure difference with a definite sign
Let $A=x-y$, $B=z-y$, $C=z-x$ and $a=S(x,y)$, $b=S(y,z)$, $d=S(x,z)$. Secants of the same pressure law give $B b^2=A a^2+C d^2$ and
$ (B b-A a)^2-(C d)^2 = A B(a-b)^2. $
For split waves the right side and both unsquared drops are strictly positive. Therefore $F(y,z)<F(x,z)$. Within the split interval the residual also increases strictly with $y$. One can compare two arguments $u<v$ using the identity for $s_i=S(i,q)$ and $q>v$,
$ ((q-u)s_u-(q-v)s_v)(s_u+s_v)=(v-u)(S(u,v)^2+s_u s_v). $
The matched $z$ increases strictly across the ordered set of branches. Contact pressure decreases, while contact velocity increases. Against any split solution the direct solution has pressure lower by more than $0.00010855$ and velocity higher by more than $0.00003367$.

#lead[Theorem 14.][At the initial water–solid contact, take any ordered finite shock list from the same origin on each side, in the left water and right solid characteristic families. Match velocity and pressure $p≥1$. Strict Lax inequalities select precisely the direct pair.]

For a given family the speed must lie between the right and left characteristic values. Two consecutive speeds would be in decreasing order. The water and solid jump equations then force opposite orderings of interface velocity for any two distinct trial pressures. The direct pair passes both tests. The trailing split wave has $S(y,z)<sqrt(-P'(y)/2)$, violating the incoming condition. The result does not classify fans containing smooth waves or prescribe a viscous limit.

#verified("split_rises", "root_strict", "contact_gap", "one_wave", "selected", "forced")
#verified("characteristic", "water_lax", "direct_lax", "leading_lax", "split_fails")

#tight[
#ref(7)[B. T. Hayes and P. G. LeFloch. #link("https://doi.org/10.1137/S0036141097319826")[Nonclassical shocks and kinetic relations. Strictly hyperbolic systems]. A single entropy constraint can leave several wave patterns. The authors study an additional kinetic relation.]
#ref(8)[P. G. LeFloch. #link("https://arxiv.org/abs/1002.2950")[Kinetic relations for undercompressive shock waves]. The choice of small-scale physics can matter for selection. The present calculation quantifies one particular fluid–solid example.]
]

#sc(24,[The water shock reaches the gas])
Move the initial gas contact to $g=-0.5$, with the same solid and fluid data for every branch. Let $p=P(z)$ and $v=D(z)/(1-j(z))$. The leftward water shock arrives at time $t_∗=0.5/v in (0.5,0.75)$. Measure elapsed time by $s=t-t_∗$. The gas receives a shock and a continuous rarefaction returns into the water.

#let releases = json("../records/reaction_result/release.json")
#let thin = releases.direct.thin_layer
#let hit = value(thin.impact_time)
#block(width:100%,height:198pt,above:8pt,below:3pt)[
  #let xp(x) = 371pt + x * 300pt
  #let yp(t) = 170pt - t*146pt
  #let seg(x,t,y,u,c,thick:1.6pt) = place(top+left,line(
    start:(xp(x),yp(t)),end:(xp(y),yp(u)),stroke:thick+c))
  #let tag(x,t,txt,clr:ink) = place(top+left,dx:xp(x),dy:yp(t),text(fill:clr,size:9.6pt,txt))
  #for (a,b,name,shade) in ((-1.14,-.5,"Gas",rgb("#f3f5f6")),(-.5,0,"Water",tint),(0,.25,"Solid",rgb("#f9f2ed"))) {
    place(top+left,dx:xp(a),dy:yp(1),rect(width:xp(b)-xp(a),height:146pt,fill:shade,stroke:none))
    place(top+left,dx:xp(a),dy:4pt,box(width:xp(b)-xp(a),align(center,label(name))))
  }
  #for (t,txt) in ((0,"0"),(hit,"0.661"),(1,"1")) {
    seg(-1.14,t,.25,t,rule,thick:.5pt)
    tag(-1.236,t+.025,txt,clr:grey)
  }
  #for x in (-.5,0) { seg(x,0,x,1,grey,thick:.8pt) }
  #seg(0,0,-.5,hit,teal)
  #seg(-.5,hit,value(thin.gas_shock.X),1,rust)
  #let a = value(thin.rarefaction.left_X)
  #let b = value(thin.rarefaction.right_X)
  #for n in range(6) { seg(-.5,hit,a+(b - a)*n/5,1,teal,thick:.48pt) }
  #seg(0,0,.25,.25/value(releases.direct.waves.release.speed),rust)
  #place(top+left,dx:xp(-.5)-3pt,dy:yp(hit)-3pt,circle(radius:3pt,fill:ink))
  #tag(-1.073,.74,[Gas shock],clr:rust)
  #tag(-.49,.935,[Fan],clr:teal)
  #tag(-.455,.24,[Water shock],clr:teal)
  #tag(.043,.42,[Release],clr:rust)
  #tag(-.56,-.064,[$-0.5$])
  #tag(-.009,-.064,[$0$])
  #tag(-1.135,-.064,[Time increases upwards],clr:grey)
  #tag(-.367,-.064,[Material label $X$],clr:grey)
]
#caption[Figure 6.][Thin layer, direct release. The water fan is narrow at this scale. The vertical interfaces mark fixed material labels. The solid shock exits the displayed window.]

Use $h=p^(1/4)$, $lambda=sqrt(2)$ and $C=-D(z)-lambda h$. The fan is parametrized by $k$ increasing from $l$ to $h$. At material coordinate $X=g+c(k)s$,
$ c(k)=k^3/lambda, quad J=k^(-2), quad p_w=k^4, quad u=C+lambda k. $
Let $G(k)=sqrt((k^4-1)(1-k^(-2)))$ denote the gas velocity drop. The unique $1<l<h$ satisfies $G(l)+lambda l=D(z)+lambda h$. The left side increases strictly. Its value at one lies below the target and $G(h)=2D(z)$ puts its value at $h$ above. The interface moves at $-G(l)$. The largest ray speed stays below one, so the fan cannot reach the solid by time one.

== A change in water vorticity
With transverse velocity $V(X)$ in the fluids and constant transverse velocity in the solid, the layered motion in Section 18 preserves the normal response. For $0<t≤0.5$ the labels $-0.5t<X<0$ are already in compressed water. At the same label the spatial derivative of transverse velocity is $V'(X)/j(z)$. Its magnitude is larger for smaller $y$ wherever $V'(X)≠0$. The normal pressure does not respond to this transported shear.

#verified("arrival", "gas_root", "endpoints", "fan_bound", "transmitted_order")
#verified("compressed_water", "water_gradient", "water_curl", "curl_strict")

#sc(25,[Conservation across an expanding fan])
Use the conserved vector and flux from Section 18. Along a water ray write $u=C+lambda k$. The states and fluxes are
$ A(k)&=(k^(-2),4u,k^2+2u^2), \
  B(k)&=(-u,k^4,k^4 u). $
Differentiation gives $B'(k)=c(k) A'(k)$ in all three components. For any spatial probe $phi$ as in Section 18, supplement the discrete jumps in its pairing by
$ M_"fan"(s)=integral_l^h A'(k) (integral_(g+c(k)s)^R phi(X) dif X) dif k. $
Here $R$ is the right endpoint of the test. This expression reconstructs the water state because the integral of $A'$ from $l$ to any intermediate ray equals its state difference. The corresponding statement holds for $B'$.

#lead[Theorem 15.][Each branch satisfies the tested longitudinal balances through time one in the thin layer. At the second interaction, the tested states agree for every probe. The two formulas for placement agree at that instant for every material label.]

#proof[Differentiate the inner pairing for a fixed ray, then integrate in time. Continuity on the compact rectangle permits exchange of the two integrals. The rate contribution is $-integral_l^h B'(k) phi(g+c(k)s) dif k$, with no loss term. At $s=0$ all rays start at $g$. Their total state jump equals $A(h)-A(l)$ and closes the chain between the new gas contact and the incident water state. The surviving solid fronts retain their original clock. Summing the three integrated balances eliminates the intermediate trace.]

== An injective placement
Integrate stretch by replacing each half-line indicator with $max(X-z,0)$. For labels $X<Y$, the gas contribution to their distance is at least $l^(-2)(Y-X)$. The fan can decrease that distance by at most $(l^(-2)-h^(-2))(Y-X)$. The resulting lower bound is the base stretch $h^(-2)$ needed on the left of the ordered solid fronts. Applying the positive width estimate of Section 18 proves strict increase. Thus the layered placement remains injective for any transverse translation depending on the material label.

#verified("fan_profile", "speeds_match", "ray_balance", "impact_trace", "transmitted_balance")
#verified("reconnect", "fan_margin", "monotone_after", "no_collision", "material_surface")

#sc(26,[What one prediction can guarantee])
The direct and split patterns have distinct fields on a set of positive measure. Estimates for the two experiments below refer to their respective exact solutions. The uncertainty is present with exact input data, before choosing a grid or rounding any number.

== Unit water depth
On the interval $2.04t<X≤2.06t$ at $0<t≤1$, the stretch in each solution equals its branch parameter $y$. Thus the direct value is $0.68$, and the smallest split value is $0.60$. Any integrable prediction $v(X)$ incurs, for at least one of those two solutions, an $L^1$ error on the interval of at least
$ 1/2 (0.68-0.60)(2.06-2.04)t=0.0008t. $
Indeed, sum the two errors and integrate the triangle inequality. The constant $v=0.64$ attains this worst error over every branch. On a larger domain the same argument supplies a lower bound only.

== Half a unit of water
Let $m(y)$ be the reconstructed surface position at time one. The exact expression is $g-G(l)(1-t_∗)$. For a larger branch parameter the water pressure is lower, the shock arrives later and the surface speed has smaller magnitude. The position increases strictly with $y$.

#lead[Theorem 16.][Among all common real predictions, the exact smallest worst absolute error is $(m(x)-m(0.6))/2$. The midpoint attains it. The following decimal prediction and its bound are checked over the entire family by the Lean kernel.
$ hat(m)=-0.5289589847, quad abs(hat(m)-m(y)) ≤ 0.0000090746. $]

For every real prediction some branch incurs an error of at least $0.0000090744$. These two bounds follow from the enclosures
$ -0.5289680593 ≤ m(0.6) &≤ -0.5289680591, \
  -0.5289499103 ≤ m(x) &≤ -0.5289499101. $
The proof first encloses the three contact stretches $z$ at $y=0.600,0.601,0.680$ in intervals of width $10^(-24)$ by rational squaring. It then encloses the gas match and the arrival time. The predicted centre need not represent a solution.

#verified("distinct_stretch", "minimax", "different_surface", "minimax_surface", "prediction")
#verified("direct_decimal", "first_decimal", "last_decimal", "first_surface", "surface_box")

#sc(27,[One measurement and five heat channels])
#lead[Reading the surface.][Assume a member of the half-depth family generated a reading $d$ at time one with $abs(d-m(y))≤epsilon≤0.0000085$. Then the direct wave occurred exactly when $d > -0.5289585$. The comparison distinguishes the patterns. A noisy reading need not determine the intermediate stretch.]

The greatest position for split solutions is at $y=0.601$, bounded above by $-0.5289670634$. A lower bound on the reading for the direct wave is $-0.5289584103$. Even at the allowed error, a split reading is at most $-0.5289585634$. The solver checks consistency with enclosing intervals before applying the threshold. If a measurement misses both intervals, it reports no candidate.

#table(columns:(1.25fr,1fr,1.2fr,1.15fr),align:(left,right,right,right),
  [Solid pattern],[Arrival],[Water surface],[Total loss],
  [Direct],[$0.66130978$],[$-0.528949910$],[$0.02937419$],
  [Split, $y=0.600$],[$0.66128557$],[$-0.528968059$],[$0.01708290$],
  [Split, $y=0.601$],[$0.66128690$],[$-0.528967064$],[$0.01752287$],
)
#caption[Table 7.][Thin layer at time one. Rounded from the outward interval calculation. The Lean enclosures in Section 26 are independent of the Python arithmetic.]

== An error floor before thermal allocation
Sum the loss rates of the solid fronts over unit time, the incoming water shock over $t_∗$ and the gas shock over $1-t_∗$. The total loss per reference area in the direct solution exceeds that in every split solution by more than $0.006$. Consequently any single prediction misses at least one total by more than $0.003$.

Suppose five cumulative amounts sum to this loss in each solution. If a single vector predicted every amount in both solutions within $0.0006$, summing the ten errors would bound the difference by $0.006$, a contradiction. Even for a fixed solution, nonnegativity and the sum alone permit placing the whole loss in different channels. Such allocations demonstrate missing information. They do not supply constitutive laws for drag, viscous flow, solid damping or slip in the inviscid model. The separately resolved five rates in Section 21 belong to the discrete tank.

#verified("decide_surface", "thin_drop", "heat_uncertainty", "component_uncertainty")
#verified("allocation_obstruction", "coupled_release")

#sc(28,[A shear pulse meets the solid])
In Section 27 a single loss could be divided arbitrarily. We now give each loss its own constitutive law. Retain the half-depth normal solution, with pressure $p=P(z)$ at the solid. Add a transverse velocity $v$ and nominal traction $tau$ on each side. This is a dimensionless anisotropic model. The coefficients $mu$ of Section 22 still govern the normal law. The moduli $G$ below govern a second, independent mode.

#table(columns:(1.1fr,1.4fr,.8fr,.8fr,1fr,1fr),align:(left,center,right,right,right,right),
  [Layer],[Labels $X$],[$rho$],[$G$],[Speed],[Impedance],
  [Water],[$[-1/2,0]$],[$4$],[$1/4$],[$1/4$],[$1$],
  [Solid],[$[0,1]$],[$2$],[$2$],[$1$],[$2$],
)
#caption[Table 8.][Speeds are in reference coordinates. The gas has no transverse motion. The water denotes an idealized layer with memory.]

For $0≤t≤1$, write $lambda=1/(2-t)$ and $D=1-t/2$. A stationary support takes up drag momentum. The shear stress relaxes at the same rate as the velocity. At the outer faces the traction is zero. At $X=0$,
$ rho (v_t+lambda v)=tau_X, quad tau_t+lambda tau=G v_X, $
$ tau_f=tau_s=-p(v_f-v_s). $
The normal pressure sets the slip coefficient. Tangential momentum crosses the contact in both directions through a common traction. In the solid it is the stress gradient that accelerates particles against drag. There is no shear term in the normal pressure law.

#lead[Theorem 17.][Take any $C^1$ function $f$ vanishing outside $(0,1)$. Start the water at $2f(-4X)$ and the solid at rest, with both shear stresses zero. For each normal branch there is a unique classical shear solution on the two closed slabs.]

Set $T=2p/(2+3p)$, $R=1-2T$, $a=f(t-4X)$ and $b=f(-t-4X)+R f(t+4X)$. The solution is
$ (v_f,tau_f)=D(a+b,b-a), quad (v_s,tau_s)=D T f(t-X)(1,-2). $
Along each characteristic $D'=-lambda D$. At contact the slip is $D(2-3T)f(t)$, so $2T=p(2-3T)$ enforces both traction conditions. The supports give the outer conditions. Section 30 proves uniqueness.

== A measurable reflection
A clamped surface would have zero contact speed. Here the shear impedance of the solid is two, so its traction is $-2v_s$. Eliminating $v_s$ gives the water an effective contact impedance $2p/(2+p)$. In the direct solution $T approx 0.427795$ and $R approx 0.144411$. At $t=1/2$ for the pulse below the water and solid speeds are about 0.858308 and 0.320846. Their common traction is about $-0.641692$.

#verified("solve_wave", "boundary_trace", "determined", "coupled_shear")
#tight[
#ref(9)[D. M. Parks, #link("https://ocw.mit.edu/courses/2-002-mechanics-and-materials-ii-spring-2004/446de064719dfa51fb8e349108ee4ee5_lec5.pdf#page=6")[Elements of Polymer Structure and Viscoelasticity], MIT 2.002 (2004), pp. 5–6, on Maxwell relaxation. The matched damping and pressure-dependent slip are modeling choices here.]
]

#sc(29,[Vorticity across a water shock])
Choose $f(q)=16q^2(1-q)^2$ on $[0,1]$, zero elsewhere. Its initial water velocity gradient at $X=-1/16$ is $-24$. The material shear acceleration of the solid at contact at $t=1/4$ is $75 T/32>0$. Its interior gradient at $(t,X)=(1/2,1/4)$ is strictly negative. The motion therefore includes deformation.

#let shear-data = json("../records/reaction_result/antiplane.json")
#let vtk = read("../records/reaction_result/antiplane.vtk").split("\n")
#let vtk-array(name) = {
  let i = vtk.position(s => s == "SCALARS " + name + " double 1") + 2
  vtk.slice(i,i+162).map(x => float(x))
}
#let labels-X = vtk-array("label_X")
#let curl-Z = vtk-array("vorticity_z")
#let shock-X = float(vtk.at(vtk.position(s => s == "water_shock_x 1 1 double")+1))
#block(width:100%,height:166pt,above:7pt,below:2pt)[
  #let px(x) = 34pt + (x+.29)*1250pt
  #let py(y) = 78pt - y*2.46pt
  #let tag(x,y,m,c:grey) = place(top+left,dx:px(x),dy:py(y),text(size:9pt,fill:c,m))
  #let seg(x,y,x1,y1,c,w:.6pt) = place(top+left,
    line(start:(px(x),py(y)),end:(px(x1),py(y1)),stroke:w+c))
  #for y in (-20,0,20) {
    seg(-.29,y,.038,y,if y==0 {grey} else {rule})
    tag(-.31,y+1.25,str(y))
  }
  #for x in (-.25,-.20,-.15,-.10,-.05,0) {
    seg(x,-26,x,-27,grey)
    tag(x - .007,-28,str(x))
  }
  #seg(shock-X,-26,shock-X,26,rust,w:1.25pt)
  #seg(0,-26,0,26,ink,w:.9pt)
  #for (i,x) in labels-X.enumerate() {
    if -.29 <= x and x < .038 {
      place(top+left,dx:px(x)-1.65pt,dy:py(curl-Z.at(i))-1.65pt,
        circle(radius:1.65pt,fill:if x < shock-X {teal} else if x < 0 {rust} else {ink}))
    }
  }
  #tag(-.289,31,[Vorticity $omega_z$],c:ink)
  #tag(shock-X - .025,31,[Water shock],c:rust)
  #tag(-.003,31,[Solid],c:ink)
  #tag(.019,-28,[$X$],c:ink)
]
#caption[Figure 7.][Direct wave at $t=1/16$. The points are cell-center values of the spatial gradient, plotted against material label. Samples adjacent to the shock give $-22.12$ and $-23.84$. The proof uses derivatives at the front itself.]

#lead[Theorem 18.][For every branch and every $0<t≤0.1$ the water shock dissipates strictly and crosses nonzero vorticity. Write $X_∗=d t$ for its label and $s=partial_X v_f (t,X_∗)$. The right and left spatial velocity derivatives satisfy $s/J<s<0$, where $J=1/sqrt(p)$ is the compressed stretch.]

#proof[The front speed satisfies $-1<d<-2/3$. At the front both $t-4X_∗$ and $-t-4X_∗$ lie in $(0,1/2)$ while $t+4X_∗<0$. The derivative of the pulse is positive at the first two arguments, giving $s<0$. Invert the placement on each side. Upstream $x=X$, downstream $x=J X+u t$, and both agree at the front. Differentiating the two inverses yields $s$ on the left and $s/J$ on the right.]

The placement adds $integral_0^t v(r,X) dif r$ to the second coordinate. It is injective because the first coordinate is strictly increasing. At $X=0$ use the solid label and retain the water trace separately. Their respective shifts at time one are $2T/5$ and $2(1+R)/5$.

== What changes at the shock
The same nominal transverse stress and speed reach the front from both sides. The axial map changes the length occupied by the same labels, producing a jump in spatial vorticity. The shock loss stays in the normal energy law. The water relaxation term is a volume density and carries no additional surface mass there.

#verified("shock_curl", "solid_response", "trace_shifts", "position_injective")

#sc(30,[A single balance and uniqueness])
All energies here are per unit reference area. Write $E(t)$ for the integral over both layers of $e=(rho v^2+tau^2/G)/2$. The shear equations give
$ partial_t e + lambda rho v^2 + lambda tau^2/G = partial_X (v tau). $
Define $H_d$ by integrating the first loss over both layers and time. Integrate the second separately over water and solid to get $H_f,H_s$. The net contact work is $(v_f-v_s)tau_f$. Its negative integrates to $H_i=integral_0^1 p(v_f-v_s)^2 dif t$. Drag heats the support bath. No temperature feedback is assumed.

#lead[Theorem 19.][For each normal branch, every classical solution of the shear equations satisfies
$ Delta E_a + E(1)-E(0) + H_a+H_d+H_f+H_s+H_i = -P(x)U. $
Here $H_a$ is the shock loss of Section 27 and $Delta E_a$ is the change of axial mechanical energy relative to the initial profile. The five terms are nonnegative. For the unit pulse all are strictly positive.]

== The far-field work
The constant far states would have infinite energy on the full line. Test the difference between the final and initial states instead. Choose a weight equal to one on all fronts and on the rarefaction, tapering to zero to their right. Its constant background contributions cancel. Each jump contributes its incoming minus outgoing power and its negative shock loss. Along the fan the power derivative integrates to the difference at its endpoints. At the meeting time the two traces agree in this tested balance.

All internal power fluxes now cancel, leaving zero incoming power at the left and outgoing power $P(x)U$ at the right. This proves $Delta E_a+H_a=-P(x)U$. Adding the integrated shear equation gives the result. In particular, the axial change has an independent definition.

== Uniqueness at fixed pressure
Subtract two shear solutions with the same pressure. Linearity gives the same system for their difference. Its energy cannot increase since each loss is nonnegative on every interval $[0,t]$. Equal initial values force zero energy. Continuity and positive coefficients then give equality at every label, including endpoints. Selecting the normal solution remains a separate question.

== A check using positions
The code computes the change in axial energy by summing $-X [E_a]$ over jumps and adding $-integral X(r) E'_a (r) dif r$ over the fan. Here $[E_a]$ is the right minus left axial energy density. The initial jump sum vanishes. This computation uses positions and states, independently of the shock loss.

#verified("axial_work", "layer_balance", "five_balance", "heating_positive")
#verified("contraction", "zero_storage", "unique", "common_energy")


#sc(31,[Resolving the five losses])
At time one every transverse heat is a quadratic in $T$. Two integrals determine how the water losses change with reflection. With $q$ the pulse argument, define
$ Q=integral_0^1 f(q)^2 dif q=128/315, quad
 B=integral_0^1 (2-t)/4 integral_0^t f(q)^2 dif q dif t=32/495. $
The slip moment is $L=integral_0^1 D^2 f(t)^2 dif t=160/693$. Write $⟨g⟩$ for the integral of $g$ over $[0,1] times [-1/2,0]$ in time and water label. The incident and reflected products are
$ C_0=⟨(2-t)a f(-t-4X)⟩=1748/51975, quad
 C_1=⟨(2-t)a f(t+4X)⟩=2/75. $

== A reduction to one dimension
For any localized $C^1$ pulse let $F(t)=integral_0^t f(q) dif q$. Applying $4partial_t + partial_X$ to $a F(t+4X)$ cancels derivatives of $a$. Integration over the water rectangle leaves a product at the contact. For the opposite sign, $a F(-t-4X)$ leaves a contribution at the initial time. Splitting the weight between the two arguments gives
$ 16C_1= F(1) integral_0^1 (2-t)f(t) dif t, $
$ 16C_0=integral_0^1 f(t) [(2-t)F(t)+integral_0^t (2+q)f(q) dif q] dif t. $
These identities avoid integrating across moving support boundaries numerically. For the quartic all remaining integrals have polynomial primitives. The two terms in $b$ never overlap, so their product vanishes.

#lead[Theorem 20.][Set $A=3Q/4+(R^2-1)B$ and $C=C_0+R C_1$. Then
$ H_d=A+2C+2T^2 B, quad H_f=A-2C, $
$ H_s=2T^2 B, quad H_i=2T(2-3T)L. $
The remaining shear energy is $(1+R^2+2T^2)Q/4$ out of $2Q$ initially.]

The opposite signs of $2C$ follow from squaring the velocity sum and the traction difference. The shock heat is still the sum of the actual moving-front losses, including the change at gas impact. It supplies none of the four terms above.

== Checking strict positivity
The cross terms enter the losses with opposite signs. For this pulse, $0.427<T<0.429$ on every branch. Compare the solution to those with auxiliary slip coefficients 1.192 and 1.196, keeping the axial law fixed. The exact difference identities and nonnegativity at the comparison values force strict positivity of the four shear losses. The normal shocks already dissipate strictly.

#verified("incoming_weighted", "cross_weighted", "incident_moment", "closed_heat")

#sc(32,[Bounds from sampled data])
Sample the initial pulse and its slope at $j/N$ for $0≤j≤N$. For $h=1/N$, let $g$ be their cubic Hermite interpolant with zero extension. On a cell $[l,r]$ the exact remainder is
$ f(q)-g(q)=16(q-l)^2(r-q)^2. $
Both profiles lie in $[0,1]$. The value error is at most $e=h^4$, the slope error at most $8h^3$. The interpolant is globally $C^1$. Applying Theorem 17 to it therefore yields a solution of the same equations.

#table(columns:(1.65fr,1fr,1fr),align:(left,right,right),
  [Absolute error],[Water],[Solid],
  [Transverse velocity],[$2e$],[$e$],
  [Traction],[$2e$],[$2e$],
  [Shift at time $t$],[$2t e$],[$t e$],
  [Material velocity gradient],[$96h^3$],[$4h^3$],
  [Material acceleration],[$24h^3+3e/2$],[$4h^3+e/4$],
)
#caption[Table 9.][Uniform over the two closed slabs. The normal branch is held fixed. The velocity gradient uses label $X$. The map error is at most $2t e$ per coordinate everywhere, with the same convention for the contact as in Section 29.]

At most one outgoing water term is active. For a square use $abs(u^2-v^2)=abs(u-v)abs(u+v)$. Water drag and relaxation each have pointwise errors at most $32e$, solid rates at most $4e$, contact slip power at most $12e$. The water length is $1/2$. Hence the absolute errors in $(H_a,H_d,H_f,H_s,H_i)$ are bounded by $(0,20,16,4,12)e$. The bound on the sum is $52e$. The zero reflects invariance under shear sampling. The root and shock calculation still needs its own enclosure.

#lead[Theorem 21.][For every $N≥128$ and every split branch, the five sampled heat intervals are each disjoint from their direct counterparts. Drag, slip and shock losses are larger on the direct branch. Both relaxation losses are smaller.]

#proof[All branches have $0.427<T<0.429$. Transmission increases by more than $0.0000138$ from direct to split. Subtracting the quadratics of Theorem 20 gives the strict lower bounds in Table 10. A gap exceeding four radii pays for both sampling errors and both interval widths measured from the centers. Even for drag, $4 times 20/128^4<4.4 times 10^(-7)$.]

For example, if the two reported drag centers each carry a further absolute error of at most $3.5 times 10^(-8)$, both radii can be enlarged by that amount while preserving their order. This tests the margin on the closest pair. The remainder identity assumes the quartic initial wave. A finite list of samples alone would permit unobserved variation between nodes.

#verified("hermite_identity", "interp_gradient", "grid_heats", "position_error")
#verified("five_gaps", "grid_separates", "reported_order", "coupled_sample")

#sc(33,[A reproducible grid decision])
The solver integrates the piecewise cubics using rational moments. Over an interval in $T$ it bounds each quadratic by its three Bernstein coefficients. Add the radii of Section 32 before subtracting the full split interval from the direct interval.

#let channels = ("shock","drag","fluid","solid","slip")
#let heat-names = ("Shock","Support drag","Water relaxation","Solid relaxation","Slip")
#let gaps = ([$0.006$],[$4.4 times 10^(-7)$],[$9.4 times 10^(-7)$],[$1.52 times 10^(-6)$],[$3.57 times 10^(-6)$])
#let factors = (0,20,16,4,12)
#table(columns:(1.5fr,1.3fr,1.2fr,1fr),align:(left,right,right,right),
  [Channel],[Direct grid],[Exact gap $>$],[Radius],
  ..channels.enumerate().map(((i,k)) => (
    [#heat-names.at(i)],
    [#calc.round(value(shear-data.direct.grid.heat.at(k)),digits:9)],
    gaps.at(i),if i==0 {[0]} else {[$#factors.at(i) e$]},
  )).flatten()
)
#caption[Table 10.][Direct grid totals rounded for display at $N=128$. The gap column bounds the absolute difference of the continuous totals for every split solution. The numbers in this column come from Lean.]

#block(width:100%,height:135pt,above:5pt,below:3pt)[
  #let px(x) = 218pt + x*38pt
  #let tag(x,y,m,c:grey) = place(top+left,dx:x,dy:y,text(size:9pt,fill:c,m))
  #let mark(x,y,x1,y1,c,w) = place(top+left,line(start:(x,y),end:(x1,y1),stroke:w+c))
  #for x in range(-3,6) {
    mark(px(x),16pt,px(x),112pt,if x==0 {ink} else {rule},if x==0 {1.15pt} else {.5pt})
    tag(px(x) - 3pt,117pt,str(x))
  }
  #tag(0pt,1pt,[Direct − split],c:ink)
  #tag(105pt,1pt,[64 cells],c:grey)
  #tag(160pt,1pt,[128 cells],c:teal)
  #tag(286pt,1pt,[Differences in millionths],c:ink)
  #for i in range(1,5) {
    let y = 27pt + (i - 1)*24pt
    tag(0pt,y - 3pt,heat-names.at(i),c:ink)
    for (level,offset,color) in (("64",-3pt,grey),("128",4pt,teal)) {
      let (a,b) = shear-data.direct_minus_split.at(level).at(channels.at(i))
      let lo = px(float(a)*1e6)
      let hi = px(float(b)*1e6)
      let h = y + offset
      mark(lo,h,hi,h,color,if level=="64" {1pt} else {2.7pt})
      for x in (lo,hi) { mark(x,h - 2pt,x,h + 2pt,color,1pt) }
    }
  }
]
#caption[Figure 8.][Intervals calculated from sampled pulses. At 64 cells the drag and water relaxation intervals include zero. At 128 all four exclude zero. The larger shock gap exceeds 0.01163 in the numerical enclosure and is off this scale.]

At the off-grid request $t=1/2$, $X=-1/15$, the direct water velocity is about 0.439470753 on the 128-cell grid. The sampling radius is below $7.46 times 10^(-9)$. A single-grid run needs no comparison flow. The saved control uses the continuous pulse for independent checks.

The implementation integrates axial energy from jump positions and the fan. The direct total residual lies within $1.75 times 10^(-22)$ of zero. The joint interval for all split states is wider, within $0.00371$. The Lean identities hold separately at each branch. Python, file conversion and display are outside the proof.

== Scope of the computation
The VTK file spans a unit square in the two homogeneous directions. Its 162 hexahedra resolve the fronts at $t=1/16$ and retain separate traces at slip. Their plotted chords and roundoff are outside the sampling radii. Support drag in this experiment differs physically from gas–liquid drag in the tank. We next replace the support with a gas layer and let the heat change stress relaxation.

#verified("total_error", "sampled_solution", "coupled_release", "coupled_shear")

#sc(34,[Momentum exchange at two contacts])
Can the gas take the momentum lost by the water, and can the resulting heat change the motion? Keep the longitudinal release of Sections 24–25. Replace the transverse law of Section 28. The gas now carries waves. The exterior exerts no shear traction. In this second experiment all three layers have a common shear impedance of two and a crossing time of one.

#table(columns:(1.1fr,1.6fr,1fr,1fr,1fr,1fr),align:(left,center,right,right,right,right),
  [Layer],[Label $X$],[$rho_0$],[$G$],[$c$],[Rays],
  [Gas],[$[-5/2,-1/2]$],[1],[4],[2],[0, 1],
  [Water],[$[-1/2,0]$],[4],[1],[$1/2$],[2, 3],
  [Solid],[$[0,1]$],[2],[2],[1],[4, 5],
)
#caption[Table 11.][Reference density, transverse modulus, speed and characteristic indices. A shear-free cut bounds each exterior end of this subsystem. The normal wave problem extends through these cuts.]

#block(width:100%,height:71pt,above:11pt,below:3pt)[
  #let tag(x,y,m,c:grey) = place(top+left,dx:x,dy:y,text(size:9.2pt,fill:c,m))
  #let mark(x,y,x1,y1,c,w) = place(top+left,line(start:(x,y),end:(x1,y1),stroke:w+c))
  #for (i,name) in ("Gas","Water","Solid").enumerate() {
    let x = i*147pt
    place(top+left,dx:x,dy:15pt,rect(width:147pt,height:52pt,fill:(rgb("#edf2f7"),tint,rgb("#fbf1ea")).at(i)))
    tag(x + 62pt,0pt,name,c:ink)
    for j in (0,1) {
      let tail = x + (if j==0 {31pt} else {116pt})
      let tip = x + (if j==0 {116pt} else {31pt})
      let y = 29pt + j*23pt
      let color = if j==0 {teal} else {rust}
      let h = if j==0 {-5pt} else {5pt}
      tag(tail - (if j==0 {16pt} else {-5pt}),y - 6pt,[$u_(#(i*2+j))$],c:color)
      mark(tail,y,tip,y,color,1pt)
      for k in (-1,1) { mark(tip,y,tip+h,y + k*3pt,color,1pt) }
    }
  }
  #for x in (147pt,294pt) { mark(x,15pt,x,67pt,ink,.8pt) }
  #tag(132pt,0pt,[$kappa=1$],c:ink)
  #tag(279pt,0pt,[$kappa=p$],c:ink)
]
#caption[Figure 9.][Each strip has the same crossing time. The two rays arriving at each internal face determine both departing rays. Only the outer cuts reflect a single ray.]

== A common travel coordinate
Let $y$ run from zero to one across each layer. The right-going ray uses $x=y$, the left-going ray $x=1-y$. Denote the two values at the same material label by $a,c_⋆$ and set $v=(a+c_⋆)/2$, $tau=c_⋆-a$. The six continuous fields obey, in integral form along each ray,
$ (partial_t + partial_x) u_i = k(t) (u_(i') (t,1-x) - u_i (t,x)). $
The prime exchanges the two rays of a layer. Wherever classical derivatives exist, this gives $rho_0 v_t=tau_X$ and $tau_t + 2 k tau = G v_X$. The modulus is a transverse material parameter. Longitudinal pressure still follows the original equation of state.

== A contact sends two waves back
Let $a$ arrive from the left and $c_⋆$ from the right. Put $b=kappa/(1+kappa)$. Return $(1-b)a+b c_⋆$ to the left and $b a+(1-b)c_⋆$ to the right. Take $kappa=1$ at the gas–water contact and $kappa=p$ at the water–solid contact, with $p$ the solved contact pressure. Both sides have the same signed traction $tau=kappa (v_R-v_L)$. The two outgoing amplitudes sum to the incoming sum. The decrease in half the sum of squares is
$ b(1-b)(a-c_⋆)^2 = kappa (v_R-v_L)^2. $
At either exterior cut the incident ray returns unchanged. This gives zero shear traction and zero work there.

#verified("contact_laws", "scatter_mass", "scatter_energy")

#sc(35,[One temperature for five sources])
Use a reservoir of unit heat capacity per unit reference area, initially cold and instantaneously mixed. Write $A(t)$ for the cumulative longitudinal dissipation on the chosen branch. With arrival time $t_⋆$ and constant solid, water and gas front rates $r_s,r_w,r_g$ from the release,
$ A(t)=t r_s + min(t,t_⋆)r_w + max(0,t-t_⋆)r_g. $
The rate $r_s$ sums all solid fronts. The water shock stops at the gas. The transmitted gas shock starts at that instant.

== Accounting on every time slice
Let $M=sum_i integral_0^1 u_i dif x$ and $E=sum_i integral_0^1 u_i^2/2 dif x$. Define the reservoir temperature and the common relaxation rate by
$ theta (t) = A(t)+E(0)-E(t), quad k(t)=(1+beta min(1,max(0,theta (t))))/32. $
Here $0≤beta≤1$. Integrate the contact powers of Section 34 from zero to $t$ to get $H_d,H_i$ in spatial order. Integrate $k tau^2$ in normalized length and time once per layer. Add the gas and water integrals to obtain $H_f$. The solid contributes $H_s$.

#lead[Theorem 22.][Give the water the transverse velocity $P(y)=8y^2(1-y)^2$. Start with zero stress and with both other layers at rest. On either type of normal branch, $M=8/15$, $E(0)=32/315$ and
$ theta=A+H_d+H_f+H_s+H_i. $
All five terms are strictly positive at time one. Temperature increases strictly and remains below one. The cutoff never acts.]

To integrate the characteristic equations, slice each rectangle by $x-t$. The fundamental theorem on every segment and Fubini give the change between horizontal faces plus the net output at the ends. Apply this also to half the square. Paired source terms cancel in momentum and sum to $-k tau^2$ in energy. The boundary terms are the two contact powers. Adding Section 30's signed normal energy change to $E(1)-E(0)+theta (1)$ recovers the normal work supplied. With $Delta E_n$ the normal change and $W_n$ the boundary work, the combined identity is
$ Delta E_n + E(1)-32/315 + A(1)+H_d (1)+H_f (1)+H_s (1)+H_i (1)=W_n. $

At time $1/2$ both incident gaps are at least $3/8$ and the solid stress magnitude at entry exceeds $3/16$. At $t=y=1/4$ the water stress is at least $7/16$. Continuity gives positive integrals. Finally $A≤0.12$ and $E≥0$ keep the reservoir below saturation.

#verified("transport_balance", "conservation", "all_positive", "meter", "total_work")

#sc(36,[Existence and the effect of heating])
#lead[Theorem 23.][Fix any continuous axial input $A$, a ratio $0≤b≤1$ at the second contact, and $0≤beta≤1$. Every continuous initial profile $g$ of maximum magnitude at most $7/8$ satisfying the scattering rule at time zero generates exactly one continuous characteristic solution on the closed unit slab. Uniqueness holds on the slab for the prescribed input.]

On the space of continuous six-component fields with the uniform norm, cap a trial field at $±1$. Evaluate its source, then integrate along the characteristics from the prescribed initial values. There is at most one effective scattering in one unit of travel. At the corner the two descriptions agree by compatibility. The returned field is continuous and bounded by $7/8+1/8$.

For two capped fields at distance $e$, the energy difference is at most $6e$, hence the rate difference is at most $3e/16$. The source difference is bounded by
$ 2e/16+2(3e/16)=e/2. $
A convex scattering cannot enlarge the maximum error. The path lengths on either side of it add to at most one. Thus the map contracts by $1/2$. Its fixed point solves the equations without the field cap. Any solution has maximum $m≤7/8+m/8$, so uniqueness covers every solution in this class.

== A change inside the water
For the packet, compare $beta=1$ and $beta=0$ at the same pressure. Freezing the rate keeps all heat terms. Along $y=t$ for $1/8≤t≤1/4$ the heated solution has $u_3 (t,1-t)-u_2 (t,t)≥7/32$. Indeed, the two feet sample $P(1-2t)$ and $P(0)$. Each ray changes by at most $t/8$.

If both ray differences are uniformly bounded by $e$ there, the difference of the right-going sources is at least $7 A(1/8)/1024-e/16$. Integrating over this segment bounds the change by $2e$. Consequently
$ e ≥ 7 A(1/8)/16448 > 0. $

Use the time integral of $v$ for the transverse shift of each label. Together with the strictly ordered longitudinal placement this gives an injective three-dimensional placement. At sliding faces use the right trace for the label itself. The normal water level is unchanged by this transverse shift.

#verified("contraction", "response_unique", "feedback_gap", "moving_layers")

#sc(37,[Vorticity at the water shock])
Write $T=1/16$ and $X_⋆$ for the label where the incident shock is found at that time. The arrival bracket gives $-1< X_⋆/T < -2/3$. Thus $y_⋆=1+2X_⋆$ lies strictly inside the interval $[0.87,0.925]$ in the water. All backward paths from this interval stay inside the water until the initial slice.

#lead[Theorem 24.][For every gain in $[0,1]$, the current transverse velocity has one-sided derivatives $s$ and $s/J$ at the shock, where $s≤-1/16$ and the compressed stretch satisfies $0<J<1$. The downstream vorticity is strictly more negative. The five velocities at normalized labels $0.87,0.88,0.89,0.90,0.91$ determine both derivatives given the normal geometry.]

== Five readings give an exact derivative
Choose six labels $x_i$ in the interval. If $sum_i w_i P(x_i+a)=0$ for all real shifts $a$, this linear relation persists in both families of water rays while every shifted backward path stays in the layer. Indeed, a bound on the two weighted sums gives one eighth of that bound on their sources. The initial sums vanish. Iterating from $sum_i abs(w_i)$ makes the bound tend to zero.

Take the five Lagrange weights for a target $y$ and add weight $-1$ at $y$. Every translate of the initial quartic satisfies this relation. Therefore so does the velocity, which is differentiable throughout the open interval. In $q=100y-87$, with $L_j$ the cardinal polynomials at zero through four,
$ s = 200 sum_(j=0)^4 L'_j (100y_⋆-87) v(T,0.87+j/100). $

== Sign and compression
On $0.8≤y≤z≤0.99$, factoring the pulse difference gives
$ 0.075(z-y) ≤ P(y)-P(z) ≤ 4(z-y). $
On the shrinking interval $[0.8+t,0.99-t]$, each ray difference stays between $(z-y)/32$ and $5(z-y)$ until $T$. To see this, allow an additive error $r$ at both ends. The integrated source difference is at most $(5(z-y)+r)/128$. Substitution halves the allowance, starting from three. Taking a limit proves the claim. Finally $dif y/dif X=2$, and the two slopes of the normal placement are one and $J$.

#verified("water_slope", "water_linear", "measured_curl", "thermal_curl")

#sc(38,[Why the vorticity changes])
The five-point formula can lose precision when subtracting two close vorticities. A second identity reveals the sign and gives a smaller enclosure. It only needs the relaxation history and the normal wave.

#lead[Theorem 25.][Keep the same packet, contact pressure and longitudinal branch. For every $0<beta≤1$ the magnitude of each vorticity trace at $T$ is strictly larger than for $beta=0$. This holds on the direct branch and on every split branch.]

== The polynomial transported in the water
For continuous $k$, let $D,B,C,F$ start at zero and solve
$ D'=1-2k D, quad B'=D, quad C'=B-2k C, quad F'=C. $
The integrating factor is $exp(integral_0^t 2k(r) dif r)$. With $a=1$ for the right-going wave and $a=-1$ for the left-going wave, put
$ R_a (t,y) = P - a D P' + B P'' - a C P''' + 192 F. $
Differentiating on a line of speed $a$ gives $k(R_(-a)-R_a)$ because $P''''=192$. Initial values agree. On $t≤y≤1-t$ both characteristics stay inside the water. Their integral equations contract the maximum discrepancy by at least a factor of two. Thus these fields coincide with the actual rays there, including for a rate obtained from the whole three-layer solution.

Averaging cancels both odd terms. The last term has no spatial derivative. At the shock the upstream trace is exactly
$ s=2(P'(y_⋆)+B(T) P'''(y_⋆)). $

== The comparison uses the actual temperature
For positive gain, $theta (t)≥A(t)>0$ for $t>0$. Hence $k(t)>1/32$. For any $r<t$ the kernel
$ exp(-integral_r^t 2k(z) dif z) $
is strictly smaller than for the frozen rate. Integrating once gives a smaller $D$, and again a smaller $B$. At our label $P'''(y_⋆)=192y_⋆-96>0$. Thus $s$ decreases. Division by the common positive stretch preserves the strict inequality downstream. This argument does not order two nonzero gains.

#verified("water_local", "travelling_path", "memory_curl", "memory_lt", "stronger_curl")

#sc(39,[Field bounds without a reference flow])
#lead[Theorem 26.][Let $Phi$ denote the characteristic map of Section 36, including its cap on input values. For any continuous trial field $w$ with $norm(w-Phi(w))_infinity ≤ r$, the capped reconstruction has uniform error $e=2r$ or less. This includes the two distinct traces at each contact. An alternative bound is $2(z+d)$ for a trial bounded by one with exact scattering, uniform initial error $z$ and source defect $d$ along its rays.]

The first estimate follows by summing the contraction series. For the second, the maximum discrepancy $m$ satisfies $m≤z+d+m/2$. Both are continuum residuals. Sampling a defect at vertices alone would not justify either estimate.

#table(columns:(2fr,1fr,2fr,1fr),align:(left,right,left,right),
  [Observable],[Error],[Cumulative heat],[Error],
  [Transverse speed],[$e$],[Gas–water drag],[$2e$],
  [Shear traction],[$2e$],[Fluid relaxation],[$5e/2$],
  [Lateral position],[$t e$],[Solid relaxation],[$5e/4$],
  [Temperature],[$6e$],[Water–solid slip],[$2e$],
  [Rate],[$3e/16$],[Axial input],[$0$],
)
#caption[Table 12.][Bounds at fixed input and initial data. Heat errors are for time one. Compute the trial temperature using the prescribed initial energy. Each jump of paired rays has magnitude at most two, and its squared value has error at most $8e$.]

== Direct interval propagation on a mesh
For the computation we enclose the entire characteristic paths instead. Take equal space and time increments $h$. Each starting cell contains the full range of the initial quartic, including its maximum when present. Enclose a time strip by the hull of that cell and its predecessor, plus $[-h/8,h/8]$. At an entrance use scattered exit ranges. Integrate the resulting source intervals. A nodal path stays in one box. An interior cell needs two, while a crossing path needs separate bounds on its two legs.

For the difference of the two runs the margin is $h/4$. Write $Delta$ for the opposing ray minus the local ray. The source difference is
$ Delta (u_1-u_0)/32 + theta_1 Delta u_1/32. $
Here subscripts label the gain. This retains cancellation when the ranges of the individual states overlap.

#verified("reconstruction", "source_residual", "advance_cell", "thermal_source")

#sc(40,[What the grid resolves])
The direct run uses 400 cells per layer, 400 steps and outward rounding. The water shock is at $X_⋆≈-0.04725471$ at $T$. The upstream vorticity for gain one lies in $[-1.917155,-1.917107]$ and the downstream value in $[-2.094819,-2.094766]$.

#let bath = json("../records/reaction_result/thermal.json")
#let heat-names2 = ("Axial shock","Gas–water drag","Fluid relaxation","Solid relaxation","Water–solid slip")
#block(width:100%,height:145pt,above:13pt,below:3pt)[
  #let px(x) = 184pt + x*2.35pt
  #let tag(x,y,m,c:grey) = place(top+left,dx:x,dy:y,text(size:9pt,fill:c,m))
  #let mark(x,y,x1,y1,c,w) = place(top+left,line(start:(x,y),end:(x1,y1),stroke:w+c))
  #for x in (-20,0,20,40,60) {
    mark(px(x),20pt,px(x),123pt,if x==0 {ink} else {rule},if x==0 {1pt} else {.5pt})
    tag(px(x) - 4pt,127pt,str(x))
  }
  #tag(0pt,1pt,[Source],c:ink)
  #tag(137pt,1pt,[Thermal feedback − fixed rate],c:ink)
  #tag(352pt,1pt,[Difference × 10⁶],c:ink)
  #for (i,k) in channels.enumerate() {
    let y = 30pt + i*21pt
    let (a,b) = bath.heat_change.at(k)
    let lo = float(a)*1e6
    let hi = float(b)*1e6
    let color = if i==0 {ink} else if hi < 0 {rust} else {teal}
    tag(0pt,y - 5pt,heat-names2.at(i),c:ink)
    mark(px(0),y,px((lo+hi)/2),y,color.lighten(62%),4pt)
    mark(px(lo),y,px(hi),y,color,2pt)
    for x in (lo,hi) { mark(px(x),y - 4pt,px(x),y + 4pt,color,1pt) }
    let low = calc.floor(lo*100)/100
    let high = calc.ceil(hi*100)/100
    tag(352pt,y - 5pt,if i==0 {[0]} else {[#low to #high]},c:color)
  }
]
#caption[Figure 10.][Cumulative heat changes at time one in millionths. End marks enclose each difference. The normal shock is shared. Both bulk terms rise while both contact terms fall.]

== Resolving a much smaller effect
The five-point interval for the upstream vorticity change includes zero. Integrate $Z=D_0-D_1$ using $Z'=2(k_1-1/32)D_1-Z/16$. For any enclosed derivative range $I$ over a step, the increments of a variable and its integral lie in $h I$ and $h$ times the starting value plus $h^2 I/2$. We use $0≤D≤t$ and the whole time strip for $k_1$. Intersect the two estimates of the same derivative. Before intersection the five-point change spans $[-131.80,120.49] times 10^(-7)$.

In units of $10^(-7)$, feedback changes the signed vorticity by $[-3.955,-3.360]$ upstream and $[-4.322,-3.672]$ downstream. At time one the transverse velocity of the solid at the water rises by more than $0.00015498$. The full hot-run momentum range contains $8/15$ and the total energy residual lies inside $[-0.000800,0.000803]$ and contains zero.

Across the entire slab each heated ray has an interval width below 0.00866. At the final nodes the largest width is below 0.00029. The midpoint error is at most half the corresponding width. These bounds include the range of values within a cell when the requested point lies between nodes.

At $T$ the deformed mesh has 1,202 hexahedra. We integrate transverse velocity ranges over 25 steps. The two shift intervals are disjoint at each sliding face. The displayed chords and cell secants serve only for visualization. The one-sided vorticities above use the actual wave geometry.

Lean checks the real equations and interval rules. We test the integer code and endpoints separately. The next calculation adds a pressure load. The three-dimensional tank remains separate.

#verified("clock_step", "probe_difference", "coupled_thermal", "thermal_comparison")

#set text(size:12.7pt)
#set par(leading:9.6pt,spacing:11pt)
#sc(41,[Pressure work and the joint solution])
Let the shared reservoir move two opposing faces. Each carries a relative mass of $1/2$. Their additional velocities are $-q,q$ and the applied loads are $-pi,pi$. Denote the opening on one side by $a(t)=integral_0^t q(s) dif s$. This is a reduced mechanical coordinate. The longitudinal release, the five loss laws and the contact scattering parameters stay as in Sections 34–35.

Write $L=A+E(0)-E(t)$ for gross heat. Subtract the kinetic energy $K=q^2/2$ before computing either load or relaxation. With $C$ the projection onto $[0,1]$, set
$ theta=L-K, quad pi=C(theta)/16, quad q'=2pi, quad q(0)=0, quad k=(1+beta C(theta))/32. $

#lead[Theorem 27.][For every continuous input, gain, scattering ratio and compatible initial profile of Theorem 23, the six rays and $q$ have a unique continuous solution on the unit slab. For the packet and branch-dependent shock input of Theorem 22, the projection is inactive and all five heat inputs are positive at time one.]

== Why the same heat cannot be spent twice
#proof[Two prescribed inputs within $r$ in supremum norm give a ray difference $m≤m/2+r/16$, since the change in rate at fixed rays is at most $r/32$ and each jump is at most two. Thus $m≤r/8$. The energy difference is at most $6m$, giving a bound $7r/4$ on the temperature difference. For a trial speed $w$, solve Theorem 23 with input $A-C(w)^2/2$. This input is nonexpansive in $w$. Integrating $C(theta)/8$ gives a contraction of factor $7/32$. Its output lies in $[0,1/8]$, as does every solution.]

For the packet, $L$ increases from zero and stays below one. Thus $0≤q≤t L/8$ and $127 L/128≤theta≤L$. The initial packet and the common rate window still give the strict losses. The two half masses have zero net relative momentum. Their combined power is $(-pi)(-q)+pi q=2 pi q$. Since $q(0)=0$, the pressure work $W=integral_0^t 2 pi q dif s$ equals $K$. At time one,
$ Delta E_n+Delta E+K+(A+H_d+H_f+H_s+H_i-W)=W_n. $
This balance charges only the relative masses for the extra work. It does not re-evaluate the full continuum kinetic energy on displaced layers.

#verified("response_input", "update_contracts", "cycle_unique", "coupled_piston")
#verified("piston_meter", "pressure_motion", "pressure_work", "piston_energy")

#sc(42,[The effect on both vorticity traces])
Compare two experiments at the same $0<beta≤1$. Let subscript zero denote the heated run with the faces held at their base positions. The other run uses the pressure law of Section 41. Each follows the same release branch. This comparison differs from the change of gain in Section 38.

#lead[Theorem 28.][At every $0<t≤1$ the rate falls by a positive amount,
$ frac(beta K(t),128) ≤ k_0 (t)-k(t) ≤ frac(7 beta K(t),128). $
At time $T=1/16$, the magnitude of the spatial vorticity decreases strictly on both sides of the moving water shock.]

#proof[Stop the input estimate at time $t$. Extend each past ray field constantly in time after $t$ to take the supremum and use only characteristics ending by $t$. Since $q$ is increasing, the past input difference is bounded by $K(t)$. Thus $abs(E(t)-E_0 (t))≤3K(t)/4$. The direct subtraction of $K(t)$ outweighs the energy variation in either direction. The bounds follow by multiplying by $beta/32$.]

== Both the field and its spatial scale change
The smaller rate increases the positive response integral $B$ in Section 38. Because $P'''(y_⋆)>0$, the two material slopes obey $s_0<s≤-1/16$. Add $a(t) max(-1,min(1,1+4X))$ to the base axial placement. A nondecreasing correction preserves strict order. The three-dimensional map including the transverse displacement stays injective. The added stretch within the water is $4a(t)$.

The liquid spans $-1/2≤X≤0$. Its left and right traces move by $-a(t)$ and $a(t)$. A material shock label $X_⋆$ at the probe therefore moves from $X_⋆$ to $X_⋆+(1+4X_⋆)a(T)$. At $T$, set $a=a(T)$ and let $H$ equal one upstream and $J$ downstream. Inverting the two affine pieces gives traces $s/(H+4a)$ at the displaced shock. Both remain negative. The change towards zero satisfies
$ 0 < frac(-4s a,H(H+4a)) < s/(H+4a) - s_0/H . $
The first bound is the contribution from geometry alone. It survives overlap of separately calculated trace intervals. The shock label is fixed by the base release. No claim is made that this modified placement satisfies the original nonlinear normal momentum equation.

#verified("input_prefix", "rate_drop", "material_curl_drop", "shifted_curl")
#verified("spatial_curl_drop", "piston_comparison")

#sc(43,[What remains ambiguous])
== A solver error and a choice of branch
Let a continuous trial speed in $[0,1]$ have defect $r$ in its integral equation. Let a continuous trial block have defect $e$ in the characteristic map with this trial input. Evaluate the temperature in the speed equation on the capped trial rays. Both defects must bound the whole slab.

#lead[Theorem 29.][On a specified branch the speed error $d$ and capped ray error $m$ satisfy
$ d ≤ (32r + 48e)/25, quad m ≤ (4r + 56e)/25. $
Across admissible branches even exact solves can disagree on the solid contact position.]

#proof[At fixed trial speed Theorem 26 costs at most $2e$. Changing the speed costs at most $d/8$. Thus $m≤2e+d/8$. The temperature error is bounded by $d+6m$, so $d≤r+(d+6m)/8$. Elimination gives the stated constants.]

For the second assertion take the direct and lowest split branches. Their initial normal traces as measures, placements, shear packet and initial relative speeds agree. Denote the positive difference of base contact speeds by $D$. After impact, the gas and fan displacements still sum to the same base motion of the solid face. The added opening satisfies
$ frac(127 r_s t^3,6144) ≤ a(t) ≤ t^2/16. $
For the lower bound integrate $theta≥frac(127r_s t,128)$ twice with the mass factor. The upper bound uses $q≤t/8$. At $t=min(1,8D)$ the gap in contact positions is at least $D t/2$. Any single prediction therefore incurs error at least $D t/4$ for one branch. Imposing the strict shock rule of Theorem 14 changes the class being compared.

#verified("joint_bound", "cycle_residual", "contact_trace", "stroke_lower", "shift_size")
#verified("contact_uncertainty", "piston_ambiguity")

== Relation to other moving boundaries and shocks
#let cite-two(no,body) = block(above:6pt,below:5pt,width:100%,tight(
  grid(columns:(25pt,1fr),[#head("["+str(no)+"]")],body)))
#cite-two(10)[V. Mácha et al., #link("https://arxiv.org/abs/2109.11096")[arXiv:2109.11096]. Their weak existence result couples a conducting fluid to a thermoelastic shell with a moving boundary. Here only one relative coordinate exchanges work with a mixed reservoir.]
#cite-two(11)[E. Chiodaroli and O. Kreml, #link("https://arxiv.org/abs/1704.01747")[arXiv:1704.01747]. Their nonuniqueness construction concerns multidimensional isentropic Euler flow. The ambiguity above instead follows from the two explicitly constructed solid release patterns.]

#sc(44,[The pressure calculation])
On the direct branch with $beta=1$, divide each layer and the unit time interval into 400 parts. Intersect two bounds for $L$ on each time strip, one from the ray energy and one from all five heat inputs. Deduct a bound for $K$ before advancing the rays. For $theta in [l,r]$ throughout a step of length $h$,
$ Delta q in h [l,r]/8, quad Delta a in h q(t) + h^2 [l,r]/16 . $
We also integrate $2 pi q$ independently using the endpoint speeds.

#let piston = json("../records/reaction_result/piston.json")
#block(width:100%,height:127pt,above:9pt,below:2pt)[
  #let tag(x,y,m,c:grey) = place(top+left,dx:x,dy:y,text(size:9pt,fill:c,m))
  #let mark(x,y,x1,y1,c,w) = place(top+left,line(start:(x,y),end:(x1,y1),stroke:w+c))
  #for (i, key) in ("shift","kinetic").enumerate() {
    let x0 = 22pt + 231pt*i
    let px(t) = x0 + t*187pt
    let top = (0.0016,0.000014).at(i)
    let py(v) = 101pt - 73pt*v/top
    tag(x0,0pt,([Extra displacement per face × 10³],[Energy of relative motion × 10⁶]).at(i),c:ink)
    for v in (0,0.5,1) {
      mark(x0,py(v*top),px(1),py(v*top),rule,0.5pt)
      tag(x0 - 17pt,py(v*top) - 5pt,str(v * (1.6,14).at(i)))
      tag(px(v) - 2pt,106pt,str(v))
    }
    let hit = px(float(piston.impact_time.first()))
    mark(hit,22pt,hit,101pt,rust,.7pt)
    tag(hit - 9pt,12pt,[hit],c:rust)
    for k in (0,1) {
      let points = piston.history.enumerate().map(((j,b)) => (px(j / piston.cells),py(float(b.at(key).at(k)))))
      for j in range(0,piston.cells,step:2) {
        let (x,y) = points.at(j)
        let (u,v) = points.at(j+2)
        mark(x,y,u,v,(teal,ink).at(k),.85pt)
      }
    }
  }
]
#caption[Figure 11.][Lower and upper bounds at alternate time nodes. The vertical mark indicates the arrival of the base water shock. Curves between nodes guide the eye.]

#table(columns:(1.15fr,1fr,1.12fr,1fr),align:(left,right,left,right),
  [At time one],[Enclosure],[At time one],[Enclosure],
  [Shock heat],[$[.02937,.02938]$],[Fluid loss],[$[.00182,.00194]$],
  [Gas–water drag],[$[.02470,.02506]$],[Solid loss],[$[.00047,.00050]$],
  [Water–solid slip],[$[.02448,.02484]$],[Extra load],[$[.00505,.00511]$],
  [Remaining heat],[$[.08086,.08165]$],[Displacement],[$[.00149,.00153]$],
)
#caption[Table 13.][Amounts per reference area and opening per face. All quantities are dimensionless. The work defect is within $4.44 times 10^(-7)$ and the total residual within $8.03 times 10^(-4)$. Both intervals contain zero.]

== From field boxes to observable errors
At $T$, the decrease in vorticity magnitude exceeds $1.1278 times 10^(-6)$ upstream and $1.3465 times 10^(-6)$ downstream. The kinetic cost places the rate drop at time one in $[0.9948,7.1796] times 10^(-7)$.

The full space-time boxes give midpoint radii below $0.004326$ for transverse speed and $0.008652$ for traction. The velocity is a half-sum, while the stress is a difference of two rays. These radii come from interval propagation, independently of the residual theorem. Lean checks the real estimates. Separate tests cover the numerical implementation.

#verified("piston_floor", "piston_step", "piston_work_step", "work_feedback")

#sc(45,[A reversal of the free surface])
Consider the direct release $D$ and any split release $S$ of Section 22. They start from the same normal traces, placement, water pulse and zero extra velocity. Allow a different relaxation gain in each run. Let $Y$ denote the axial position of the gas–water interface at time one and $Y_0$ its value with the additional masses held fixed.

#lead[Theorem 30.][For all intermediate stretches in $[0.600,0.601]$ and all pairs of gains in $[0,1]^2$,
$ Y_(0,D)-Y_(0,S)>14 times 10^(-6), quad Y_S-Y_D>28 times 10^(-6). $
For any common prediction $z$, at least one of $abs(z-Y_S),abs(z-Y_D)$ exceeds $14 times 10^(-6)$.]

== Controlling two different relaxation histories
The base bounds give $Y_(0,D)-Y_(0,S) < 18.15 times 10^(-6)$. The shock loss rate before impact is at least $0.008$ larger on $D$. Gas impact affects at most half the elapsed interval and changes accumulated shock heat by between $-0.00064t$ and $0.00128t$. Hence
$ A_D-A_S ≥ 0.006t, quad A ≤ 0.035t, quad L ≤ 0.137, quad K ≤ 0.00015t. $
In particular $0.03125 ≤ k ≤ 0.03555$. Each ray is bounded by $0.625$ in magnitude. Compare to the constant solution $1/4$ of the homogeneous transport problem. The initial discrepancy is at most $1/4$ and the source magnitude at most $1.25 times 0.03555 < 0.045$. The paired jump is thus at most $0.59$ anywhere.

#proof[Let $m$ be the sup distance of the two ray fields and $m(t)$ the distance on a time slice. The source difference is at most $0.072m+0.0026$ by the jump bound and $abs(Delta k)≤0.0043$. The change in scattering ratio is at most $0.00003$. Tracing through at most one scattering yields
$ m(t)≤0.00006 + t(0.072m+0.0026) ≤ 0.00006+0.00281t, $
where the last inequality follows by taking the supremum first. Each stored energy is at most $32/315$. Integrating $abs(a+b)/2≤2.5(a^2+b^2)/2+0.1$ over the six rays yields $abs(Delta E)≤1.11m(t)$. Subtraction now gives
$ theta_D-theta_S ≥ 0.0026t-0.00012. $
Integrate twice with factor $1/8$. The excess opening on $D$ is at least $0.0000466$, exceeding the base lead by more than $0.000028$. Use the triangle inequality for the final claim.]

#verified("independent_drives", "branch_rays", "slice_energy", "heat_advantage")
#verified("opening_gap", "surface_reversal", "reversed_observation")

#sc(46,[Can one reading identify the wave pattern?])
The direct wave generates more shock heat and drives a larger opening. The surface ends up further to the left. A sensor using a threshold calibrated with the work term suppressed would see the wrong ordering. We quantify the separation without evaluating the solution at a preferred gain.

#let orders = json("../records/reaction_result/piston_order.json")
#block(width:100%,height:121pt,above:10pt,below:2pt)[
  #let tag(x,y,m,c:grey) = place(top+left,dx:x,dy:y,text(size:9.5pt,fill:c,m))
  #let mark(x,y,x1,y1,c,w) = place(top+left,line(start:(x,y),end:(x1,y1),stroke:w+c))
  #let px(x) = 97pt + (x + 300)*0.94pt
  #tag(97pt,0pt,[Surface difference at time one   /   direct minus split, in millionths],c:ink)
  #for z in (-300,-250,-200,-150,-100,-50,0,50) {
    mark(px(z),20pt,px(z),93pt,if z == 0 { ink } else { rule },if z == 0 { 1pt } else { .5pt })
    tag(px(z) - 8pt,98pt,str(z))
  }
  #for (i,v) in (orders.without_work.direct_minus_split,orders.with_work.split_minus_direct).enumerate() {
    let (lo,hi) = if i == 0 { (float(v.first())*1e6,float(v.last())*1e6) } else { (-float(v.last())*1e6,-float(v.first())*1e6) }
    let y = 37pt + i*39pt
    let c = (teal,rust).at(i)
    tag(0pt,y - 5pt,([Work off],[Work on]).at(i),c:c)
    mark(px(lo),y,px(hi),y,c,6pt)
    for x in (lo,hi) { mark(px(x),y - 7pt,px(x),y + 7pt,c,1.1pt) }
    tag(if i == 0 { px(-110) } else { px(-176) },y - 6pt,
      ([+14.51 to +21.27],[−274.63 to −192.54]).at(i),c:c)
  }
]
#caption[Figure 12.][One common scale for both signs. The split stretch and both gains range over their full intervals. The two bars enclose differences of independent bounds, so their endpoints may be unattainable.]

#table(columns:(1fr,1.55fr,1.55fr),align:(left,right,right),
  [Extra work],[Direct surface],[Split surface],
  [Off],[$[-.52894992,-.52894991]$],[$[-.52897118,-.52896442]$],
  [On],[$[-.53047130,-.53044168]$],[$[-.53024915,-.53019667]$],
)
#caption[Table 14.][Outward limits from the 400-step calculation. We use both solid fronts throughout the split run, including after the water shock hits the gas.]

== Resolution of the sign
At 32 steps, the split position minus the direct position lies between $-135.19$ and $605.44$ millionths. That numerical interval includes zero. With 64 steps the interval is $[45.99,422.18]$ millionths. At 400 steps the lower bound reaches $192.54$ millionths. Refining the grid narrows the enclosure in these tests. Even at infinite resolution, uncertain parameters can leave a nonzero range.

== Exclusion with a bounded reading error
Each trial gives a closed interval. Keep a branch when its interval meets the reading interval $[z-e,z+e]$. If $2e$ is smaller than the distance between the trial intervals they cannot both survive. Theorem 30 gives a grid-independent exclusion radius of $0.000014$ for the exact families. The numerical boxes give a sufficient condition $e<0.000096273$ for the stored interval test.

For example, with error $0.00009$ a reading of $-0.53045$ leaves only the direct branch. A reading of $-0.53035$ excludes both. Both readings are synthetic. An intersection alone proves neither attainability nor the validity of the reduced dynamics. The test presumes that the physical system follows one of the two specified patterns.

#sc(47,[Joint errors in the field and the work])
#lead[Theorem 31.][Keep the base release fixed. With the continuous reconstruction and the two residuals $r,e$ of Theorem 29, put
$ D=(32r+48e)/25, quad M=(4r+56e)/25, quad B=M+D/6. $
The additional speed and ray errors are at most $D,M$. For every material label the axial and shear position errors are at most $t D,t M$ respectively. The third coordinate is unchanged. The true pressure work differs from half the squared trial speed by at most $D$.]

#proof[The work equals $K$ and both speeds lie in $[0,1]$. The shape has magnitude at most one. Integrate the velocity errors and use $abs(Delta E)≤6M$. This bounds the residual heat error by $D+6M$, load error by $(D+6M)/16$ and relaxation error by $3B/16$. Use $B≥M$ in the heat estimates of Section 39. In the order shock, drag, fluid, solid and slip, the resulting terminal bounds are
$ 0, quad 2B, quad 5B/2, quad 5B/4, quad 2B. $
The first zero requires the identical imposed normal input.]

#verified("shifted_error", "bath_error", "piston_reconstruction")

== A direct calculation between time nodes
We also compute errors without a continuous trial. On a step $[s,t]$ each of the five cumulative heats, $L,q,a,K$ increases weakly. The surface decreases. At every intermediate time the remaining heat lies in $[L(s)-K(t), L(t)-K(s)]$. The solid contact lies in $[c t+a(s), c s+a(t)]$ for base contact speed $c<0$. These bounds require no monotonicity assumption on either the contact position or the remaining heat.

#table(columns:(1.2fr,1fr,1.25fr,1fr),align:(left,right,left,right),
  [Output],[Radius],[Output],[Radius],
  [Shock heat],[36.77],[Surface],[127.41],
  [Gas–water drag],[174.00],[Solid contact],[100.72],
  [Fluid loss],[57.11],[Opening per face],[20.56],
  [Solid loss],[10.93],[Kinetic energy],[0.261],
  [Water–solid slip],[172.73],[Remaining heat],[441.87],
)
#caption[Table 15.][Maximum errors in millionths about the midpoint of each step enclosure. These cover the full unit interval for the 400-step direct run with gain one, including the step containing impact. The terminal intervals in Table 14 use the final nodes alone.]

#verified("heat_grows", "piston_window", "reading_radius")
#mini[The bounds concern the specified layered system. The three-dimensional tank uses a separate discretization. No error estimate for an arbitrary moving three-dimensional shock follows from this reduction.]

#sc(48,[A front with a returning wave])
The shock path in Section 47 was prescribed independently of the heat reservoir. We now solve for that path. A stress source inside a solid draws work from heat. Its signal catches the shock, and the shock sends a signal back. We use a different column so that the two wave families can be followed exactly.

== The material coordinate
Per unit area, let $x$ increase with mass from solid $[-1/2,0]$ through water $[0,1/2]$ to gas $[1/2,1]$. Set $R(x)=x+max(x-1/2,0)$. This gives the gas twice the reference length per mass of water. Write $Y$ for position, $v=Y_t$, $E=R'-Y_x$ for compression. For the longitudinal #link("https://faculty.washington.edu/rjl/riemann_book/Nonlinear_elasticity.html")[elasticity system] of Ketcheson, LeVeque and del Razo, our sign convention gives
$ E_t+v_x=0, quad v_t+p_x=0. $
In the solid use $p=E$. Both fluids have the same law in mass units. With $h=1/8$, the branches $p=c^2 E$ and $p=E-h$ meet at $E_∗=h/(1-c^2)$. Use the softer branch up to $E_∗$. Take $c=1/2$ unless otherwise specified. This choice transmits the front through the water surface without reflection there. The material ahead has zero longitudinal velocity and compression. Nominal sound speeds in the undeformed water and gas are $c$ and $2c$. The front speeds are respectively $D$ and $2D$, so the reference factors cancel in the local Mach number.

#lead[Theorem 32.][Prescribe any continuous incident invariant $a=(v+p)/h$ in $[2,4]$ as a function of $r=t-x$. Among continuous single fronts from zero, differentiable in the interior, the jump conditions uniquely determine position. They determine the speed and the returning trace at interior times.]

#proof[At the front let $b=(v-p)/h$. Eliminate $v,p$ from $v=D(h+p)$ and $p=D v$. This gives
$ D=a/(1+a), quad b=a/(1+2a), quad F(r)=integral_0^r a(z)dif z. $
Along a candidate $S$, the derivative of $r+F(r)$ with $r=t-S(t)$ is one. Its initial value is zero. Thus $S=F(r)$ at the unique root $r+F(r)=t$. The inverse is differentiable even for merely continuous data.]

#verified("incoming_identity", "unique_jump", "front_tracks", "capture", "specified_mach")
#mini[Here $4/3≤D/c≤8/5$. At an individual jump any Mach number $M>1$ is possible by choosing $c=D/M$. That choice changes the law. It gives no arbitrary-Mach theorem for a fixed medium.]

#sc(49,[Balances across a moving shock])
Let $r_n (s)$ invert $r+n F(r)=s$ and put $B(s)=F(r_2 (s))$. The incident ray at $(t,x)$ is $a(t-x)$ and the return ray is $B'(t+x)$. Indeed $B'=a(r_2)/(1+2a(r_2))$. Along the front $r_2 (t+S)=r_1 (t)$.

== Two continuous primitives
On the compressed side and in the solid to the right of the source, use
$ Y-R=h/2 (F(t-x)+B(t+x))-h max(0,x), $
$ Phi=h/2 (B(t+x)-F(t-x)). $
Both expressions vanish at the front. Continue them by zero beyond it. Differentiating on each smooth piece gives $Y_t=v$, $Phi_x=v$ and $Phi_t=-p$. In particular the normal traces match at the solid contact. No derivative of the incident invariant is needed.

#lead[Theorem 33.][On any rectangle of this right-hand solution with $s≤t$ and $0≤s$, both balances of Section 48 hold in integrated form. For a spatial interval $[l,r]$, let $N$ integrate $v^2/2+W(E)$ there, $W(E)=integral_0^E p(z)dif z$. Then
$ N(t)-N(s)+ integral_s^t (p v(r)-p v(l)) dif tau
  +integral_s^t bold(1)_(l≤S<r) L dif tau =0, $
where $L=D h (E_("back")-E_∗)/2>0$ uses the compression trace just behind the front.]

#proof[Slice the two primitives horizontally and vertically. A fixed particle has at most one crossing, since $S$ is strictly increasing. Splitting at that point gives the two integral identities. The stiff fluid has $W=p^2/2+h^2/6$, whereas the solid has $W=p^2/2$. Cutting the energy integral at $S$ gives the loss $p v-D(v^2/2+W)=L$. The contact terms cancel. Subtract the losses to the right of the two interval endpoints.]

#verified("rectangle_balance", "material_law", "front_law", "rectangle_energy")
== An input for the thermal calculation
The cumulative shock heat through time $t$ is
$ A(t)=integral_0^(r_1 (t)) G(a(z)) dif z, quad G(a)=a/256 (a-a/(1+2a)-2/3). $
Indeed $dif t=(1+a)dif r$ along the front. Each increment is assigned to the material crossed during that time.

#sc(50,[Work inside the solid])
Put the driving sheet at $x=-ℓ$ with $ℓ=1/5$. Fix a continuous base signal $2≤a_0≤3$, gain $0≤g≤1$ and a trial thermal history $w$ on $[0,1]$. Write $C(z)=min(1,max(0,z))$ for clipping. Set
$ delta(t)=g C(t) C(w(C(t))), quad I(t)=integral_0^t delta(z)dif z. $
Thus $I=0$ at negative arguments. The signal on the right and its primitive are
$ a(r)=a_0 (r)+delta(r-ℓ), quad F(r)=F_0 (r)+I(r-ℓ). $
The initially imposed wave and the incoming boundary signal remain fixed as $g$ varies. The new wave travels for time $ℓ$ before reaching water.

== What can reach the sheet?
Let $B_0$ denote the return built from $a_0$. At the sheet $t+x=t-ℓ≤4/5$. Since $r+2F(r)≥5r$ for positive $r$, its returning foot lies below $ℓ$. Therefore $B$ and $B_0$ and their derivatives agree there. The return from the original impact is present. A change to the shock has insufficient time to travel back to the sheet in this experiment.

#lead[Theorem 34.][On the left of the sheet the displacement is
$ h/2 (F_0 (t-x)+B_0 (t+x)+I(t+x+ℓ)). $
Displacement and normal velocity agree across the sheet. The right pressure exceeds the left pressure by $h delta(t)$. If $P=h delta(t)v(t,-ℓ)$ then $0≤P≤delta/20$. The placement satisfies $Y(t,y)-Y(t,x)≥5(y-x)/8$ for $y≥x$.]

#proof[At the sheet the right-going addition to $F$ equals the left-going addition to $B_0$. They contribute equally to velocity and oppositely to pressure. The invariant bounds give the power estimate. On either side the compression is at most $3/8$. Split at the sheet and use the monotonicity of $R(x)-x$ to get the placement bound.]

#verified("ret_cut", "sheet_displacement", "sheet_velocity", "sheet_force", "material_lower")
#mini[The solid has an initial wave. For the ramp of Section 54, the reference labels $-0.5$ and $-0.2$ start at positions $-0.448046875$ and $-0.1796875$.]

#sc(51,[Closing the heat and work balance])
Carry the six transverse rays and scattering laws of Section 34 to the new masses. In a layer ending at $x_e$ put $y=2(x_e-x)$. Write $u_+, u_−$ for the even ray at $y$ and odd ray at $1-y$. Transverse velocity is $u_++u_−$ and the momentum flux is $(u_− - u_+)/2$. The transverse energy per mass is $u_+^2+u_−^2$. Its integral is the same ray energy $E_T$ as in Section 35 because $abs(dif x)=dif y/2$.

Use the pressure ratio $b$ of a chosen release branch solely to calibrate scattering. Define $W_d=integral_0^t P dif tau$ and drive the transverse problem with $A-W_d$. For a trial $w$, solve the rays with this input and return
$ Psi(w)=A-W_d+E_T (0)-E_T (t). $
At the fixed point $w=Psi(w)$ the relaxation rate is $(1+beta C(w))/32$.

#lead[Theorem 35.][For any scattering ratio, gain and $beta$ in $[0,1]$ and compatible initial data of Theorem 23, the closed characteristic system has a unique solution on $[0,1]$. For the water packet of Theorem 22 and the calibrated ratio, $0.00133 t≤w(t)≤0.12$. All five terminal heats are positive. If $N$ is the total normal energy and $Q$ the net work at the left boundary, then
$ w+W_d=A+H_d+H_f+H_s+H_i, $
$ N(t)-N(0)+E_T (t)-32/315+w(t)=Q(t). $]

#proof[For two trial histories at distance $d$, the front error is at most $d/3$. The shock heat and power change by at most $0.07d$ and $0.05d$. Thus the input change is at most $d/8$. The response estimate gives a contraction factor $7/32$. For the packet, gross heat is between $0.0014t$ and $0.12$, and at least 95 percent remains. Apply the strict shear loss estimates and the positive shock loss. Adding the two normal inventories gives $Delta N + A=Q+W_d$. Eliminate the work using the thermal equation.]

#verified("feedback_contracts", "run_exists", "run_unique", "source_balance", "five", "hot")
#mini[The heat reservoir has unit capacity and is spatially uniform. It does not resolve conduction or temperatures in individual phases.]

#sc(52,[What moves when the drive is enabled])
Compare the solution with one that has the same incoming signal, initial packet, calibration and $beta$, but no drive. Let $Delta$ denote the driven value minus its undriven counterpart. At mass labels 0 and $1/2$ we observe the solid contact and the water surface. At time one the shock is already in gas.

#lead[Theorem 36.][For every base signal and calibrated packet of Sections 50–51 the terminal advances satisfy
$ Delta S ≥ 1.1 times 10^(-8) g, quad Delta Y(1/2)≥7.4 times 10^(-7) g, $
$ Delta Y(0) ≥ 1.4 times 10^(-5) g. $
The outgoing shock changes even though the two runs send in the same invariant at the solid boundary.]

#proof[The remaining heat gives $delta(t)≥0.00133 g t^2$. Hence $I(z)≥0.00133 g z^3/3$ on the slab. Increasing the primitive decreases each inverse clock and increases both $S$ and $B$. At time one, the unforced foot satisfies $r≥1/4$, so $r-ℓ≥1/20$. The driven clock grows by at most five times the change of its argument. Thus the foot moves earlier by at least $I(1/20)/5$. In the displacement formula the two labels gain at least $I(0.3)/16$ and $I(0.8)/16$. The nonnegative return contribution may be dropped.]

#verified("driven_lower", "advanced_front", "surface_gain", "coupled_column")
== Vorticity at the moving front
At $t=1/16$ take $X=S(t)$, $a=a(t-X)$, $J=1-h-h(a-b)/2$ with $b=a/(1+2a)$. The water label of this front in the ray coordinates is $1-2X$. The packet cone contains a neighborhood of that label. Let $s$ denote the derivative of transverse velocity in the mass coordinate there.

#lead[Theorem 37.][At this front $s≥1/8$. The one-sided spatial derivatives of transverse velocity are $s$ ahead and $s/J>s$ immediately behind.]

#proof[Differentiate the packet in the cone. The axial placement has one-sided slopes 1 and $J$ with $0<J<1$. Continue the compressed-side map locally, invert it and restrict the inverse to the physical side. Apply the chain rule.]

#verified("cross_probe", "compression_factor", "spatial_traces", "dynamic_curl")
#mini[This early trace precedes the arrival of the additional normal wave in water. It tests shock compression of an existing shear gradient. It cannot establish a later change of vorticity caused by the drive.]

#sc(53,[Errors at all material labels])
Let $z$ be any continuous trial reservoir on the slab and $V$ a continuous six-ray trial. Form $a_z$ and the associated shock and sheet work by the same two clocks. Use $A_z-W_(d,z)$ to evaluate the ray map $Phi_z$ of Section 39. Cap the trial rays at unit magnitude to obtain $V_c$. Two computable residuals suffice if one encloses them over the entire domain,
$ norm(V-Phi_z (V))_oo≤e, $
$ norm(z-(A_z-W_(d,z)+E_T (0)-E_T (V_c)))_oo≤r. $

#lead[Theorem 38.][Put $D=32(r+12e)/25$. The temperature error is at most $D$, and the uniform ray error relative to $V_c$ is at most $D/64+2e$. At every time on the slab the following errors are bounded simultaneously.]
#table(columns:(1.4fr,1fr,1.5fr,1fr),align:(left,right,left,right),
  [Quantity],[Bound],[Quantity],[Bound],
  [Front label],[$D/3$],[Shock heat],[$0.07D$],
  [Power],[$0.05D$],[Position at any $x$],[$g D t^2/32$],
)
#caption[Table 16.][The placement estimate covers every mass label from $-1/2$ to 1 even if only one of the two fronts has passed that label. Both runs use the same reference position.]

#proof[For the exact response to $z$, the ray residual contributes at most $2e$ to the rays and $12e$ to the returned reservoir. Thus the thermal error $d$ obeys $d≤(7/32)d+12e+r$. Apply the response and clock estimates. The integral of the drive error up to $s≤t$ is at most $g d t^2/2$. In a return clock the inverse has Lipschitz constant $1/5$. Over the column the returning foot minus the delay is at most $t$, giving a return primitive error at most $g d t^2/10$. The displacement has the factor $1/16$. Taking its positive part cannot enlarge the difference. The left segment has only the integrated drive error.]

#verified("residual", "move_positive_part", "motion_time_error", "column_error")
== Direct grid reconstruction
For each time cell, enclose the true reservoir throughout the step. Use the linear interpolant of the two recorded nodal midpoints as $z$. Every trial value is a convex combination of these midpoints. Thus their largest distance to either end of the step interval bounds the cell error. In the driven run of Section 54 the maximum over all cells is below $5.270 times 10^(-4)$. Applying the placement estimate directly to this distance bounds the axial error by $1.647 times 10^(-5)$ for every label. Here the approximate position evaluates the exact clocks of $z$. A bilinear trial of the ray nodal midpoints likewise gives a maximum error below $0.008082$ by checking all four corners against each space-time box.

== What the bound does not measure
The longitudinal stress and velocity have jumps. A small error in the arrival time can leave a full jump between point values. A uniform displacement bound alone gives no uniform control of those two fields. The numerical example below uses direct intervals instead of assuming bounds on residuals between samples.

#sc(54,[Following the clocks on a grid])
Use $a_0 (r)=2+C(r)/4$, $g=beta=1$ and the direct scattering ratio. Repeat with $g=0$. The sheet sees the same initial wave in both experiments. Each solve encloses the whole time step prior to reading a point value. The interval calculations in Sections 54–55 use Python independently of the Lean checks.

== Finding the moving front
For $0≤r≤1$, $F_0 (r)=2r+r^2/8$. Invert $r+n F_0 (r)$ using the positive root of a quadratic. For the driven clock enclose each inverse by starting with the interval from zero to the undriven root and intersecting with the image
$ r arrow.r K_n^(-1) (s-n I(r-ℓ)), quad K_n (r)=r+n F_0 (r). $
 Each pass retains every possible root. The implementation takes five passes. Since $r_1 (t)≤t/3$, any required drive at $r_1 (t)-ℓ$ is already known. To integrate the shock heat accurately, store only the correction to the exact unforced primitive. With $q(a)=a^2/(1+2a)$ the remaining elementary integral is
$ integral_0^r q(a_0 (z))dif z=3r/4+r^2/16+ln(1+r/10)/2. $

#table(columns:(1.6fr,1.35fr,1.35fr),align:(left,right,right),
  [Reading],[Drive enabled],[Change],
  [Impact time],[$[.74621120,.74621122]$],[$[-4.43,-3.65] times 10^(-8)$],
  [Shock label],[$[.67117273,.67117284]$],[$[.744,.844] times 10^(-6)$],
  [Water surface],[$[.53959645,.53959705]$],[$[6.76,7.37] times 10^(-6)$],
  [Solid contact],[$[.15848840,.15850405]$],[$[614,631] times 10^(-6)$],
)
#caption[Table 17.][400 cells per ray. Impact solves $F(r)=1/2$, $t=r+1/2$. Positions are at time one. In gas the spatial shock position equals $2S-1/2$, so its change is twice the change of label.]

At the early crossing the two spatial slopes of Theorem 37 lie in $[3.4511,3.4513]$ and $[4.4548,4.4551]$. The terminal mesh uses 1,201 hexahedra, a front cut at the midpoint estimate and separate contact vertices. Conversion radii cover the reported samples. They exclude interpolation between vertices.

== Independent inventories
On the right of the sheet, the incoming contribution to normal energy is $h^2/4$ times the integral of $a^2$ from $r_1 (t)$ to $t+ℓ$. In the outgoing integral substitute $s=r+2F(r)$. This gives $q(a)$ between $r_2 (t-ℓ)$ and $r_1 (t)$. Add the compressed material offset $h^2 S/6$ and the two squared waves on the left of the sheet. This volume calculation uses no work or heat readings.

#mini[Net boundary work depends on both incoming and returning waves. It can differ even though the imposed incoming data agree.]

#sc(55,[Separating five small changes in heat])
Subtracting independent 400-cell bounds for drag gives an uncertainty of about $0.00035$. The change itself is about $9 times 10^(-9)$. To resolve it, evolve the difference of the six rays with the same boundary scattering. Denote a driven ray jump by $j$, its unforced value by $j_0$ and the rate difference by $Delta k$. Use the exact identities
$ Delta(k j)=k_0 Delta j+j Delta k, $
$ Delta(k j^2)=k_0 Delta j (j+j_0)+j^2 Delta k. $
The rate difference uses the shock heat difference minus the extracted work and the shear energy difference, multiplied by $beta/32$. Factor the energy difference into a sum times a difference as well. For a whole step, the two incident feet obey $r_0-r=I(r-ℓ)/(3+(r_0+r)/8)$. This bounds the short part of the unforced shock integral present only in the control.

#let echo-record = json("../records/reaction_result/echo.json")
#block(width:100%,height:152pt,above:9pt,below:4pt)[
  #let tag(x,y,m,c:grey) = place(top+left,dx:x,dy:y,text(size:9.4pt,fill:c,m))
  #let mark(x,y,x1,y1,c,w) = place(top+left,line(start:(x,y),end:(x1,y1),stroke:w+c))
  #let px(x) = 106pt + (x + 120)*2.08pt
  #for z in (-120,-90,-60,-30,0,30) {
    mark(px(z),19pt,px(z),132pt,if z==0 {ink} else {rule},if z==0 {1pt} else {.6pt})
    tag(px(z) - 7pt,0pt,str(z))
  }
  #for (i,key) in ("fluid","solid","drag","slip","shock").enumerate() {
    let pair = echo-record.change.heat.at(key)
    let (lo,hi) = (float(pair.first())*1e9,float(pair.last())*1e9)
    let y = 29pt + i*23pt
    let c = if hi < 0 {teal} else {rust}
    tag(0pt,y - 6pt,("Fluid relaxation","Solid relaxation","Gas–water drag","Interfacial slip","Shock heat").at(i),c:c)
    mark(px(lo),y,px(hi),y,c,5.5pt)
    for x in (lo,hi) { mark(px(x),y - 6pt,px(x),y + 6pt,c,1pt) }
    tag(if hi < 0 {px(hi)+7pt} else {px(-34)},y - 6pt,
      ("−110.30 to −98.85","−80.60 to −74.31","6.20 to 12.13","7.16 to 13.12","20.00 to 24.33").at(i),c:c)
  }
  #tag(106pt,139pt,[Change per unit area multiplied by a billion],c:ink)
]
#caption[Figure 13.][Drive enabled minus disabled at time one. The shock term uses the two clock integrals directly. The four shear terms use the difference transport. All signs agree on 80, 160, 400 and 800 cells. At 30 cells the raw shock interval includes zero.]

For the difference calculation, scale the ray differences by 16 before rounding. If $U$ bounds their scaled magnitude, convex scattering gives $U≤U/8+0.12$ for the supremum since $abs(16 Delta k)≤0.06$. The source is therefore smaller than $1/4$ in magnitude. Each rectangle starts with that allowance per unit time. Three local refinements use the range of the difference source on the preceding enclosure.

The sheet consumes between $0.00040386$ and $0.00041290$. Remaining heat falls by $[0.00040398,0.00041306]$. Integrating normal energy from the two ray inventories and boundary flux independently gives a normal residual containing zero with magnitude below $1.18 times 10^(-5)$. Including shear energy gives a total residual below $7.86 times 10^(-4)$ in magnitude.

#mini[Section 56 proves a general sign for shock heat in this class. The four shear signs in the figure are specific to this calculation. The verification does not address arbitrary three-dimensional geometry, multiple interacting fronts or general weak-solution uniqueness.]

#sc(56,[When the shock heat must increase])
The time integral is awkward to compare directly. At the same time the driven front samples an earlier incident foot, so part of the control integral disappears. A comparison of only the two integrands would miss this subtraction.

#lead[Theorem 39.][For every continuous base signal of Section 50, every calibrated packet and every $t in [0,1]$, let $Delta S$ and $Delta A$ be the changes in shock label and cumulative shock heat when enabling the drive. Then
$ 0.010 Delta S ≤ Delta A ≤ 0.109 Delta S. $
For positive gain, both differences are positive precisely for
$ t>t_∗ = ℓ+F_0 (ℓ). $
At time one $Delta A≥1.1 times 10^(-10) g$.]

#proof[Let $p≤r$ be the driven and control incident feet. Then $r-p=Delta S$. The added primitive over the common portion, $I(p-ℓ)$, equals $Delta S+F_0 (r)-F_0 (p)$ and lies between three and four times $Delta S$. For $2≤x≤y≤4$ we have
$ 0.011(y-x) ≤ G(y)-G(x) ≤ 0.029(y-x). $
Indeed $256 G(x)=x^2-7x/6+x/(2(1+2x))$. On the missing control portion $[p,r]$, $0.007≤G(a_0)≤0.023$. Multiply, integrate and subtract. The onset follows by testing the driven clock at $r$. The extra integral is zero for $r≤ℓ$ and strictly positive thereafter by Theorem 36.]

#verified("generation_slope", "net_generation", "heat_per_advance", "onset", "terminal_gain")
== On which side of the surface?
At onset the shock label is $F_0 (ℓ)$. The following examples interpolate the listed values at equal time intervals from zero to one and hold the two end values outside that interval.
#table(columns:(1.5fr,.7fr,1fr,1.1fr,1.2fr),align:(left,right,right,left,right),
  [Input],[$t_∗$],[Label],[Location],[Heat floor],
  [$2,9/4$],[0.605],[0.405],[Water],[4.02],
  [$5/2,5/2$],[0.700],[0.500],[Surface],[1.38],
  [$3,2,3,2$],[0.740],[0.540],[Gas],[1.62],
  [$3,3$],[0.800],[0.600],[Gas],[0.25],
)
#caption[Table 18.][30 cells, unit gains. Final shock heat differences in billionths have the stated lower bounds after intersection with Theorem 39. All four raw differences include zero. No change in shock arrival time at the surface is required when the drive catches the shock in gas.]
