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

#lead[Two results.][In the continuum problem we characterize when the current stresses determine a unique square-integrable acceleration. The direct effect of stiffness at fixed pressure vanishes in open fluid regions away from the solid. In the finite grid we solve for all velocities together. Over one step the stiffness change affects water motion, gas rotation, pressure at a moving receiver and five heating rates.]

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
Lean 4.19.0 replayed 52 modules with 500 named source theorems, including 196 additions. Python generates and checks the numerical instances separately. The result depends on the assembly and integer implementation. The measured effects are in nondimensional units and can be far smaller than physical modelling errors. No theorem here establishes a discrete-to-continuum error bound for the moving three-phase problem.

#tight[
#ref(1)[D. Breit, M. Kampschulte and S. Schwarzacher. #link("https://arxiv.org/abs/2108.03042")[Compressible fluids interacting with 3D visco-elastic bulk solids]. Existence of weak solutions up to collision for a different fluid and solid system.]
#ref(2)[R. A. Norton and G. R. W. Quispel. #link("https://arxiv.org/abs/1301.4717")[Discrete gradient methods for preserving a first integral of an ordinary differential equation]. Background for the secant identity.]
#ref(3)[G. Lin, C. H. Su and G. E. Karniadakis. #link("https://www.cfm.brown.edu/faculty/gk/pnas_piston.pdf")[The stochastic piston problem]. Background on a moving piston and the distinction between local jumps and wave trajectories.]
]
