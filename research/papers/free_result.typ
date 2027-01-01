#import "style.typ": *
#show: paper.with(
  id: "Continuum mechanics",
  title: "Which initial velocities persist?",
  short: "Moving interfaces and deformable solids",
  date: "1 January 2027",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let verified(..names) = block(above:8pt,below:7pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(names.pos().join("  /  "))
])
#set text(size:12.65pt)
#set par(leading:10.2pt,spacing:11pt)
#show math.equation: set text(size:12pt)
#label[1   /   Three-dimensional material interfaces]
#v(3pt)
Take a volume of gas, water and elastic material. Assign a different velocity to each particle. When will the balances of momentum and energy let those velocities persist, even as the water surface bends?

#lead[Main result.][We characterize straight motion for arbitrary smooth launches. Under local conditions on the initial gradient, we also prove uniqueness among motions that can accelerate. For two approaching cubes, the precise endpoint depends on how one treats surface contact.]

#image("../records/free_result/section.pdf",width:100%)
#caption[Figure 1.][The middle section of a three-dimensional cube. Both panels use the same scale. A water surface curves above an expanding sphere S. The interface label P attains the maximum interpolation error in Section 6. The curves follow the proved map. Grid lines mark material coordinates.]

== What can vary
The internal partition can be any measurable one. The outer region is compact and equals the closure of its interior. The load is uniform, the pressure law is common to all three materials and a single motion transports them. The solid supports shear in the equations. Its shear stress vanishes almost everywhere with respect to the shear measure along the constructed straight paths.

#verified("coasting_iff", "must_change", "flow_iff", "interface_certificate")
#mini[Research preprint. AI assisted the mathematics, implementation and exposition. No priority claim.]

#sc(2, [The pressure-loaded material problem])
Use reference labels $X in K subset RR^3$. The solid occupies $S$, water fills the wet set outside $S$, and gas fills the remainder. Write $d V$ for reference volume, $d m$ for mass with density one plus nonnegative water and solid increments, and $d mu$ for volume on $S$ scaled by the shear modulus. All measures are finite. A compact regular closed $K$ lets continuous observations of zero mass norm determine even the outer boundary labels.

== Constitutive law
Let $chi$ be placement, $v$ particle velocity, $F=D_X chi$ and $J=det F$. For $p>0$, $lambda=1+c t$ and $h=c/lambda$, the pressures are $p/J^2$ inside and $p/lambda^6$ outside. Their two energy densities are $C_0=p/J$ and $D_0=p J/lambda^6$. The solid contributes
$ G=F^top F, quad B=G-"tr"(G) I_3 / 3, quad e(F)=1/2 B:B, quad P=2 F B. $
The colon is the entrywise inner product. Lean verifies frame indifference, the derivative $P$ of $e$, symmetry of $P F^top$ and $P:F=4 e$. A unit-determinant simple shear of amplitude $s$ costs $s^2+s^4/3$.
#verified("elastic_potential", "elastic_objective", "stress_symm", "work_eye", "shear_value")

== Spatial tests and total energy
All spatial test functions below are $C^1$ and evaluated at $chi(t,X)$. For a scalar $f$ and a vector $a$, the equations require
$ (d)/(d t) integral f thin d m = integral D f v thin d m, $
$ (d)/(d t) integral v dot a thin d m = integral v dot (D a v) thin d m
   - integral (P F^top):D a thin d mu + integral (C_0-D_0) "div"(a) thin d V. $
Pressure work is defined by this volume integral. It needs no surface normal. Let $K_v,E,C,D$ integrate $abs(v)^2/2,e,C_0,D_0$ against the respective measures. The last condition is
$ W=K_v+E+C+D, quad W' <= -6h D. $
The class `Balance` uses continuous spatial maps, differentiable paths with $chi'=v$, positive $J$ almost everywhere, integrability and time derivatives of the tested integrals at every time. The comparison starts at $chi(0,X)=X$. The pressure law at collapse has no finite physical interpretation.
The material partition needs no differentiable boundary. For almost every label in a measurable set there are recurrent labels along each fixed sequence of translations tending to zero. Applying this to the three coordinate directions recovers derivatives of agreeing placements almost everywhere, even for boundaries of positive volume.
#verified("partition", "detect", "label_direction", "match_gradient")

#sc(3, [Energy available for deformation])
Write $I=integral abs(chi)^2/2 thin d m$, $M=integral v dot chi thin d m$, $P_0=p |K|$ with $|K|$ denoting volume. Testing with squared distance and the identity gives
$ I'=M, quad M'=2 K_v-4 E+3 C-3 D. $
Subtract the moving pressure minimum and the work against dilation. Completing the square yields
$ delta=W-h M+h^2 I-2 P_0/lambda^3 = H+E+V, $
$ H=integral abs(v-h chi)^2/2 thin d m, quad
  V=integral (p (J-lambda^3)^2)/(J lambda^6) thin d V. $
All three terms are nonnegative. The square involving $J$ remains meaningful without a uniform positive lower bound on $J$. Here $abs(v)$ denotes the Euclidean length. The error norm in Section 6 is the largest component in absolute value.
#verified("moment_rate", "inertia_rate", "gap_split", "excess_eq", "volume_eq")

#lead[Energy estimate.][Take $w=lambda^(-4)$ when $c>=0$ and $w=lambda^3$ otherwise. If the energy inequality has a uniform additive rate defect $epsilon$ and both weak equations hold exactly, then
$ w(t) delta(t) <= delta(0)+epsilon integral_0^t w(s) thin d s. $]

#proof[Since $h'=-h^2$, differentiation gives
$ delta' <= -2h H + 4h E - 3h V + epsilon. $
Selecting the largest signed coefficient gives the stated integrating factor. The weight integral is $t(1+lambda+lambda^2)/(3 lambda^3)$ in expansion or rest and $t(1+lambda+lambda^2+lambda^3)/4$ in compression.]
#verified("relative_rate", "primitive_rate", "stability")

== A necessary energy transfer for any motion
Assume the exact inequality. If $B_0 <= lambda(s)^2 H(s)$ throughout the interval, repeat the argument with $q=-B_0/lambda^2$. Now $H+q>=0$ and $q'=-2h q$. This proves
$ w(t)(E(t)+V(t)) <= delta(0)-B_0. $
At identity placement $delta(0)=H(0)$. Any positive shear or volume cost therefore requires a drop of the scaled relative kinetic energy at some time. This implication applies to accelerating competitors as well.
For pure dilation data $v(0,X)=c X$, the initial discrepancy vanishes. Then $v=h chi$ on every label, including the boundary, and $chi/lambda$ is constant. For this case fixed spatial tests alone suffice. The moving probes in Section 5 address nonuniform drift.
#verified("solvable_iff", "particle", "initial_gap")
#verified("transfer_bound", "no_transfer", "determinant_zero_gap")

#sc(4, [A criterion on arbitrary initial velocities])
Fix $K$ nonempty, $T>0$ and a $C^1$ initial velocity $u$ on space. Let $A=D u$ and $sigma_2(A)$ be the sum of its three principal minors of order two.
#lead[Theorem 1.][The straight placement $chi=X+t u(X)$ solves the balances on $[0,T]$ exactly when $1+c T>0$ and the following initial conditions hold
$ "tr"(A)=3c, quad sigma_2(A)=3c^2, quad det A=c^3 quad (d V " a.e."), $
$ A=c I_3 quad (d mu " a.e."). $
For the motion also to be injective on $K$, each pair $X!=Y$ must satisfy $Y-X != s (u(X)-u(Y))$ for every $s in [0,T]$.]

#proof[For fixed particle velocities the scaled kinetic quantity $lambda^2 H$ is constant. Section 3 forces $J=lambda^3$ and $e=0$ on the respective measures. Evaluate
$ det (I_3+t A) = 1+t "tr"(A)+t^2 sigma_2(A)+t^3 det A $
at three positive times inside any interval of positive scale. Intersecting three full-measure sets recovers the coefficients. On solid labels the Gram matrix is scalar. Its determinant and the trace of $F$ give $F=lambda I_3$. Conversely these conditions cancel the pressure difference and the solid stress. Differentiating the tests along straight paths proves every balance.]
#verified("spectrum_three", "no_shear", "coast_iff", "coast_sufficient", "separated_iff")

For example $c=0$ and $u=(X_2,X_3,0)$ pass the volume test because the gradient is strictly upper triangular. This velocity fails the solid test wherever positive shear stiffness occupies positive volume. Even in the absence of solid it need not satisfy the drift identity of Section 5.
#verified("spectrum_triangular", "straight_necessary_at")
== Short times and contact
A derivative bound $L$ on a ball containing $K$ gives the lower distance factor $1-t L$. Consequently a positive injective interval exists exactly under the two initial gradient conditions. Failure forces a velocity change in any solution with these data. It leaves the existence of an accelerating solution open.
#verified("local_coasting_iff", "separation_bound", "compatible_necessary", "must_change")

For two independent bodies with $c=1$ in translated coordinates, require disjoint interiors. Cubes of half-width one and centre distance four in the maximum norm first touch at $t=1$. The prescribed dynamics then force overlap. Continuation would require an interaction law. This example permits boundary contact between distinct bodies. The injectivity test for a single body distinguishes all its labels.
#verified("pair_iff", "first_contact", "cube_overlap", "cube_example")

#sc(5, [Uniqueness with a bending interface])
Take $u(X)=c X+U(X)$ with $U$ continuously differentiable. Require
$ U(X+a U(X))=U(X), quad "div" U=0, quad det(I_3+a D U)=1 $
for all labels and real $a$. Assume $D U=0$ in a neighbourhood of the closed solid. A shear $U=(g(X_2),0,0)$ with $g$ constant on a band containing the solid is an example.

#lead[Theorem 2.][In the `Flow` class on nonempty $K$ and $T>=0$, a solution exists exactly for $1+c T>0$. Every solution has
$ chi(t,X)=lambda X+t U(X), quad v(t,X)=c X+U(X). $
Positions and velocities agree at all occupied labels. Gradients and determinants agree almost everywhere at each time.]

The class adds jointly continuous placement and moving mass and momentum tests to `Balance`. In coordinates $Y=chi/lambda$ and $Z=lambda v-c chi$, these test $f(Y)$ and $Z dot a(Y)$ for all $C^1$ probes. Transport uses $Y'=Z/lambda^2$ and the stress and pressure terms use the probe gradient at $Y$. We verify both test families for the constructed motion. They are explicit assumptions on competitors.

#proof[Add $q=lambda^(-2) integral (abs(U(Y))^2/2-Z dot U(Y)) thin d m$ to the energy in Section 3. The kinetic term becomes the integral of $abs(Z-U(Y))^2/(2 lambda^2)$. The drift is divergence free and $D U$ annihilates $U$. While the normalized solid lies in the open zero-gradient region, the correction obeys
$ q' <= -2 h q + L (H+q), quad L >= 6 sup norm(D U(Y)/lambda^2). $
Compactness gives a finite $L$. Multiplication by $w exp(-L t)$ forces zero discrepancy from the initial data. Hence $Z=U(Y)$ everywhere. Integrating recovers the claimed trajectory. A first solid exit would contradict invariance of the open region along drift lines. At collapse continuity forces zero determinant, violating orientation.]
#verified("corrected_bound", "match_drift", "stays", "trace_path", "no_collapse")

== Transport of material sets
For the explicit flight, existence on a positive-scale interval of positive duration only requires $D U=0$ almost everywhere for the shear measure. The identity momentum probe at one positive time already forces this condition. The neighbourhood condition above enables the first-exit argument for uniqueness.

For injective motions in both theorems the boundary of every material subset moves with its labels. Intersections of boundaries follow the same law. Measurable subset volumes scale by $lambda^3$. The proof for Theorem 1 uses a local inverse and compactness to exclude distant preimages.
#verified("geometry", "junction", "same_fields", "transported", "flight_iff")

#sc(6, [A three-dimensional reconstruction test])
In $K=[-1,1]^3$ take water at $X_1<=0$, with priority for the solid sphere of radius $1/4$ centred at $(-1/2,-1/2,0)$. Gas fills the remainder. The reference densities of gas, water and solid are $1,2,3$. The pressure coefficient and the shear modulus are one. Choose $c=1$ and $U=(g(X_2),0,0)$ with $g(y)=max(y,0)^2$.

At $t=1/2$, the central waterline label $(0,y,0)$ is at $(g(y)/2,3y/2,0)$. Its membership in the common boundary follows from the initial phase masks and the transport theorem. The solid volume grows by $27/8$.
#verified("inclusion", "waterline", "exists_run", "bent_interface", "measured")

#lead[Sharp interpolation error.][Replace $g$ on a cell of width $r$ by the straight chord through its exact end values. At every occupied label the maximum-coordinate errors are at most $t r^2/4$ in position and $r^2/4$ in velocity. Both bounds hold even when the cell crosses zero. On a nonnegative cell the midpoint attains both bounds.]

For the cell $[0,1/8]$, point P has $y=1/16$. At the final time the position error is $1/512$ and the velocity error is $1/256$. The VTK reconstruction contains 9,537 labels. A separate reader checks the fields, the error arrays and the 8,192 hexahedra. Only the real-arithmetic reconstruction theorem is kernel checked. No time-stepper, arbitrary phase-mask error or general floating-point bound is inferred.
#verified("cell_bound", "pointwise_bound", "pointwise_sharp", "interface_certificate")

== Relation to other fluid–solid systems
#ref(1)[Breit, Kampschulte and Schwarzacher obtain existence up to collision for a viscous compressible fluid and a viscoelastic solid. #link("https://arxiv.org/abs/2108.03042")[arXiv 2108.03042].]
#ref(2)[Kampschulte, Muha and Trifunović construct global weak solutions allowing contact and a defect measure. #link("https://arxiv.org/abs/2304.11809")[arXiv 2304.11809].]

#lead[Verification.][Lean 4.19.0 replayed 76 modules with 501 named theorems. The article indexes 340 of them. The index and the independent replay receipt are in #mono("records/free_result").]
The common material map here excludes slip and phase change. The model leaves shear-driven solid motion, shock interaction, thermal coupling and continuation with contact forces unresolved.

#mini[Reproduction from the research directory · #mono("python3 -B verify_example.py free_result")]

#set par(leading:10.8pt,spacing:12pt)
#sc(7, [A sharp interval for a single velocity])
In this section an #emph[evolution] satisfies Section 2, has initial velocity $u$ and has jointly continuous placement and velocity in time and label. We call it #emph[admissible] if every pair of coincident labels carries the same velocity. This extra condition allows coincident labels in principle. It makes no assumption on acceleration.

Let $K$ be nonempty, $u in C^1 (RR^3,RR^3)$ and $A=D u$. Impose the following local hypotheses. The neighbourhoods need not be connected.

#block(inset:8pt,fill:tint)[
  Near $K$, the characteristic polynomial of $A$ is $(z-c)^3$. \
  Near the closure of the solid, $A=c I_3$.
]

#lead[Theorem 3.][Fix $T>=0$. An admissible evolution exists on $[0,T]$ precisely under the following two conditions.
$ 1+c T > 0, quad Y-X != t (u(X)-u(Y)) $
The second test ranges over distinct $X,Y in K$ and $0 <= t <= T$. On this interval #emph[every] evolution with these initial data has $chi=X+t u(X)$ and $v=u(X)$ on $K$.]
#verified("local_existence", "rigidity", "lifespan", "unique", "well_posed_iff")

#proof[Write $Phi_t (X)=X+t u(X)$. If both conditions hold, Section 4 gives an evolution and $Phi_t$ is injective. For necessity compare the candidate with this prediction. The times when both fields match on $K$ form a closed set containing zero. At such a time $a$, recovery of the spatial derivative gives $J=lambda^3$ almost everywhere. Positivity forces $lambda>0$. If two predicted positions agree, the single velocity condition gives equal initial velocities, hence equal labels. Section 8 now propagates agreement to the right. Continuous induction gives agreement through $T$. For any competitor one can instead use injectivity of the prediction at each earlier time. This argument even reaches a first collision when injectivity holds only before the endpoint.]

The neighbourhood conditions are stronger than the almost-everywhere test of Section 4. They allow the use of a comparison field on trajectories that have not yet been identified. The result does not assume the drift identity in Section 5.

== Which interfaces are determined?
Agreement is pointwise on every occupied label. For measurable $B subset K$, its volume scales by $lambda^3$. For arbitrary subsets of $K$, intersections of their boundaries are carried to intersections of the transported boundaries. These are topological boundaries. No normal trace is prescribed on a rough phase mask.
#verified("closed_times", "injective", "restart", "phases")

#sc(8, [Why acceleration cannot avoid contact])
At a time of agreement with positive scale and injective $Phi_a$, the map $(t,X) mapsto (t,Phi_t (X))$ has invertible derivative on the compact slice. A neighbourhood of this slice admits a common inverse. Extend the recovered velocity by a smooth cutoff to a $C^1$ field $w$ with $w(t,Phi_t (X))=u(X)$ locally.
#verified("compact_inverse", "chart", "open_chart", "field_laws", "tube")

Straight trajectories give $partial_t w+D w thin w=0$. The identity
$ (I_3+s D w)(I_3+t A)=I_3+(t+s) A $
at corresponding points implies $"div" w=3 h$ and, near solid particles, $D w=h I_3$. The inverse is open locally. Compactness and continuity put the actual particles in the same neighbourhoods for a short time. This step uses both neighbourhood hypotheses of Section 7.

== A comparison estimate on actual trajectories
In the next formulas evaluate $w$ at $(t,chi(t,X))$. Put $H_w=integral abs(v-w)^2/2 thin d m$ and $R=H_w+E+V$, with $E,V$ from Sections 2 and 3. All three terms are nonnegative. Differentiate the cross term and the square of the test velocity by separating the time parameter of each test from the time of the evolution. Before estimating, the comparison reads
$ R=W-integral v dot w thin d m+ integral abs(w)^2/2 thin d m-2 P_0/lambda^3 . $
The pressure contribution combines with the derivative of the last term. For the solid use #box[$P:F=4e$]. The balance laws give
$ R' <= 4h E - 3h V +
  integral (w-v) dot D w (v-w) thin d m. $
#verified("momentum_test", "relative_rate", "elastic_power", "pressure_power", "work_rate")

On a compact time interval with these field identities, take $L$ to bound both $4 abs(h)$ and six times the spatial operator norm of $D w$ on occupied trajectories. The latter uses the maximum norm on coordinates. Then $R'<= L R$. Integration gives
$ R(t) <= exp(L(t-a)) R(a) . $
#verified("split", "comparison_bound", "stability", "recover_velocity", "recover_path")

At agreement the initial discrepancy for this estimate is zero. The volume and elastic terms vanish by recovery of the deformation gradient. Continuity and the mass support give $v=w$ at every particle. The material derivative of $w$ is now zero along those trajectories. Thus velocity stays fixed and positions stay on the predicted paths. This proves the continuation step. The constant above can depend on the competing trajectory.

#sc(9, [Two different answers at first contact])
Use two cubes of half-width one centred at $-2 e_1$ and $2 e_1$ in the same material region, with arbitrary measurable phases. Set $p=1$, $c=0$ and take unit shear stiffness. On neighbourhoods of the left and right cubes set $u=U e_1$ and $u=-U e_1$, respectively, with $U>=0$. A smooth transition fits in the gap.

#lead[Sharp endpoints.][A single velocity is possible exactly for $T U<1$. If the two interiors must remain disjoint but their surfaces may touch with different velocities, the criterion is $T U<=1$. For this second test, when $U>0$ and $T>1/U$, require a space-time $C^1$ placement near both face centres at contact.]
#verified("until_contact", "two_velocities", "touch_interval", "contact_alternatives")

#proof[For $U>0$ separation holds before $a=1/U$. By Section 7 all evolutions agree through $a$. The labels $plus.minus e_1$ then reach the origin with opposite velocities. For the interior test, the occupied space-time slab up to contact uniquely determines the derivative of the continuation at each face centre $X$. It sends $(r,Z)$ to $(r,Z+r u(X))$. A local inverse therefore assigns the origin a label $X-(t-a)u(X)+o(t-a)$ in each cube. For small positive $t-a$, the ball of radius $(t-a)U$ about the linear prediction lies inside that cube. Continuity of the inverse puts a whole neighbourhood of the origin in both images. Conversely translation has disjoint interiors up to and including contact.]
#verified("face_derivative", "entry_curve", "enter", "inward", "overlap", "separate_interiors")

== The role of Mach number
The initial fluid densities are 1 and 2. From $p(rho)=(rho/rho_0)^2$ the initial sound speed is $sqrt(2/rho_0)$. For any chosen fluid take $U=M sqrt(2/rho_0)$ with arbitrary $M>=0$. The two initial Mach numbers for the common speed are $U/sqrt(2)$ in gas and $U$ in water. No shock forms inside these translating cubes.
#verified("fluid_mass", "pressure_eq", "sound_spec", "mach_interval", "phase_ratios")

#tight[
#table(columns: (1.2fr,1fr,1.1fr,1.5fr,1.6fr),align:center,stroke:none,inset:6pt,
  fill:(x,y)=>if y==0 {tint},
  [Speed $U$],[Time $T$],[Gap],[One velocity],[Disjoint interiors],
  [3],[$1/4$],[$1/2$],[Yes],[Yes],
  [3],[$1/3$],[0],[No],[Yes],
  [3],[$1/2$],[Undefined],[No],[No],
)
]
#caption[Table 1.][All tests cover the closed interval from zero. The balances alone allow crossing. These criteria leave impulsive contact and constitutive impact laws open.]

#sc(10, [Two successive shears on one grid])
Let $g(r)=max(r,0)^2$ and
$ u(X)=c X+(g(X_2),g(X_3),0). $
The gradient is triangular. Put the closed solid in $X_2<0$, $X_3<0$. The shift identity of Section 5 fails for the drift at $(0,0,1)$. Successive recovery of coordinates 3, 2 and 1 proves injectivity whenever $lambda>0$.
#verified("no_launch", "separated", "collapse_barrier", "shear_interval", "shear_admissible")

#lead[All evolutions with these data.][Existence is equivalent to $1+c T>0$. All evolutions have the same placement and velocity on occupied labels. Even a competitor allowing multiple velocities would have to agree at the first zero of $lambda$, contradicting $J>0$ almost everywhere.]

== A bound from four samples
Interpolate the two nonlinear terms independently on intervals of widths $r_2,r_3$. Allow absolute error at most $eta$ in each of the four end values. In the maximum norm the velocity error at any occupied label is bounded by
$ R_"grid" = max(r_2^2,r_3^2)/4 + eta . $
The position error is at most $t R_"grid"$. The weights are nonnegative and sum to one. With exact samples both bounds are attained at the two midpoints for intervals on the nonnegative half-line.
#verified("transverse_norm", "pointwise_sharp", "nodal_bound", "double_shear_certificate")

In the cube $[-1,1]^3$ put the solid in $[-3/4,-1/4]^3$ and water in $X_1<=0$ outside it. Set $c=1$, $t=1/2$ and $r_2=r_3=1/8$. At the transported water surface label $(0,1/16,1/16)$ the errors are $1/256$ in velocity and $1/512$ in position. The solid volume factor is $27/8$. The CAE example uses 4,096 hexahedra.

== From solver output back to Lean
The program emits the sampled velocity $(1/128,9/128,1/16)$ and position $(1/256,25/256,3/32)$. The generated proposition checks these fractions, the time, cell width, dilation, volume factor, attained errors and both bounds for every label in matching cells. It uses the same material problem. The proof covers real interpolation arithmetic. File conversion, display rounding and time stepping remain outside the theorem.
#verified("readout", "checked_sample")

#ref(3)[Klingenberg, Kreml, Mácha and Markfelder show nonuniqueness for multidimensional full Euler Riemann problems with shocks. #link("https://arxiv.org/abs/1912.13074")[arXiv 1912.13074]. The solution concept differs from the material model here.]
#mini[Examples from the CAE directory · #mono("python -m solvers.horizon_shear --help") #linebreak()Contact test · #mono("python -m solvers.horizon --help")]
