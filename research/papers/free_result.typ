#import "style.typ": *
#show: paper.with(
  id: "Continuum mechanics",
  title: "Motion and stability of elastic interfaces",
  short: "Moving interfaces and deformable solids",
  date: "2 January 2027",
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

#lead[Main result.][Sections 117–128 connect the full material law to finite test spaces. A computed motion can balance energy to twelve decimal places and still miss a measurable velocity gradient.]

#image("../records/free_result/section.pdf",width:100%)
#caption[Figure 1.][The middle section of a three-dimensional cube. Both panels use the same scale. A water surface curves above an expanding sphere S. The interface label P attains the maximum interpolation error in Section 6. The curves follow the proved map. Grid lines mark material coordinates.]

== What can vary
The internal partition can be any measurable one. The outer region is compact and equals the closure of its interior. For straight motion, the load is uniform and one pressure law applies to all three materials. The solid supports shear in the equations. Its shear stress vanishes almost everywhere with respect to the shear measure along the constructed straight paths.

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

#lead[Verification.][Lean 4.19.0 replayed 128 modules with 876 named theorems. The article indexes 541 of them. The index and the independent replay receipt are in #mono("records/free_result").]
The common material map here excludes slip and phase change. Sections 11–16 treat prestrain and forced motion. General shock interaction, heat feedback and continuation with contact forces remain unresolved.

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

#set text(size:11.9pt)
#set par(leading:8.2pt,spacing:9pt)
#show math.equation: set text(size:11.45pt)
#sc(11, [When the elastic law loses stability])
The launches of Sections 1–10 can hide an unstable material response. Freeze a prestrain and test the actual energy in Section 2. This changes the initial placement. We use $W=k e(F)+p/J$ with $J=det F>0$, $k,p>0$. Let $P$ denote the derivative of this *total* stored energy, including the pressure contribution. Cauchy stress is $P F^top/J$.

#lead[Theorem 4.][For $F_0="diag"(a,b,b)$, $a>=b>0$, the minimum of $D^2 W(F_0)[u ⊗ n,u ⊗ n]$ over unit vectors is
$ m = (2k)/3 (4 b^2 - a^2). $
The material is strongly elliptic at $F_0$ precisely when $a<2b$. A distinct positive shear with zero tangential traction exists precisely when $a>2b$. At equality the minimum is zero and the pair of nonzero shears has not yet appeared.]

#proof[Here $u ⊗ n$ denotes the dyad $u n^top$. The determinant is affine on this line. Write $Z=F_0 u$ and $d=b^2 u_1 n_1+a b(u_2 n_2+u_3 n_3)$. After subtracting $m$ the second derivative on unit directions equals
$ 2k(a^2-b^2)(u_1^2+n_1^2) + (2k)/3 (Z dot n)^2 + (2p d^2)/(a b^2)^3. $
All three terms vanish for $u=e_2,n=e_3$. Put $F_s=F_0+s e_2 e_3^top$. Its determinant stays $a b^2$ and direct expansion gives
$ W(F_s)-W(F_0) = k/3 s^2 (s^2+4 b^2-a^2). $
Differentiation along this line gives the second component of $P e_3$.]
#verified("old_rate", "acoustic_formula", "sharp_coefficient", "material_boundary")

== The load that holds both branches
When $a>2b$, let $S^2=(a^2-4 b^2)/2$. The excess above the minimum is exactly $k(s^2-S^2)^2/3$. At either minimizer the nominal force on a unit reference face is $-a b q e_3$ with
$ q = p/(a^2 b^4) + (2 k b^2)/a . $
The factor $a b$ converts from current to reference area. Raising the pressure coefficient does not change the threshold. The minimizing shear preserves volume.
#verified("axial_traction", "matched_wells", "recorded_threshold")

#block(width:100%,height:101pt,fill:rgb("#f4f8f7"),inset:7pt)[
  #let x(s) = (117 + 18*s)*1pt
  #let y(s) = 69pt - calc.pow(s*s - 16,2)/4*1pt
  #place(line(start:(12pt,69pt),end:(222pt,69pt),stroke:.6pt+rule))
  #for s in (-4,0,4) {
    place(line(start:(x(s),6pt),end:(x(s),69pt),stroke:.45pt+rule))
    place(dx:x(s)-7pt,dy:71pt,box(width:14pt,align(center,mini(str(s)))))
    place(dx:x(s)-2.4pt,dy:y(s)-2.4pt,circle(radius:2.4pt,fill:rust))
  }
  #for i in range(-110,110) {
    let a=i/20
    let b=(i+1)/20
    place(line(start:(x(a),y(a)),end:(x(b),y(b)),stroke:(paint:teal,thickness:1.3pt,cap:"round")))
  }
  #place(dx:237pt,dy:6pt,block(width:186pt)[
    #label[Energy above the minimum]
    #tight[At $a=6,b=1,k=2/3$, the excess is $2(s^2-16)^2/9$. The middle state lies $512/9$ above the two minima. The horizontal coordinate is shear $s$.]
  ])
]
#caption[Figure 2.][These states have the same volume. Only the two minima give the pressure in Section 12.]

#sc(12, [What a grid cannot distinguish])
Take $a=6,b=1,k=2/3,p=1$. Use all of reference space with $z=X_3$, solid for $z<0$, water for $0<z<1$ and gas for $z>1$. In both fluids set $k=0$. Let $h>0$ and define
$ w(z)=4 h "dist"(min(z,0)/h,ZZ), quad
  chi_± (X) = (6X_1, X_2 ± w(z), min(z,z/3)). $
Both placements are continuous bijections. They agree on the entire fluid and every plane $z=m h$ for integer $m$. In the solid the two gradients have opposite shear entries of magnitude four almost everywhere.

#table(columns:(1.1fr,0.55fr,1fr,1.1fr,2.1fr),align:center,stroke:none,inset:5pt,
  fill:(x,y)=>if y==0 {tint} else if y==2 {rgb("#f5f7f8")},
  [*Region*],[$J$],[*Density*],[$W$],[*Cauchy diagonal*],
  [Solid], [6], [$64/27$], [$431/2$], [$(5183/36,-1/4,-1/4)$],
  [Water], [2], [1], [$1/2$], [$(-1/4,-1/4,-1/4)$],
  [Gas], [2], [$1/2$], [$1/2$], [$(-1/4,-1/4,-1/4)$])
#caption[Table 2.][Reference densities are $128/9, 2, 1$. Stress, $J$ and energy are almost-everywhere quantities. The table does not assign a gradient at the folds.]

== Stationary balance
The common nominal traction is $P e_3=-3 e_3/2$. Tangential columns of $P$ can differ. They depend only on $z$, so the integral of each entry against the matching tangential derivative of a compactly supported $C^1$ test is zero. The normal column is constant. Lean proves all nine tests for the actual placement gradients. The two stationary configurations have different prestrains. This example imposes no outer wall and tests no uniqueness claim for the initial data of Section 7.
#verified("tent_slopes", "place_gradient", "weak_layers", "layer_balance", "recorded_fields")

#lead[Sharp ambiguity.][For the two candidates, the zero estimate minimizes the maximum error in displacement. Its worst error, $2h$, occurs at each solid midpoint. The corresponding shear error is four almost everywhere in the solid, independently of mesh width. The pair itself varies with $h$.]

#block(width:100%,height:83pt,fill:rgb("#f4f8f7"),inset:6pt)[
  #for i in range(4) {
    let a=14pt+58pt*i
    for (c,y) in ((teal,5pt),(rust,60pt)) {
      place(line(start:(a,32.5pt),end:(a+29pt,y),stroke:1.3pt+c))
      place(line(start:(a+29pt,y),end:(a+58pt,32.5pt),stroke:1.3pt+c))
    }
  }
  #place(line(start:(14pt,32.5pt),end:(246pt,32.5pt),stroke:.65pt+rule))
  #for i in range(5) {
    place(dx:11.7pt+i*58pt,dy:30.2pt,circle(radius:2.3pt,fill:ink))
  }
  #place(dx:262pt,dy:4pt,block(width:166pt)[
    #label[Four solid cells]
    #tight[Both signed shifts hit every node. At each midpoint their separation is $4h$. The uncertainty radius is half this distance.]
  ])
]

== An additional measurement
Translate both local shears by $d>0$. The normal component is $N(s)=8(s^2-16)/9-3/2$. Under absolute noise $eta$ the candidates are distinguishable for every reading exactly when $eta<64d/9$. At equality their intervals touch. This is a local material test. A second fluid equilibrium is not required.
#verified("unresolved_shapes", "hidden", "gradient_cost", "readout", "probe_sign")

#sc(13, [A small load can hide a fast response])
Return to the unsheared solid stretch $(6,1,1)$ in $-2<=z<=0$. The lower end is fixed. Above $z=0$ take two stationary fluid layers with stretch $(6,1,sqrt(3/283))$. Their common pressure is now $283/108$, giving nominal traction $-283 e_3/18$. The reference density in the solid remains $128/9$.

#lead[Theorem 5.][For each $C>=0$, $epsilon>0$ and positive integers $r,q$ with $q<2r$, a smooth forced shear starts from rest, keeps $abs(s)<=epsilon$ and satisfies
$ B<=epsilon, quad C B^r < v(1,-1)^q, quad
 B=integral_0^1 max_(z in [-2,0]) (abs(f_2)+abs(f_3)) thin d t. $
This excludes a uniform estimate of the final centre speed by a constant times $B^(r/q)$ for this family. In particular it excludes a linear estimate.]

#proof[For $n>=1$ set $x=z+1$, $E=exp(n(t-1))$ and use a second-coordinate displacement
$ w(t,z) = t^2 E/n^2 (1-x^2)^2 cos(n x), quad s=partial_z w, quad v=partial_t w. $
At both ends $w,v,s$ vanish. Throughout the slab $J=6$ and
$ P e_3=(0, 8/9 s^3-128/9 s, 8/9 s^2-283/18). $
The exact equation $(128/9) w_(t t) e_2=partial_z (P e_3)+f$ therefore requires
$ f_2 = 128/9 (w_(t t)+w_(z z)) - 8/3 s^2 w_(z z), quad f_3 = -16/9 s w_(z z). $
The leading oscillatory terms cancel. Keeping the normal force gives $abs(s)<=5 E/n$, $abs(f_2)+abs(f_3)<=2048 E/n$. Integrating the spatial maximum gives $B<=2048/n^2$ while $v(1,-1)=(n+2)/n^2$. Take $n>=max(1,2048/epsilon,C 2048^r+1)$.]
#verified("momentum", "contact", "placement_match", "force_bound", "integrated", "forced_response")

== What changes between runs
The time derivative of kinetic plus stored energy equals the spatial derivative of traction power plus $f_2 v$. Both ends have zero power. The external body forces vary. The example gives no nonuniqueness for fixed forcing and no instability claim for stronger norms controlling force derivatives.
#verified("energy_balance", "fluid_value", "recorded_pulse", "no_linear")

#table(columns:(1fr,1.4fr,1.35fr,1.1fr),align:center,stroke:none,inset:5pt,fill:(x,y)=>if y==0 {tint},
  [$n$], [*Centre speed*], [*Cap on* $B$], [*Speed / cap*],
  [2,048], [$1025/2097152$], [$1/2048$], [$1025/1024$],
  [8,192], [$4097/33554432$], [$1/32768$], [$4097/1024$],
  [32,768], [$16385/536870912$], [$1/524288$], [$16385/1024$])
#caption[Table 3.][Both columns shrink. The last column still grows without bound. The cap uses the spatial maximum of the sum of the absolute force components at each time.]

#sc(14, [A change that preserves dilation work])
Put $I=F:F$, $j^3=J>0$, $D=I-3j^2$. The determinant inequality gives $D>=0$. Compare two frame-indifferent alternatives. With a tilde for the second, define
$ W_+ = k(D+D^2/3)+p/J, quad tilde(W)= k I D/3+p/J. $
Both agree with Section 2 in energy on pure dilations and in energy and tangential traction on simple shear at unit stretch. On that test the old nominal normal force exceeds the respective alternatives by $4k s^2/3$ and $2k s^2/3$. The second elastic term scales as the fourth power. Its full Piola work satisfies $tilde(P):F=4k I D/3-3p/J$, as required by the dilation argument. Neither alternative is a calibrated material for a specific specimen.
#verified("pressure_test", "quartic_rate", "quartic_virial", "quartic_frame", "quartic_test")

#lead[Theorem 6.][Let $k,p>=0$. Take any $F,G$ with $det F=j^3>0$, $det G=r^3>0$. Write $H=G-F$, $delta=r^3-j^3$, $A=2I/3-j^2>=j^2$, and
$ L(H,delta)=k(2A F:H - (2I)/(3j) delta) - p/j^6 delta. $
Then
$ tilde(W)(G) - tilde(W)(F) - L(H,delta)
   >= k A norm(H)^2 + (p delta^2)/(r^3 j^6). $
The independent volume increment matters for general pairs.]

#proof[Write $M=G:G$, $B=M-3r^2$, $x=r-j$. Subtract the pressure remainder and $k A norm(H)^2$. The residual is $k$ times the following sum when $x>=0$,
$ (D-B-3j x)^2/3 + (2 x^3 D)/(3 j) + 2 j x^3 + B x^2. $
For $x<=0$ it is $k$ times
$ (M-I-3x(r+j)/2)^2/3 + ((-x)^3 (3r+j))/4 + (D x^2 (2r+j))/(3j). $
Both identities follow by expansion. All terms are nonnegative.]
#verified("excess_nonneg", "scalar_quartic", "quartic_support", "quartic_strong")

== One coherent jump in a solid
For $H=u n^top$ with unit normal $n$, $delta$ equals the determinant derivative at either endpoint. Swap and add the two estimates. Cauchy–Schwarz gives
$ k(j^2+r^2) norm(H) <= norm((tilde(P)(G)-tilde(P)(F)) n). $
At $k>0$ equal tractions imply equal gradients across this jump in the same material. This argument does not identify arbitrary gradients from a single traction.
#verified("det_line", "quartic_error", "quartic_unique", "rank_one_monotone")

#sc(15, [Bounds from thirteen cell integrals])
Use a finite measure on three-dimensional reference labels in each cell. Constants $F,j,v$ give its reconstruction, $rho>0$ is reference density, and $k,p>=0$. The unresolved fields are $G,r,w$ with $r^3=det G>0$ almost everywhere. We assume measurable components and integrable energy. Define
$ E(G,w) = rho/2 norm(w)^2 + tilde(W)(G). $
Observe an upper bound $U$ for $integral E$ and the integrals
$ m=integral 1, quad V=integral w, quad R=integral G, quad Z=integral det G. $
There are thirteen field entries in addition to the measure and the energy cap. The determinant moment is an independent input. The observable lower estimate is
$ L_0=m E(F,v) + rho v dot (V-m v) + L(R-m F, Z-m j^3). $

#lead[Theorem 7.][Set $H=G-F$, $delta=r^3-j^3$ and let
$ Q=integral (rho/2 norm(w-v)^2 + k A norm(H)^2 + (p delta^2)/(r^3 j^6)). $
For $m,Z>0$ the data give a two-sided enclosure
$ rho/(2m) norm(V-m v)^2 + (k A)/m norm(R-m F)^2
  + (p (Z-m j^3)^2)/(Z j^6) <= Q <= U-L_0. $
The gradient coefficient remains positive wherever $k>0$.]

#proof[Use Theorem 6 pointwise, complete the velocity square and integrate. This also supplies integrability of the nonnegative error. Supporting each quadratic by its tangent at its mean gives the lower bound. For the pressure term support $delta^2/r^3$ by $2d delta - d^2 r^3$ with $d=(Z-m j^3)/Z$.]
#verified("cell_integrable", "cell_bound_from_moments", "cell_consistency", "cells_bound")

== Rejecting inconsistent measurements
In addition to the interval test, require $U>=rho norm(V)^2/(2m)+p m^2/Z$. These necessary tests reject impossible data. They do not construct compatible fields. For a fluid the velocity and compression estimates survive even when gradient control disappears.
#verified("cell_floor", "cell_minimum")

== A conditional time estimate
Let $B(t)$ sum the upper gaps $U-L_0$ over a finite grid. Suppose $B'$ exists and is bounded above by $sum integral rho(w-v) dot a$, after all boundary and internal work has been accounted for. Assume $g>=0$ continuous with $sum integral rho norm(a)^2 <= g^2$ and integrable power and cost. Then
$ sqrt(2 sum Q(T)) <= sqrt(2 B(0)) + integral_0^T g(t) thin d t. $
Cauchy–Schwarz bounds the squared power by $2 B g^2$. Differentiate $sqrt(2 B+epsilon^2)$ and let $epsilon$ tend to zero. A numerical scheme must establish the work inequality separately.
#verified("power_sq", "growth", "propagated")

#sc(16, [How close is the computable bound?])
Take one unit cell with $rho=2,k=2/3,p=1$, $F="diag"(8,1,1)$, $j=2$ and $v=0$. Use $V=0,R=F,Z=8$. In equal halves take $s=±1/8$, $G=F+s e_2 e_3^top$ and $w=2s e_2$. A single energy calculation yields
$ E(G,w)=6337/8+(2s)^2+80/3 s^2+2/9 s^4. $
Only moments and the energy cap enter the enclosure. The two sample fields remain available for independent comparison.

#table(columns:(1.6fr,1fr,1.4fr,1fr),align:center,stroke:none,inset:6pt,
  fill:(x,y)=>if y==0 {tint},
  [*Energy cap* $U$],[$L_0$],[*Bound* $U-L_0$],[*Sample* $Q$],
  [$14609281/18432$],[$6337/8$],[$8833/18432$],[$23/48$])
#caption[Table 4.][The difference is $1/18432$. All figures are rational values of integrals. No square root is applied to the reported error.]

#lead[Sharpness for these observations.][On any probability space of labels with a measurable half, keep $G=F$ everywhere. Choose $w=±sqrt(8833/18432) e_2$ on the two halves. The thirteen field integrals and total energy stay fixed. This field reaches the computed upper bound. Hence it is the greatest error compatible with these observations. The witness has no imposed evolution equation.]
#verified("measured_0", "sample_pair", "cell_attainment", "half_sign", "sharp_material_bound")

== Relation to earlier results
#ref(4)[Mihai and Neff gave #link("https://arxiv.org/abs/1611.01772")[three-dimensional constant-stress examples]. Neff and Mihai proved #link("https://arxiv.org/abs/1608.05247")[injectivity along rank-one lines] under strict rank-one convexity. Schweickert et al. exhibit the #link("https://arxiv.org/abs/1904.11358")[limits for general deformations]. Here Sections 11–12 compute the pressure, sampling loss and distinguishing load for the law of Section 2.]
#ref(5)[Métivier studies #link("https://arxiv.org/abs/math/0611441")[hyperbolicity and instability]. Section 13 uses an explicit boundary-compatible nonlinear force and a specified input norm.]
#ref(6)[Miroshnikov and Tzavaras give #link("https://arxiv.org/abs/1408.0820")[pre-shock convergence estimates]. Koumatos and Spirito prove #link("https://arxiv.org/abs/1707.08368")[weak–strong uniqueness under strong quasiconvexity]. Our estimate uses moments and a change of energy. It gives neither shock convergence nor general free-boundary existence.]

#mini[Reproduce the tests in the CAE directory with #mono("python -m solvers.material") and #mono("python -m solvers.material_cells"). The generated Lean statements depend on the input measurements. Measurement accuracy and the Python implementation are outside the formal proof.]

#set text(size:12.15pt)
#set par(leading:9.6pt, spacing:10.5pt)
#show math.equation: set text(size:11.35pt)
#sc(17, [Acceleration on a shared mesh])
The straight paths of Section 3 cannot supply an arbitrary elastic acceleration. We now let the field accelerate. We retain the modified energy of Section 14 and change the problem to a discrete evolution in three space dimensions. Nothing here passes to a continuum limit.

== A geometry common to all phases
Let $a$ index scalar motions and $i$ index elements, both finite. Given vectors $u_a, n_(i a)$, positive masses $m_a$ and base matrices $B_i$, put
$ F_i (q) = B_i + sum_a q_a u_a n_(i a)^top, quad J_i=det F_i>0. $
In a conforming tetrahedral mesh the vectors are coordinate directions and reference shape gradients. The same scalar $q_a$ moves every incident element, including both sides of a face. Wall constraints can be eliminated. With $I=F:F$, $j=J^(1/3)$, take
$ W_i (F) = k_i I (I-3 j^2)/3 + p_i (J+1/J), quad k_i>=0, quad p_i>0. $
The coefficients can absorb reference volumes. The term $p_i J$ cancels the reference pressure. Only solids need positive $k_i$. The mechanical energy $E$ adds $sum_a m_a v_a^2/2$ to the stored sum.

#lead[One coordinate.][Increment $q_a$ by $x$. Each $F$ becomes $G=F+x H$, $H=u_a n_(i a)^top$. Its determinant is $J+x D$ with $D="cof"(F):H$. Thus the common positive domain is an open interval containing zero. On it the stored sum $Phi(x)$ is differentiable and convex by Theorem 6 applied along these lines.]
#verified("gradient_move", "valid_iff", "support_line", "patch_rate", "patch_support")

== Evaluating the secant at rest
Write $r=(det G)^(1/3)$, $L=G:G$, $V=(F+G):H$. For each element use
$ k_i (( (I+L)/3 - (j^2+r^2)/2 ) V - ((I+L)D(j+r))/(2(j^2+j r+r^2))) + p_i D(1-1/(j^3 r^3)). $
Its product with $x$ is the energy increment. At zero it gives the projected stress. Summation yields the continuous nondecreasing secant $S(x)$ of $Phi$ based at zero, including for a node shared by any number of materials.
#verified("force_work", "force_zero", "assembly", "secant_continuous", "secant_mono")

== Relation to earlier discretizations
#ref(7)[Demoures and Gay-Balmaz develop #link("https://arxiv.org/abs/2110.00412")[a common variational discretization for solids and barotropic fluids]. Our construction uses the rank-one structure of a shared scalar motion to treat a singular volume barrier.]
#ref(8)[Riis et al. discuss #link("https://link.springer.com/article/10.1007/s10208-020-09489-2")[Itoh–Abe coordinate increments and scalar solves]. The following argument treats an inertial step on a restricted orientation interval with velocity-dependent compression.]

#sc(18, [A moving compression receiver])
Choose any time increment $h>0$, reference area $A>=0$ and incident speed $U in RR$. Normalize the incident density, pressure and sound speed to $1,1/2,1$, with gas exponent 2. At a trial midpoint velocity $w$ let
$ r=max(U-w,0), quad M=(3r+sqrt(9r^2+16))/4, quad P=M r. $
For $r>0$, the local front has speed $U-M$, downstream normal velocity $w$, density $3 M^2/(M^2+2)$ and pressure $1/2+P$. Tangential velocities are unchanged. The jump relations hold with strictly positive entropy production. For $r=0$ we apply zero additional load. No rarefaction is solved.
#verified("compression_traces", "no_compression")

#lead[Theorem 8.][For mass $m>0$ and any incoming nodal velocity $v$, the equation
$ G(w) = 2m(w-v) + h (S(h w) - A P) = 0 $
has exactly one solution with every $J_i$ positive. For any admissible trial,
$ abs(w_0-w) <= abs(G(w_0))/(2m). $]

#proof[Put $R(x)=h G(x/h)$. The secant is nondecreasing and the load is nonincreasing, so $R(y)-R(x)>=2m(y-x)$ for $y>=x$. This proves the error bound and uniqueness once a root exists.

For existence set $d=2m h v+h^2 A P_0$, with $P_0$ the load per area at $w=0$. Monotonicity gives
$ x R(x) >= 2m x^2-d x+h^2(Phi(x)-Phi(0)). $
The right side is nonnegative for $Phi(x)>=Phi(0)+d^2/(8m h^2)$. Cut the interval at $abs(x) <=(abs(R(0))+1)/(2m)$ and require each determinant to be at least $min(J_i (0)/2,p_i/C)$, with $C$ strictly above this energy threshold. At a determinant cutoff, $Phi>=p_i/J_i>=C$. At a distance cutoff use strong monotonicity. Zero is interior, the two endpoints give opposite weak signs and continuity gives the root.]
#verified("inward", "section_bounds", "signs", "solve", "interval_update")

== What selects the branch
The interval argument works even when the determinants restrict both signs of motion. In particular, one need not assume that the incident velocity points into an admissible domain for an explicit step. Strict monotonicity excludes any second admissible root for the same incoming state. Large steps can still give different physical predictions. Reversing the order of the coordinates also changes the discrete equations.

#mini[Arbitrary incident Mach is a statement about $U$. A compressive shock remains supersonic relative to its upstream gas. The front is a local boundary law on the reference face. Internal fronts and an Euler mass inflow are outside these equations.]

#sc(19, [A single energy account for a finite run])
Take $q_a^+=q_a+h w$ and $v_a^+=2w-v_a$ at a node. The marked shock loss $Q_1$, reversible compression $C$ and supplied work $B$ receive the following increments, each multiplied by $h A$,
$ P r (M^2-1)/(2(M^2+2)), quad M/2 ((3M^2)/(M^2+2)-1), quad P w+r(1+P)/2. $
The first two sum to $r(1+P)/2$. Consequently a trial contributes exactly $w G(w)$ to the signed imbalance. At the root this contribution vanishes.

== Four more channels
For two distinct scalar velocities $u,v$ of masses $m,n$, take $d>=0$ as any function of the previous account that preserves this sign. Compute
$ z=(u-v)/(1+(h d)/2 (1/m+1/n)), quad I=h d z, quad
  (u^+,v^+)=(u-I/m,v+I/n). $
Then $z$ is the midpoint contrast. The pair conserves the momentum of these two scalars and loses exactly $h d z^2$. Assign this to one channel according to the chosen edge, gas–water drag, fluid interior, solid interior or solid interface. Distinct carrier labels define the accounting. Observing total heat alone cannot recover its allocation.
#verified("power_split", "trial_balance", "midpoint_iff", "exchange_momentum", "exchange_balance")

#lead[Theorem 9.][For any initial velocities and oriented mesh, each fixed finite list of node and pair equations determines a unique run. Starting from empty accounts, at each prefix
$ E-E_0+C+sum_(j=1)^5 Q_j=B, quad C>=0, quad Q_j>=0. $
Write $b=2 abs(U)+1$ and $P(b)=b M(b)$ for the compression load at relative speed $b$. Before solving, each element has the bound
$ J_i >= p_i / (E_0+sum_"nodes" h A (P(b) abs(U)+b/2)) > 0. $]

#proof[Apply Theorem 8 or the pair formula and induct. For $r<=b$ bound $P times (U-r/2)+r/2$ by the stated allowance. For $r>b$, $P>=r$ and $U-r/2 < -1/2$ make the supply nonpositive. Finally apply the barrier $E >= p_i/J_i$.]
#verified("conserve", "scheduled", "budget", "uniform_floor", "coupled_schedule")

== Heat feeds back into velocity
In the tank below, each edge uses $d=d_0(1+8 Q)$ where $Q$ is the total heat generated so far in physical volume units. Recomputing this coefficient after every transfer gives a nonlinear response. The heat dependence is spatially global and instantaneous. There is no thermal diffusion equation in this test.

#sc(20, [What a grid certificate guarantees])
== Propagation without a reference trajectory
Start from intervals enclosing the initial state. At each node evaluate $G(w_0)$ for a *single* trial on the entire inherited state box, including every incident deformation. Check orientation at the trial. If $abs(G(w_0))<=B$, apply the same interval
$ [w_0 - B/(2m), w_0+B/(2m)] $
to position, velocity, the receiver and its heat entries. At a pair enclose the explicit midpoint formula on the incoming set, including dependence on accumulated heat. Check each denominator before division. The algorithm may fail to enclose a long or heavily compressed run at a given precision.

#lead[Theorem 10.][If each of these images is enclosed, the final set contains the unique solution of the prescribed discrete equations. For position and velocity the largest component radius over the vertices also bounds the error of their affine interpolants at *every* point of a reference tetrahedron, including on its faces.]
#proof[Apply the residual bound at an arbitrary member of the preceding set, use uniqueness of the pair solution, and induct over the schedule. Barycentric interpolation uses nonnegative coefficients summing to one.]
#verified("node_window", "component_box", "advance_mem", "run_mem", "field_bound")

== No overlap across distant elements
Positive determinants alone are local. Suppose a convex reference tank is covered by finitely many closed cells. On each the common displacement $q$ is affine with linear part $H_i$. Let $L$ bound every absolute row sum of every $H_i$. Then, in the maximum norm,
$ norm((x+q(x))-(y+q(y)))_oo >= (1-L) norm(x-y)_oo. $
Indeed near each point, only cells containing that point can occur. The row estimate from that base point therefore holds locally. Propagate along the straight segment by continuity. This yields injectivity when $L<1$. The code bounds each changed row after every node motion.
#verified("closed_star", "tank_bound", "separation", "no_overlap")

== Which error is measured
The interval balance tests whether zero lies in the range of the reconstructed energy account. A separate diagnostic sums bounds on $abs(w_0 G(w_0))$ at the proposed scalar roots. It measures possible work at those individual trials. Subsequent updates propagate enclosures of the exact roots. Adding the trial diagnostic to the final balance would mix different states.

#mini[The theorem requires correct interval images. Python computes them with integers and outward rounding on a $2^(-112)$ lattice. Lean checks mathematical implications and selected integer comparisons. The mesh generator and interval program remain outside the kernel.]

#sc(21, [A vortex, a surface and a deforming solid])
Divide a $2 times 1 times 1$ tank into cubes of side $1/N$ and each cube into the six coordinate paths. At $N=4$ a sphere of diameter 0.6 at $(1,1/2,1/2)$ selects eight central cubes by their centers. Thus the actual solid is a block of 48 tetrahedra. Water occupies the lower half outside it, with gas above. The mesh has 225 vertices, 460 free components and 1,415 damping pairs.

Use $p=1/2$ throughout, $k=6$ in the solid and zero elsewhere, and densities $1,2,2$ for gas, water and solid. Distribute each mass equally to the vertices. Divide masses and areas by the common volume $1/(6N^3)$ during updates. Report integrated energies above the rest constant. Start a compact gas rotation near $(0.2,0.7,0.5)$ with amplitude parameter 0.08. Normal wall components are fixed except at the gas receiver at $x=0$.

Take $U=1/2$, $h=1/64$. Each sweep visits all active scalar components and then all pairs. Reverse each list on alternate sweeps. The four base damping rates in solver units are $N^2$ times $(1/4,1/16,1/8,1/8)$. At $t=3/32$ the gas curl magnitude exceeds 0.786 in at least one cell. The largest local compression Mach is about 1.313.
#table(columns:(1.35fr,1fr,1.35fr,1fr),align:(left,right,left,right),inset:5pt,
  [*Contribution*],[*Amount*],[*Check*],[*Value*],
  [Shock],[$7.8822 times 10^(-4)$],[Minimum $J$],[0.90905],
  [Gas–water],[$8.1607 times 10^(-7)$],[Row bound $L$],[$<0.143$],
  [Fluid interior],[$1.7880 times 10^(-4)$],[Position radius],[$<1.70 times 10^(-31)$],
  [Solid interior],[$8.1356 times 10^(-10)$],[Velocity radius],[$<2.27 times 10^(-29)$],
  [Solid interface],[$6.7937 times 10^(-7)$],[Trial work sum],[$<1.58 times 10^(-32)$])
#caption[Table 5.][Cumulative losses and checks in dimensionless units. All five lower endpoints exceed zero. The absolute closure residual is below $5.76 times 10^(-30)$. The radii apply to internal dyadic midpoints. Screen rounding is additional.]

== Checking energy independently
The initial mechanical energy above rest is 0.000068693. At the end the supplied work is 0.01447006. Subtract 0.01095877 of reversible compression and 0.00096851 of losses. The remaining 0.00254279 is the mechanical energy increment, to rounding. In the integer record each positive-time account is checked against the initial energy before display rounding.

#lead[Time sensitivity.][For twelve half steps the largest absolute final differences from the original run are $4.283 times 10^(-5)$ in position and $1.729 times 10^(-3)$ in velocity. These discrepancies dwarf the interval radii. Two computations cannot establish a truncation error bound.]
#verified("frame_1", "frame_2", "frame_3", "frame_4", "frame_5", "frame_6")

#sc(22, [Does elastic shear reach the water?])
Remove one input at a time and keep every other setting and index fixed. Compare intervals for each component at the same node in the two runs. Subtract the upper endpoint of one from the lower endpoint of the other, in both directions, and take the positive part. A positive gap witnesses a difference even for the least favorable pair of values.
#table(columns:(1.55fr,1fr,1fr,1fr),align:(left,right,right,right),
  [*Set to zero*],[*Water velocity*],[*Surface height*],[*Shock heat*],
  [Shear stiffness],[$4.82 times 10^(-7)$],[$7.16 times 10^(-7)$],[$1.89 times 10^(-15)$],
  [Initial rotation],[$7.32 times 10^(-4)$],[$1.76 times 10^(-4)$],[$2.14 times 10^(-5)$],
  [Thermal gain],[$3.81 times 10^(-6)$],[$1.70 times 10^(-7)$],[$3.64 times 10^(-8)$],
  [Incident speed],[$2.22 times 10^(-3)$],[$1.39 times 10^(-4)$],[$7.88 times 10^(-4)$])
#caption[Table 6.][Conservative lower bounds on differences. The velocity component is at a water-only node. The height witness for stiffness is a three-phase point. Incident speed zero permits compression by a moving node.]
#verified("separation_ticks", "no_shear", "no_swirl", "no_feedback", "stationary_inlet")

== Excluding the global thermal path
Repeat the stiffness comparison with thermal gain zero *in both runs*. Exclude every water surface node incident to any solid element. For each mesh compare the remaining vertical displacements at the same time $3/32$.
#table(columns:(1.1fr,1fr,1fr,1fr),align:center,
  [*Mesh*],[*Eligible nodes*],[$h=1/64$],[$h=1/128$],
  [$N=4$],[36],[$1.37 times 10^(-8)$],[$1.77 times 10^(-8)$],
  [$N=8$],[128],[$3.41 times 10^(-9)$],[$2.94 times 10^(-9)$])
#caption[Table 7.][Lower gaps from the separate Python study. Refinement also changes the sampled shape. The results show discrete dependence, with no conclusion about a continuum signal speed.]

== Limits of interpretation
Shared nodes carry one velocity. The two interface channels measure tangential differences across neighboring layers. Interior damping acts even on rigid rotation. These are model losses. No independent identification of material heating, angular momentum law or calibration follows. The boundary traces do not solve a moving internal shock.

#ref(9)[For continuum results, Kampschulte et al. construct #link("https://arxiv.org/abs/2304.11809")[weak solutions allowing contact] under different constitutive laws. For the full Euler equations Klingenberg et al. show #link("https://arxiv.org/abs/1912.13074")[nonuniqueness with shocks] for multidimensional Riemann data. Neither result decides uniqueness of a continuum limit of the present mesh.]

#mini[Reproduce Tables 5–6 with #mono("python -m solvers.sweep --controls --refine") and Table 7 with #mono("python -m tests.study_sweep") in the CAE directory. The Lean record checks the supplied integer bounds for all six steps and forty comparisons. The study and time refinement are numerical checks.]

#sc(23, [Which inertia controls a material point?])
#set text(size:12.3pt)
#set par(leading:9.6pt,spacing:11pt)
Use the compact reference region $K subset RR^3$ and measurable partition of Section 2. Let $m$ be the reference mass, with the liquid and solid excesses, and $mu$ the rigidity-weighted volume on the solid. They play different roles. A liquid label carries inertia even where $mu$ vanishes.

== Admissible motions
Choose a real Hilbert space $H$ and three $C^2$ maps $e_i: RR^3 arrow.r H$. For $q,v in H$ define
$ u_i (q,X) = ⟨ e_i (X),q ⟩, quad chi_q (X)=X+u(q,X), quad F_q = I+nabla_X u(q,X). $
The configuration domain consists of $q$ with $J_q = det F_q >0$ at every $X in K$. This is open by compactness. The representation allows infinitely many modes. The functionals for displacement and gradient are inner products with $e_i$ and $partial_j e_i$ respectively. Their range and the kinetic cost depend on the choice of $e_i$ and $H$. We do not assume that every displacement is represented or that the representation is faithful.

#lead[Mass form.][
$ M(v,w)=alpha ⟨ v,w ⟩ + integral_K u(v,X) dot u(w,X) dif m(X). $
Require $alpha>=0$ and $M(v,v)>=kappa norm(v)^2$ for some $kappa>0$. The form is bounded. Lax–Milgram gives an inverse of norm at most $1/kappa$. For $alpha=1$ take $kappa=1$.]
#verified("mass_formula", "coercive", "solve_work", "solve_bound")

== Why the extra term matters
For an arbitrarily small $a>0$ try the transverse test field
$ u_1 (X)=a sin(n(X_0-P_0)), quad u_0=u_2=0. $
Its ordinary kinetic cost is at most $a^2 m(K)/2$. Its shear at $P$ is $a n$, with $J=1$ everywhere. Moving the same ripple to component zero and choosing $n=-2/a$ gives $J(P)=-1$. No fixed mass-norm representer for the point derivative works on all these fields. This obstruction concerns estimates on test fields. It does not establish failure of the unregularized dynamics.
#verified("small_inversion", "shear_below_energy", "no_mass_representer")

== A separate obstruction to uniqueness
The earlier thermal model in #mono("continuum_barrier.lean") allows $w'=2 A' sqrt(w)$ with a prescribed nonnegative onset $A$. Both $w=0$ and $w=A^2$ solve it from the same zero data. They even agree on all eight aggregate readings in the constructed example. The present force law is locally Lipschitz and omits this exchange rule. Its uniqueness conclusion cannot cover that larger class.

#block(above: 10pt, grid(columns:(28pt,1fr), [#head("[10]")], [Liu and Younes, #link("https://arxiv.org/abs/2501.04031")[A continuous scale space of diffeomorphisms], also use Hilbert spaces of vector fields. Their deformation matching problem differs from the reference-coordinate acceleration law here.]))

#sc(24, [An equation tested against material fields])
Let $s=op("tr")(F^T F)$ and $J=det F$. The pressure term includes the fixed external pressure potential. The energy and its work against $w in H$ are
$ W(q)=integral_K p(J^(-1)+J) dif X + integral_K s(s-3J^(2/3))/3 dif mu, $
$ cal(P)(q,w) = integral_K P_p : nabla u(w) dif X + integral_K P_s : nabla u(w) dif mu. $
Here $P_p,P_s$ are the respective derivatives with respect to $F$. Both terms in $W$ are nonnegative. Differentiating under the integrals gives $dot(W)=cal(P)(q,v)$ when $dot(q)=v$. The stress representative $G$ satisfies $⟨ G(q),w ⟩=cal(P)(q,w)$.
#verified("density_rate", "stress_work", "stored_rate", "stored_nonneg")

== Loading and losses
Each observation uses a $C^1$ vector $b(X) in H$ and a finite measure supported on a compact set. Write $l_b (v)=⟨ b(X),v ⟩$. For the inlet let $r=U-l_b (v)$ with prescribed $C^1$ wind $U$. Integrate the push, shock heat, reversible part and supply of Section 18. The load is $L(v)=integral "push"(r)b dif nu$. The inlet is a local receiver law with no upper speed cutoff. If $r<=0$, the receiver is inactive. At positive $r$ the shock-relative upstream Mach number is
$ (3r + sqrt(9r^2+16))/4 > 1 . $
This parameter does not specify the Mach field in the interior.

For four further observations integrate $l_i (v)b_i$ to obtain $D_i (v)$, and $l_i (v)^2$ to obtain $d_i (v)$. Let $Q$ be the sum of the five accumulated losses and $c=1+g max(Q,0)$ with $g>=0$. Starting all accounts at zero, solve
$ M(dot(v),w)+cal(P)(q,w)=⟨ L(v)-c sum_i D_i (v),w ⟩ quad (forall w in H), $
$ dot(Q)_i = c d_i (v), quad dot(Q)_"sh" = integral "heat"(r) dif nu . $
Accumulate recoverable compression $R$ and supplied work $I$ separately. The five rates are nonnegative. This choice couples the total loss back to motion. No temperature equation is postulated. Testing by $v$ gives the exact identity
$ [M(v,v)/2 + W(q)]_0^t + Q(t) + R(t) = I(t). $
#verified("weak_iff", "applied_power", "conserved", "ledger")

#mini[All phases use one placement. The momentum balance uses the selected test space. The inlet traces impose no interior wave propagation or independent gas and liquid velocities.]

#sc(25, [The precise obstruction to continuation])
#lead[Theorem.][For any positive initial determinant and any velocity in $H$, the tested equation has a local solution. Solutions agree wherever their forward time intervals overlap. Failure of existence through a finite $T>=0$ is equivalent to the following event.]

There are $0 < b <= T$, a solution on $[0,b)$, a limit $q(t) arrow.r a$ in $H$ as $t arrow.r b^(-)$, and at least one *fixed label* $P in K$ with $J_a (P)=0$. This is a criterion along a trajectory. It does not predict collapse from initial geometry alone. The result imposes no smallness assumption on initial velocity, and gives no uniform lower bound on lifetime as velocity grows.
#verified("continuous_motion", "collapse_iff", "continue_placement")

== Proof
Compactness in the labels makes the local Lipschitz constants uniform under integration, including the switch at zero compression. Invert $M$ and apply local Banach-space existence and uniqueness. Write $C$ for the integral of the inlet ceiling of Section 19 over the inlet measure. With $E_0=M(v_0,v_0)/2+W(q_0)$ we have
$ norm(v) <= V = sqrt(2(E_0+T C)/kappa), quad Q <= E_0 + T C. $
Bounded velocity gives the limiting placement. If its determinant stays positive, the stress remains bounded near the limit. The probes are bounded in the labels, so the loads and rates are bounded even in infinite dimension. Acceleration and all accounts now have bounded rates. Their limits allow a local restart. Conversely, a solution through a collapse would agree before $b$ and inherit the zero determinant by continuity.
#verified("field_lip", "ports_bounded", "continue_path", "control")

== Two useful consequences
It suffices that the closed ball of radius $V T$ about $q_0$ lie in the configuration domain. Positive determinant alone does not exclude overlap. A strictly positive initial lower bound on the ratio of image distance to reference distance persists locally, even for a nonconvex body.

If $e_i (X)$ depends only on coordinates with index below $i$, the gradient is triangular with diagonal one. Recovery of labels in coordinate order proves injectivity for all amplitudes. A single trajectory exists for all forward times and transports common phase boundaries exactly. Indeed, compactness gives the image of each closure. For disjoint labels, intersecting two closures gives the common boundary, and injectivity permits intersection before mapping.
#verified("horizon", "stable_separation", "global_interfaces")

#sc(26, [From a weak residual to a field bound])
Write $x=(q,v,z)$ with the seven accumulated entries in $z$. Use a maximum norm across blocks and accounts. A continuous trial $y$ with right derivative $d$ can be checked without knowing an exact trajectory. At each instant require the kinematic and account residuals to be at most $epsilon$ in norm, and require
$ abs(M(d_v,w)+cal(P)(y_q,w)-⟨ L-c sum_i D_i,w ⟩)
    <= kappa epsilon norm(w) quad (forall w in H). $
Loads and rates use the trial state. Testing with the acceleration error and using coercivity gives $norm(d-f(y))<=epsilon$ for the state field $f$.
#verified("defect_bound", "approximate")

== What a finite test can miss
With an orthonormal family, the squared dual residual is the sum of the observed squares plus the squared norm in the orthogonal complement. A bound on this last term is necessary in general. To see why, choose a vector orthogonal to all test directions and apply the inverse mass operator to it. Scale this change of acceleration without changing any of the tested inner products. In infinite dimension any finite set of test directions can give zero residuals, even with exact kinematics and accounts, while the error in the derivative is arbitrarily large.
#verified("projected_norm", "defect_of_projection", "insufficient_tests")

== Existence and error on the same interval
Suppose the initial mismatch is at most $delta$, and $f$ has Lipschitz constant $k$ on a valid set containing every closed radius-$r$ ball about $y(t)$. Put
$ B(t)=delta exp(k t) + epsilon (exp(k t)-1)/k, quad B(t) = delta + epsilon t " if " k=0 . $
If $B(T)<=r$ with $r>0$, there exists a unique solution through $T$ and $norm(x(t)-y(t))<=B(t)$. The proof first retracts onto the moving balls. Radial retraction costs a factor of two in the Lipschitz estimate for the auxiliary field. It never increases distance to the center, so the comparison retains the original exponent $k$.
#verified("tube_path", "tube_bound", "certified")

A common bound $A$ for the three evaluation vectors and their nine derivatives gives $A B(t)$ for placement, velocity and both spatial gradients at every label, in component maximum norms. With injective placements the same distance reaches a corresponding point on the other common boundary. A signed energy discrepancy is recorded separately. It cannot identify the cause of heating.
#verified("all_labels", "moving_front", "signed_account")

#sc(27, [Can shear alone start the motion?])
Use the reference cube $[-1,1]^3$ with water below $X_1=0$ and a solid ball of radius $1/4$ centered at $(-1/2,-1/2,0)$. The gas, water and solid densities are $1,2,3$. Set $p=1$ and use unit solid rigidity. Set $alpha=1$ and $H=RR$ with a single transverse mode
$ chi_q (X)=(X_0, X_1+q(1+X_0^2), X_2), quad q(0)=1, quad v(0)=0 . $
The unit determinant eliminates the volumetric stress in the test along this mode. This is a *prestrained* initial condition. The water surface is already curved at release. The whole body, including its outer boundary, is free to move within this family. Section 25 applies for all forward times.

== A strict comparison
For simple shear of slope $d$, the stress work in the displacement direction is
$ integral_K (2 + 4 d^2/3)d^2 dif mu. $
Here $d=2X_0$ initially. The expression is positive since the slope is nonzero on an open part of the solid. With zero incident speed, the applied force vanishes at rest. Consequently $M(dot(v)(0),1)<0$. The amplitude starts falling. Setting only rigidity to zero leaves the same configuration stationary at all times.
#verified("shear_work", "immersed", "start_falls", "no_motion")

#lead[Interface signal.][For all sufficiently small positive times the entire common boundary trace $(z,q(t)(1+z^2),0)$, $abs(z)<=1$, lies strictly below its stationary counterpart. Both solutions have unit determinant.]
#verified("bent_surface", "water_signal", "triangular_volume")

== What causes the five positive entries?
Use unit point measures with inlet reading $v$ and four readings $i v$ for $i=1,2,3,4$. The respective damping rates are $c i^2 v^2$. These are proportional channels, so the experiment does not identify four independent physical mechanisms. The fifth rate comes from compression at $r=-v>0$. Its local piston traces satisfy the jump and entropy tests with Mach greater than one. The normal in the one-dimensional piston problem is a local coordinate. It is not mapped to the normal of the curved water surface. There is no proof of vortex interaction here. The moving-mode calculation and the mesh experiment of Section 21 are separate. Even at zero wind its supply rate is $r(1-"push"(r))/2$ on this branch.
#verified("release", "active_shock", "sensor_loss")

#sc(28, [Enclosing the water surface in time])
For $f=1+X_0^2$ define $M=1+integral f^2 dif m$, $A=integral 8X_0^2 dif mu$ and $B=integral (64/3)X_0^4 dif mu$. The spatial equation reduces exactly to
$ dot(q)=v, quad M dot(v) = "push"(-v)-30c v-A q-B q^3 . $
Subtracting the pressure constant leaves mechanical energy $M v^2/2+A q^2/2+B q^4/4$. Include all seven accounts when advancing this equation.
#verified("mode_mass", "mode_work", "reduced", "reduced_energy")

== Proof of the time step
For every starting state in $X$, enclose all rates on an open set $U ⊇ X$ in a closed convex set $D$. Check $X+s D ⊆ U$ for $0<=s<=h$ and $X+h D ⊆ V$. At a first exit, the average rate up to that time still lies in $D$. This places the endpoint inside $U$, a contradiction. Iteration proves membership in the final box. An amplitude radius $rho$ gives $2rho$ for the placement and shear errors throughout the cube.
#verified("step_enclosure", "validated_motion", "surface_error")

== Numerical replay at time $1/2$
Take $g=1$. The half-cube of water adds one mass unit per volume, then the ball adds one more. The ball has volume $pi/48$, with coordinate moments $21/80$ and $731/8960$ of orders two and four. Thus $M=117/5+2879pi/(48 ⋅ 1792)$, $A=7pi/160$, $B=731pi/20160$. Python uses outward rounding in units of $2^(-112)$.
#table(columns:(.8fr,1.7fr,1.1fr,1.1fr),align:center,inset:5pt,
  [*Steps*],[*Central height*],[*Position*],[*Velocity*],
  [32],[$[0.998858,0.998971]$],[$1.127 times 10^(-4)$],[$1.496 times 10^(-4)$],
  [128],[$[0.998900,0.998929]$],[$2.809 times 10^(-5)$],[$3.730 times 10^(-5)$],
  [512],[$[0.998911,0.998919]$],[$7.019 times 10^(-6)$],[$9.321 times 10^(-6)$])
#caption[Table 8.][Conservative displays of endpoint intervals and maximum errors about the unrounded midpoint estimates, in dimensionless units. The full field uses a single mode.]

Shock heat lies in $[2.258,2.292] times 10^(-9)$ at 512 steps. The signed balance interval extends to about $± 5.33 times 10^(-6)$. Its width precludes recovering this heat from a net imbalance. The inlet law supplies the separate estimate.

A second integrator (DOP853) gave values inside all 153 reported state intervals on the finest run. An independent rational replay checked all 512 boxes. It recomputed the moment brackets with a different series for $pi$ and used rational bounds on every square root.

#block(above:10pt)[#mini[Run #mono("python -m solvers.medium") in the CAE directory. Lean verifies reduction to integral coefficients and the real enclosure theorem. Evaluation of the moments and all integer panel checks take place outside Lean. No convergence to an unregularized flow is inferred.]]

#let longref(no, body) = block(above: 10pt, below: 5pt, width: 100%,
  grid(columns:(26pt,1fr), [#head("[" + str(no) + "]")], [#body]))
#sc(29, [When does ordinary mass suffice?])
#set text(size:12.4pt)
#set par(leading:10.4pt,spacing:11pt)
Write $G(v,w)=integral_K u(v,X) dot u(w,X) dif m(X)$, so that $M=G+alpha I$ in operator notation. Call the modes *visible* when $u(v,X)=0$ for all $X in K$ implies $v=0$. Keep the three evaluation maps of Section 23 fixed.

#lead[Equivalence.][The following statements are equivalent for this Hilbert space.
+ For each $z in H$ there is some $a in H$ with $G(a,w)=⟨z,w⟩$ for every $w in H$.
+ There is a constant $kappa>0$ with $G(v,v)>=kappa norm(v)^2$ for every $v$.
+ The space is finite dimensional and the modes are visible.]
#verified("all_loads_iff", "bare_iff", "physical_mass")

== From solvability to a uniform bound
Identify $H$ with its dual. The first condition and the open mapping theorem give a preimage $a$ of $v$ with $norm(a)<=C norm(v)$ for one $C>0$. No linear selection is needed. Positivity gives
$ 0 <= G(C v-a,C v-a)
  = C^2 G(v,v)-2C norm(v)^2 + ⟨v,a⟩ . $
Thus $kappa=1/C$ works. The converse follows by coercivity.
#verified("floor_of_all_loads", "solve_work")

== Why the dimension enters
Apply Bessel's inequality separately to each $e_i (X)$, then integrate. Any $n$ orthonormal directions $v_j$ on which the bound holds satisfy
$ n kappa <= sum_(j=1)^n G(v_j,v_j) <= integral_K sum_i norm(e_i (X))^2 dif m(X) < infinity . $
The last integral stays fixed when the orthonormal family changes. Thus the bound forces finite dimension and also visibility. Conversely, mass detects a continuous field that is nonzero at even one label, since $K$ is the closure of its interior and mass dominates volume. Minimize on the finite-dimensional unit sphere, treating the zero space separately.
#verified("card_mul_mass_floor_le", "finite_of_mass_floor", "mass_floor_of_visible")

For a sequence of subspaces of one fixed representation the best possible lower bound is at most the integral divided by the dimension. Increasing the number of directions therefore prevents a positive uniform estimate in the fixed $H$ norm. A changing evaluation map or a different state norm requires a separate argument.

#longref(11)[#mini[Moeller and Ullrich, #link("https://doi.org/10.1007/s43670-021-00013-3")[sampling in spaces with finite kernel trace], §4. Finite trace and Hilbert–Schmidt embedding are classical. Here the estimate limits the dynamics driven by the probes of Section 30.]]

#sc(30, [A test at any fixed compression Mach])
Fix a valid initial displacement $q$, an arbitrary initial velocity $v$, the four dissipation laws and their gain. Set $alpha=0$ directly in the tested equation. This prescription makes sense even when the mass operator has no bounded inverse. A solution must have an acceleration in $H$ at time zero.

== A family of experiments
For any prescribed $cal(M)>1$ take a unit point measure and a constant probe $d in H$. Use a constant wind for the entire trajectory, chosen separately in each experiment,
$ r_0 = 2(cal(M)^2-1)/(3 cal(M)), quad U_d = r_0 + ⟨d,v⟩ . $
At release the relative closing speed is $r_0>0$. The positive root of $2m^2-3r_0 m-2=0$ is $cal(M)$. Thus the initial shock-relative Mach number is identical across probes. Later values depend on motion.
#verified("prescribed", "launch_mach", "launch_difference")

#lead[Local criterion.][Choose any center $d_0$ and any radius $epsilon>0$. Every probe in this open ball admits an ordinary-mass trajectory on some positive interval exactly when the modes are visible and finite dimensional. Lifetimes may differ.]
#verified("launch_ball_iff")

== Proof and interpretation
Suppose the experiments have solutions. Given $z in H$, take $s=epsilon/(1+norm(z))$ and subtract the initial momentum tests at $d_0$ and $d_0+s z$. Stress and all four drag forces cancel. With $p="push"(r_0)>0$ this leaves
$ G(a_1-a_0,w)=p s ⟨ z,w ⟩ . $
Division by $p s$ gives an acceleration for any load. Section 29 applies. Conversely, with a positive mass bound the local result of Section 25 applies for every inlet.

== What the negative result rules out
For infinite-dimensional $H$ there is therefore a failing probe in *every* open ball, even at prescribed compression Mach. The experiment permits arbitrary generalized probes with adjusted wind. This conclusion does not assert failure for a fixed physical pressure distribution, for weaker acceleration spaces, or for all infinite-dimensional continuum equations.

#lead[Quantifiers.][A probe is a bounded linear observation of the generalized velocity. At fixed wind, changing that observation would usually change the relative compression. This argument varies wind and probe together. In particular, the conclusion gives no criterion for solvability when the probes must arise from a specified surface normal.]

#sc(31, [Removing a small added inertia])
In the visible finite-dimensional regime, the same solution concept now covers ordinary mass, arbitrary inlet measures of Section 24 and positive shifts of the mass. The zero-shift equation is tested with the integral alone.

#lead[Persistence.][Take any trajectory $y$ of the ordinary law through $T >= 0$ with positive determinant. For some $C,rho>0$, each added weight $0<=r<=rho$ admits a trajectory $x_r$ from the same state through $T$, unique on that interval, with
$ sup_(0<=t<=T) norm(x_r (t)-y(t)) <= C r . $
This includes velocity and all seven accounts. One more constant bounds both spatial fields and both gradients uniformly in every material label.]
#verified("ordinary_iff", "trajectory_limit", "ordinary_regime", "all_labels")

== No growth of the local Lipschitz constant
Let $a=M^(-1) z$ and $d=(M+r I)^(-1)z$ for any coercive base mass with lower bound $kappa$. Subtraction gives
$ d-a=-(M+r I)^(-1) r a, quad norm(d-a)<= r norm(a)/kappa . $
Also $0<=M(a-d,a-d)=r⟨ d,a-d ⟩$. Hence $norm(d)<=norm(a)$, including $r=0$. Apply this to a difference of two net forces. Only the acceleration component of the state field changes, so any Lipschitz bound in the maximum norm still works.
#verified("inverse_delta", "inverse_contract", "shifted_lip")

== Uniformity along the path
Compactness gives a neighborhood of the image of $y$ with a common radius $R>0$ and Lipschitz constant $k$. A compact cover of pairs handles the diagonal by local estimates and separated pairs by continuity of the distance ratio. Let $A$ bound the original acceleration on the path. The residual of $y$ for the shifted equation is at most $r A/kappa$. Use Section 26 with zero initial mismatch. Take
$ C=max(1,(A/kappa)(exp(k T)-1)/k), quad rho=R/C, $
with the continuous value at $k=0$. Section 29 precludes reading this as a bound independent of resolution for one fixed infinite family.
#verified("compact_lip", "field_shift", "bound_scale")

#sc(32, [Translation coupled to a shear mode])
Release the same prestrained solid as in Section 27. Allow translation $a$ as well as shear amplitude $b$. With $z=X_0$ the vertical displacement is
$ a+b f(z), quad f(z)=1+z^2, quad (a,b)(0)=(0,1). $
The initial velocity is zero. At $z=0,1$ the two heights determine both amplitudes, hence the modes are visible. The triangular map transports the gas–liquid boundary for all forward times. The three phases still share the map.
#verified("duo_visible", "duo_triangular", "duo_surface")

== The full mass matrix
Let $m_i=integral_K f^i dif m$ for $i=0,1,2$. For $alpha>=0$ set
$ M_alpha=mat(m_0+alpha,m_1; m_1,m_2+alpha), quad D=det M_alpha>0 . $
The translation does no elastic work. With $A,B$ from Section 28, stored energy above the pressure constant is $A b^2/2+B b^4/4$. For velocity $V=(x,y)$ the kinetic term is $V^T M_alpha V/2$. Omitting the cross term changes the acceleration.
#verified("duo_mass", "det_pos", "duo_work", "twin_energy")

== Observations and loads
Use unit point measures, zero inlet wind and gain one. Take rows
$ C=mat(1,1; 1,2; 1,5/4; 0,1), quad C^T C=mat(3,17/4;17/4,121/16) . $
They sample vertical velocity at the center, edge, initial center label of the solid and the difference between edge and center. The last is a relative velocity between two labels. All four readings come from two coordinates. The edge also drives the local compression law. With $u=x+2y$ and $c=1+max(Q,0)$,
$ M_alpha dot(V) = "push"(-u) vec(1,2) - c C^T C V - vec(0,A b+B b^3) . $
Accumulate $c (C V)_i^2$ and $"heat"(-u)$, plus the two work accounts. These observations differ from Section 27. In Sections 32–35 only the added inertia varies.
#verified("twin_field", "gram_forcing", "packed_eq")

== Mass and numerical error
The shift affects the two diagonal entries equally. It also changes the work needed to start translation. In the following comparison the interval integrator encloses the solution for each specified weight individually. Section 31 addresses the distinct question of the difference between two solutions at different weights.

#sc(33, [Which way does the water move?])
#lead[Direction at release.][Put $alpha_"c" = m_1-m_0$. The edge descends for every added weight. For all sufficiently small positive times the center rises if $alpha<=alpha_"c"$ and descends if $alpha>alpha_"c"$. The equality case has zero initial central acceleration.]
#verified("initial_center", "initial_edge", "center_tie", "departing")

Writing $K=A+B>0$, inversion of the full mass matrix at rest gives
$ dot(x)(0)=m_1 K/D, quad dot(y)(0)=-(m_0+alpha)K/D . $
A positive-volume set has $1<f<2$, so $m_0<m_1<2m_0$. Adding the accelerations at weights $1$ and $2$ gives the two signs. A nonzero acceleration at rest fixes the signs of velocity and displacement change just after release. In particular, ordinary mass gives opposite motions.
#verified("interior_ratio", "twin_start", "response", "physical_release")

== A vanishing initial signal
For the reading $x+s y$ the exceptional condition is $m_1=s(m_0+alpha)$. Then the first momentum row becomes
$ (m_0+alpha)(dot(x)+s dot(y)) = "push"(-u)-c(3x+17y/4). $
If $s<17/12$, the initial derivative of the last parenthesis is $(17/4-3s) dot(y)(0)<0$. The right side is therefore strictly positive just after release. This covers both $s=1$ and $s=5/4$, including their exceptional weights.
#verified("zero_accel_response", "inclusion_motion", "translation_positive")

== Positivity persists for the cumulative quantities
All four readings are nonzero and the edge compresses on a common open interval after release. Hence all five accumulated losses are strictly positive at every $t>0$, by strict growth first and monotonicity thereafter. The local compressive traces obey the jump and strict entropy conditions. The proof allows instantaneous rates to drop to zero later. Only the initial short interval carries the sign conclusion without further calculation.
#verified("five_forever", "edge_shock", "ledger")

#let profileplot(title, middle, edge, scale) = block(width: 216pt, height: 88pt, [
  #place(top + left, dx:0pt, dy:0pt, text(size:10pt,weight:"bold",fill:teal,title))
  #place(top + left, dx:0pt,dy:19pt,line(length:208pt,stroke:0.4pt+rule))
  #place(top + left, dx:0pt,dy:40pt,line(length:208pt,stroke:0.65pt+grey))
  #place(top + left, dx:0pt,dy:74pt,line(length:208pt,stroke:0.4pt+rule))
  #for j in range(80) {
    let point(i) = (i*2.6pt,40pt-32pt*(middle+(edge - middle)*calc.pow((i - 40)/40,2))/scale)
    place(top + left,line(start:point(j),end:point(j+1),stroke:1.4pt+teal))
  }
  #for x in (0,104,208) {
    let y = if x == 104 {middle} else {edge}
    place(top + left,dx:x*1pt-2pt,dy:38pt-32pt*y/scale,
      circle(radius:2pt, fill:if y < 0 {rust} else {teal}))
  }
])
#block(above:12pt, grid(columns:(1fr,1fr),column-gutter:16pt,
  profileplot([Ordinary mass],2.142774,-4.169553,4.2),
  profileplot([Added weight 5],-0.028348,-0.650324,0.66)))
#caption[Figure 3.][Change of height against $z in [-1,1]$ at $t=1/4$. The dark line is zero. Each panel has its own vertical scale. The edge drops by about 0.00417 on the left and 0.00065 on the right. Curves use the quadratic profile and rounded endpoint estimates.]

#sc(34, [A time certificate for five losses])
Evaluate the reduced right side by multiplying the adjugate of $M_alpha$ into the fixed matrix $C^T C$ before substituting intervals for $x,y$. This preserves cancellations. All eleven real components agree with the tested dynamics. First enclose entire swept steps by Section 28. A common constraint on every derivative box then holds at *all* intermediate times.
#verified("packed_enclosure", "swept_bound", "heat_enclosure")

== Quantitative lower bounds
Let $k_i>=0$ bound $abs((C dot(V))_i)$ from below on $[0,T]$ and require $dot(u)<=-k_2$ (rows numbered from one). The mean value theorem, zero initial velocity and $c>=1$ give
$ Q_i (t)>=k_i^2 t^3/3, quad Q_"sh"(t)>= k_2^3 t^4/16 . $
Indeed, for $r>=0$ the Mach relation gives $"heat"(r)=(3/4)m^2 r^3/(m^2+2)>=r^3/4$ where $m>=1$. For ordinary mass the 512 boxes certify $k=(0.05024,0.09102,0.01389,0.14406)$. With $alpha=1$, the acceleration at the solid label is below $-0.00123$ on the first panel and above $0.00035$ on the last. Continuity rules out a positive lower bound on its magnitude over the full interval.
#verified("speed_sample", "shock_floor", "five_floors")

== A tighter endpoint without energy cancellation
In all four runs the certified edge acceleration is negative and total heat is nonnegative. Use the smooth branch $r=-u$, $c=1+Q$ along the path. For each component $g$ on a panel with local time $s in [0,h]$, evaluate
$ g(0)+h g'(0)+h^2 g''(0)/2 + h^3 [l,u_3]/6, $
where $l<=g'''(s)<=u_3$ on the open panel. To prove inclusion, replace $0$ by $s$, $h$ by $h-s$ and the interval by either endpoint $j$. The derivative is $(h-s)^2(g'''(s)-j)/2$. Its sign proves the bound, including a one-sided extension at zero.

In the implementation, apply the chain rule to the state field $F$ along each solution. First use $F$ and $D F F$ at the left endpoint. Bound $D^2 F[F,F]+D F(D F F)$ on the entire swept box. The extension to the smooth branch is only needed on the true path. Boxes can straddle the switching set. The box calculations need no simultaneous intermediate time for all components.

#mini[The separate Lean check of #mono("duo_taylor.lean") proves this scalar rule. Differentiating the specific branch, bounding its derivatives and evaluating the panels remain external checks.]
#longref(12)[#mini[Neher, Jackson and Nedialkov, #link("https://www.cs.toronto.edu/pub/reports/na/Taylor_Models_ODES_2006.pdf")[On Taylor Model Based Integration of ODEs]. Taylor enclosures have a substantial prior literature. Here each scalar remainder uses the previously certified swept box.]]

#sc(35, [Can the smallest heat be resolved?])
#lead[Four runs.][At each of 16 positive observation times $t=j/64$ through $1/4$, every one of the five lower endpoints exceeds twice the upper bound on the absolute energy discrepancy. This compares separate interval evaluations. The scalar balance alone cannot determine five unknown losses.]

Use the cube and ball moments in Section 28. With $V=pi/48$ one gets $m_0=12+V$, $m_1=16+101V/80$, $m_2=112/5+2879V/1792$. The threshold is $4+21V/80 approx 4.01718058$.
#table(columns:(.6fr,.8fr,1.7fr,1.7fr),align:center,inset:4pt,
  [*Weight*],[*Steps*],[*Center height*],[*Edge height*],
  [0],[512],[$[1.00214277,1.00214278]$],[$[1.99583044,1.99583045]$],
  [1],[512],[$[1.00048215,1.00048216]$],[$[1.99846775,1.99846776]$],
  [4],[1024],[$[1.00000929,1.00000930]$],[$[1.99927262,1.99927263]$],
  [5],[512],[$[0.99997165,0.99997166]$],[$[1.99934967,1.99934968]$])
#caption[Table 9.][Outward bounds at $t=1/4$ in dimensionless units. Initial heights are 1 and 2. At weight 4, 512 steps failed the first observation's center-loss test. Doubling the panel count resolved it. The failed comparison is also tested.]

== Ordinary mass at the final time
The full surface error radius is below $9.756 times 10^(-11)$ and the velocity radius below $4.192 times 10^(-10)$ about internal midpoint estimates. The signed energy discrepancy uses $Delta E + Q + R - I$. Its absolute bound falls from $5.208 times 10^(-4)$ to $6.651 times 10^(-10)$ on the same 512 panels. Shock heat lies in $[5.403028,5.403033] times 10^(-7)$. The energy identity is never used to tighten a state box.
#verified("all_heights", "signed_account")

#table(columns:(1.2fr,1.5fr,1.2fr,1.5fr),align:(left,right,left,right),inset:3.8pt,
  [*Quantity*],[*Interval*],[*Quantity*],[*Interval*],
  [Center],[$[23.70953,23.70955]$],[Edge],[$[89.13241,89.13245]$],
  [Solid label],[$[1.66917,1.66919]$],[Difference],[$[204.77910,204.77912]$],
  [Shock],[$[0.54030,0.54031]$],[Closure],[$[-0.000666,0.000663]$])
#caption[Table 10.][All entries in units of $10^(-6)$. Closure is the signed discrepancy. It is excluded from the sum of irreversible losses.]

== Reproducibility and scope
The solver uses outward intervals at 112 fractional bits. A second implementation integrates the ball slices independently and checks the refined recurrence using 192 fractional bits and normalized power series. These checks do not bound spatial modeling error, identify physical losses from measurements or propagate an interior shock through a vortex.

#longref(13)[#mini[Chiodaroli and Kreml, #link("https://arxiv.org/abs/1704.01747")[Non-uniqueness of admissible weak solutions to the Riemann problem for the isentropic Euler equations]. Their multidimensional Euler examples illustrate why a uniqueness statement depends on the choice of equation and solution class. They concern a different system.]]

#sc(36, [Which forces admit an acceleration?])
#set text(size:12.45pt)
#set par(leading:10.4pt,spacing:11pt)
The negative result of Section 30 concerns an open ball of loads. We now determine which individual loads work. Let $A$ represent ordinary material mass on the real Hilbert space $H$, with $⟨A v,w⟩=G(v,w)$. Keep the visibility hypothesis of Section 29. The operator is bounded, positive and self-adjoint. It is injective because a zero quadratic form implies zero displacement throughout the material. Its range is dense since the orthogonal complement is its kernel.

#lead[Exact force test.][For $z in H$ and $C>=0$ there is an $a$ with $A a=z$ and $norm(a)<=C$ exactly when
$ abs(⟨z,w⟩) <= C norm(A w) quad "for every" w in H. $]
#proof[Define a linear functional by $A w mapsto ⟨z,w⟩$. The test gives a bound $C$ in the inherited norm. Extend it by Hahn–Banach and represent it by a vector $a$. Symmetry gives the equation. The converse follows from Cauchy–Schwarz.]
#verified("gram_inj", "gram_dense", "dominated_load")

== From a force to a trajectory
At state $y=(q,v,Z)$ write $F(y)$ for applied load minus internal stress. Apply the test to $F(y)$ with some finite bound at each admissible point. On a neighborhood of each point require the same test on $F(y)-F(y')$ with bound $K norm(y-y')$. These two requirements are together equivalent to a locally Lipschitz acceleration solving $A a(y)=F(y)$. Uniqueness of the preimage makes the pointwise choices consistent. The open-set evolution argument of Section 25 now gives local existence and uniqueness for the ordinary weak tests.
#verified("lift_iff", "ordinary_path_iff", "ordinary_local", "ordinary_unique")

== A posteriori test
For trial acceleration $b$ use the force test on $A b-F(y)$. Its best constant is exactly $norm(b-a(y))$. If this and the kinematic and account residuals are bounded by $epsilon$, the tube argument of Section 26 controls every material point, including both gradients. This needs control over every test direction, a valid tube and a Lipschitz constant on it. A small residual in the original force norm alone can miss a large acceleration error.
#verified("physical_residual", "ordinary_certified")

#sc(37, [Removing inertia without a mass floor])
Let $r>0$ and $P_r=(A+r I)^(-1) A$. For a physical acceleration $a$ write $v=P_r a$. Positivity and $A(a-v)=r v$ give $⟨v,a-v⟩>=0$. Thus
$ norm(P_r a)^2 + norm((I-P_r)a)^2 <= norm(a)^2 . $
Both maps are contractions in the nonexpansive sense. On $a=A u$ the bias equals $r P_r u$. Splitting an arbitrary $a$ at $A u$ gives the estimate below for a perturbed load $z$.

#lead[Load error and bias.][$ norm((A+r I)^(-1) z-a) <= norm(z-A a)/r + norm(a-A u) + r norm(u). $
The right side is valid for every $u$. Smaller added mass reduces the last term and amplifies force error in the first.]
#verified("filtered_energy", "filtered_error", "penalized_error")

== A converse and a uniform limit
The regularized response to fixed $z$ stays within a ball of radius $C>=0$ for all $r>0$ precisely when the ordinary equation has a solution in that ball. Indeed the regularized equation bounds $abs(⟨z,w⟩)$ by $C(norm(A w)+r norm(w))$. Send $r$ to zero and use Section 36. If this fails at radius $C$, the response exceeds $C$ for all sufficiently small $r$.

For a compact set of accelerations choose approximants $A u$ within half the desired tolerance. A finite subcover bounds the required $norm(u)$ uniformly. This yields uniform convergence on that compact set.
#verified("penalized_bound_iff", "penalized_escape", "filtered_compact")

== Persistence of a physical path
Take a solution through $T$ satisfying the hypotheses of Section 36. Only the acceleration component of its vector field changes, from $a(y)$ to $P_r a(y)$. The original local Lipschitz bound still works in the maximum norm. Thicken the compact set of pairs of path points inside the open comparison set of Section 31. The resulting tube need not be compact. The uniform acceleration bias on the path tends to zero. Section 26 gives existence up to $T$ for small $r$, with uniform convergence of the state and both spatial gradients. The theorem supplies no universal linear rate.
#verified("regularized_lip", "remove_inertia")
#longref(14)[#mini[For the underlying Lavrentiev regularization see #link("https://arxiv.org/abs/1607.04879")[Plato (2016)] and #link("https://arxiv.org/abs/1506.01803")[Hofmann, Kaltenbacher and Resmerita (2015)]. The path argument also uses the material evolution law.]]

#sc(38, [Global motion under a stress condition])
Let the displacement be triangular as in Section 27. Each component can depend on earlier coordinates. Every placement is injective and has unit determinant. Keep arbitrary compactly supported port measures, smooth probes, wind and nonnegative gain from Section 24. Replace each probe $d$ by $A d$ in both the velocity measurement and the applied force.

#lead[Global result.][Suppose the modes are visible and the internal stress vector is $A R(A q)$ for some locally Lipschitz $R:H arrow.r H$. For every $q_0,v_0 in H$ there is one forward solution of the ordinary material tests. It transports the common frontiers of any two disjoint material subsets. The signed work balance holds through every time, and the added-mass limit of Section 37 holds on every finite interval.]
#verified("physical_global", "weighted_applied", "weighted_changes")

== Why this is enough
Write $f(v,Z)$ and $b(v,Z)$ for the original applied load and account rates. Symmetry gives $⟨A d,v⟩=⟨d,A v⟩$. Move the bounded operator through the load integrals. Injectivity then reduces the equations to
$ q'=v, quad v'= f(A v,Z)-R(A q), quad Z'=b(A v,Z). $
Section 36 applies. Test the momentum equation with velocity. With $E=G(v,v)/2+"stored"(q)$ the same physical work identity holds as in Section 25. In particular the five irreversible losses and recoverable compression are nonnegative. The supply ceiling controls both $G(v,v)$ and total heat on any finite interval.

== The continuation argument
The first velocity estimate is
$ 2 norm(A v) <= G(v,v)+norm(A). $
Take $w=A v/norm(A v)$ when nonzero and expand $G(v-w,v-w)>=0$. Thus $A q$ has a limit at any finite open endpoint. Continuity bounds $R(A q)$ there, and the port estimates bound $f$ and $b$ using only observed speed and heat. Bounded acceleration gives a limit of $v$ in $H$, then of $q$ and the accounts. Every limiting placement is valid. Continue and glue by uniqueness. No compactness of a Hilbert ball enters.
#verified("gram_speed", "ordinary_control", "feedback_horizon", "feedback_global")

#sc(39, [Dense admissibility and its limits])
Use the material and four weighted dissipation channels of Section 38. Replace just the inlet with the experiment of Section 30. Allow an arbitrary unweighted direction $u in H$, with wind $U_u=r_0+⟨u,v_0⟩$ for the prescribed initial compression Mach number $cal(M)>1$.

#lead[Classification.][The following three statements are equivalent.
+ Some trajectory exists through a positive time.
+ The inlet direction $u$ belongs to the actual range of $A$.
+ A unique forward trajectory exists for all time.]

#proof[If $u=A d$, use the original probe $d$ at observed initial velocity $A v_0$. The port transformation of Section 38 gives exactly the prescribed experiment. Conversely compare its acceleration at zero with that of the zero probe, which is always admissible. Subtraction yields $A(a_u-a_0)=p u$ with $p="push"(r_0)>0$. The range is linear.]
#verified("weighted_launch", "pulse_range", "pulse_dichotomy")

== Every neighborhood contains both kinds of load
In infinite dimension the admissible set is dense and meagre. For $C>=0$ let $B_C$ be the image of the closed radius-$C$ ball under $A$. Section 36 expresses $B_C$ as an intersection of closed slabs. If it contained an open ball, every probe in that ball would be admissible. Section 30 would force finite dimension. Thus each $B_C$ is nowhere dense, and their union over integer radii is the admissible set.

Inside any nonempty open ball one can first avoid $B_C$ and then choose an admissible probe by density. Its preimage has norm above $C$. By the same launch subtraction its acceleration differs from the zero-probe acceleration by more than $p C$.
#verified("response_closed", "pulse_category", "pulse_unbounded", "admissible_pulses")

#lead[Implication for computation.][A probe can be very close to a measured force yet have an arbitrarily large acceleration. The test in Section 36 or an explicit mass preimage carries information that a measurement tolerance in $H$ loses.]

The classification fixes the material, the gain and the two initial fields. It changes wind along with the direction. It does not assert the same dichotomy for a prescribed geometric normal or for general weak solutions with distributional acceleration.

#sc(40, [A visible family of fluid strips])
Take the lake of Section 27. Write $s=X_0$ for the first coordinate, with water below $X_1=0$. The elastic ball has center $(-1/2,-1/2,0)$ and radius $1/4$. Let $H=ell^2(NN,RR)$ and set
$ u(q,X)=(0,q_0+(1+s^2) q_1,⟨psi(s),q⟩). $
The first two modes translate and shear the solid. Only the fluid on the positive side of $s=0$ has transverse motion.

== Explicit smooth features
Let $g(t)=exp(-1/t)$ for $t>0$ and zero otherwise. Write $S(t)=g(t)/(g(t)+g(1-t))$. With $e_j$ the standard basis, set
$ B(x)=S(2-abs(8(x-1))), quad s_n=2^(-n-1), $
$ psi(s)=sum_(n>=0) 2^(-n(n+1)) B(s/s_n) e_(n+2). $
The support intervals $[3s_n/4,5s_n/4]$ are disjoint. For each derivative order $j$ a common bound on the derivatives of $B$ gives a summable majorant proportional to $2^((n+1)(j-n))$. Thus the series is smooth through the accumulation plane. At $s=s_n$ one reads off precisely $2^(-n(n+1))q_(n+2)$. Every nonzero coefficient also produces a nonzero spatial gradient somewhere in that strip. Two vertical readings recover $q_0,q_1$. All modes are visible.
#verified("ocean_infinite", "ribbon_smooth", "stream_visible", "stream_gradient_active")

== Checking the stress hypothesis
The map is triangular. At unit determinant the internal pressure cancels the external pressure term in the material tests. The strip field vanishes on an open neighborhood of the solid. Hence for every $w in H$ the stress work equals $(a q_1+b q_1^3) w_1$, with the stiffness moments of Section 28. The ordinary two-mode mass inverse gives a vector $d$ with $G(d,w)=w_1$ for all $w$. Therefore
$ R(z)=(a⟨d,z⟩+b⟨d,z⟩^3)d $
verifies Section 38 for the full space. No truncation enters this calculation.
#verified("ribbon_work", "carrier_test", "shear_force_lip", "shear_recovery")

#sc(41, [A pulse that accelerates every strip])
Write $J$ for the embedding of the two vertical coordinates and $L$ for their projection. Let $w=sum_(n>=0)2^(-n)e_(n+2)$ and $d=J(0,1)+w$. Launch from rest with $q=0$, wind $r_0$ as in Section 30 and inlet probe $A d$. Take unit point measures and the four conjugate loss channels of Section 32. Use unit feedback gain.

#lead[Active lake.][For every prescribed initial compression Mach $cal(M)>1$, this ordinary-mass solution is global and unique. The initial acceleration is $"push"(r_0)d$. At each positive time, displacement and velocity along the transverse axis are strictly positive at every strip center. All five cumulative heats are strictly positive, and the physical work identity closes.]
#verified("active_lake", "mixed_acceleration", "mixed_five", "mixed_coupling")

== Why all five losses appear
The compression is initially positive. Each of the four velocity readings vanishes at rest and has strictly positive initial derivative, since each sees the shear component of $d$. Their squared readings times the positive gain are positive on a common right interval. The shock heat rate is continuous and positive at release. Nonnegative rates preserve all strict cumulative inequalities subsequently. Section 42 supplies the all-time strip claim.

== A test for feedback
For $v=J(x,y)+c w$ the conjugate inlet velocity is
$ U=⟨d,A v⟩=m_1 x+m_2 y+k c, quad k=G(w,w)>0. $
Changing the transverse speed changes the relative compression $r_0-U$ at fixed vertical velocity. In the special case of Section 32 with only vertical probes, transverse acceleration vanishes. There, the two-coordinate computation and the affine motion of the missing components recover the full trajectory for arbitrary initial fields. The pulse here has a different coupling.
#verified("mixed_reading", "tail_mass_pos", "trace_motion", "reconstruct_trace")

#longref(15)[#mini[For variational fluid–solid coupling see Heltai and Costanzo, #link("https://arxiv.org/abs/1110.2063")[Variational Implementation of Immersed Finite Element Methods]. Here a common smooth material map and a generalized inlet define a more restricted system.]]

#sc(42, [Why thirteen variables suffice here])
Use the states $q=J(a,b)+h w$ and $v=J(x,y)+c w$. The seven accounts complete the reduced state. Put $P="push"(r_0-U)$ with $U$ from Section 41. Write $D$ for the two-component sum of conjugate drag forces before applying the minus sign. Let $K(b)$ be the cubic restoring force and $G_2$ the ordinary two-mode matrix.
$ (a',b',h')=(x,y,c), quad c'=P, $
$ (x',y')=(0,P)-G_2^(-1)(D+(0,K(b))). $
The four loss rates use $(x,y)$, the compression rates use $r_0-U$, and the input work uses both $P$ and $U$. Expanding the inverse and collecting velocity coefficients gives the interval formula in the solver.
#verified("mixed_reduction", "mixed_damping", "mixed_packed")

== Invariance requires an argument
Let $E$ embed all thirteen variables and $Q$ read them back. The first strip coefficient of $w$ equals one, so $Q E=I$. For the full and reduced vector fields $f$ and $g$, the exact computation gives $f(E y)=E g(y)$. Thus $g=Q f E$ is locally Lipschitz. Lift a local reduced path and compare it by uniqueness to the known global full path $x$. At any putative finite endpoint $t$, the reduced path has limit $Q x(t)$. Continuation and uniqueness yield $E Q x(t)=x(t)$ at every nonnegative time.
#verified("state_inverse", "invariant_path", "mixed_path", "mixed_enclosure")

== Consequence for the water surface
Since $P>=0$ and $P(0)>0$, both $c$ and $h$ stay positive after release. Put $phi(s)=⟨psi(s),w⟩$. The initial water–gas line $(s,0,0)$ moves on their common frontier to
$ (s,a+(1+s^2)b,h phi(s)), quad abs(s)<=1 . $
At $s_n$ the profile value is $2^(-n(n+2))>0$, giving the claimed simultaneous motion. All transverse coefficients follow one amplitude in this experiment. The global theorem in Section 38 permits independent initial fields and more general loads.
#verified("mixed_surface", "tail_speed_pos", "tail_height_pos", "tail_sample")

#sc(43, [Exact cost of spatial truncation])
For rendering retain the first $N$ terms of $phi$ to obtain $phi_N$. The force calculation still uses the mass of the full profile. A sharp estimate is available for each of the two quantities needed for the material field.

#lead[Sharp uniform errors.][Let $E_N=2^(-N(N+2))$ and $D_N=32 dot 2^(-N(N+1))$. Then
$ sup_s abs(phi(s)-phi_N (s))=E_N, quad sup_s abs(phi'(s)-phi_N'(s))=D_N . $
The first maximum occurs at $s_N$. The second occurs at $13 s_N/16$. Both locations lie in the material.]

#proof[Disjoint supports and the plateau give the value estimate. The transition slope is at most two. On $(0,1)$ put $a=1/t$, $b=1/(1-t)$ and $y=a-b$. The slope is $(a^2+b^2)/(2+exp(y)+exp(-y))$. Use $exp(y)+exp(-y)>=2+y^2$ and $a b=a+b$ to obtain the bound. Equality holds at $t=1/2$. Rescaling strip $n$ gives slope at most $32 dot 2^(-n(n+1))$. For two points in different supports use the strip at the larger nonnegative tail value, which vanishes at the other point. This proves the common Lipschitz estimate across the accumulating supports as well.]
#verified("tail_exact", "stream_cut_gradient", "stream_cut_gradient_attained")

== Joining spatial and temporal errors
Let the three computed amplitudes have lower midpoint ticks $a_star, b_star, h_star$ and uncertainty radii $r,s,e$. Relative to the reconstructed real profile with those midpoints, each component at every label obeys
$ B_0=max(r+2s,e+abs(h_star) E_N), $
$ B_1=max(2s,32e+abs(h_star) D_N). $
Here $B_0$ bounds displacement error and $B_1$ bounds each spatial derivative. Apply the same expressions to velocity amplitudes. Use the full profile for the coefficient error and only the approximate amplitude for the truncation term. The estimates concern material fields. They exclude sampling, interpolation and screen projection of the diagram.
#verified("tail_interval", "slope_interval", "tail_matrix", "mixed_errors")

#let stripPlot(slope: false) = block(width:212pt,height:98pt,[
  #place(top+left,text(size:10pt,fill:teal,weight:"bold", if slope [Slope divided by its maximum] else [Height divided by its maximum]))
  #let mark(j) = {
    let u = (j - 60)/20
    let t = 2 - calc.abs(u)
    let a = if t <= 0 {0} else if t >= 1 {1} else {
      1/(1 + calc.exp(1/t - 1/(1 - t)))
    }
    let b = if t <= 0 or t >= 1 {0} else {
      (if u < 0 {1} else {-1})*a*(1 - a)*(1/(t*t) + 1/((1 - t)*(1 - t)))/2
    }
    (6pt+1.64pt*j, if slope {48pt-27pt*b} else {75pt-54pt*a})
  }
  #place(top+left,dx:6pt,dy:if slope {48pt} else {75pt},line(length:197pt,stroke:.55pt+grey))
  #for j in (30,60,90) {
    place(top+left,line(start:(6pt+1.64pt*j,20pt),end:(6pt+1.64pt*j,76pt),stroke:.55pt+rule))
    place(top+left,dx:1.64pt*j - 4pt,dy:79pt,mini(if j==30 [13/16] else if j==60 [  1] else [19/16]))
  }
  #for i in range(120) {
    place(top+left,line(start:mark(i),end:mark(i+1),stroke:1.5pt+if slope {rust} else {teal}))
  }
])
#block(above:11pt,grid(columns:(1fr,1fr),column-gutter:12pt,stripPlot(),stripPlot(slope:true)))
#caption[Figure 4.][One strip in the scaled coordinate $s/s_N$. The plateau gives the largest missed displacement. Its two flanks give the largest missed gradient. The normalizations use different powers of two.]

#sc(44, [A numerical test of transverse feedback])
#lead[Protocol.][Start at rest with $cal(M)=2$, so the prescribed relative speed is one. Integrate to $T=1/32$. In the control, omit the transverse component of the inlet in both the measurement and its conjugate force. This sets $c=h=0$ throughout the control. The full simulation keeps the transverse mass even when the figure shows only five strips.]

== Mass by disjoint supports
At $s>0$ the solid is absent. The cross-sectional mass is six, from equal areas of gas and liquid with densities one and two. The plateau has length $1/4$ and each transition has length $1/8$ in the scaled coordinate of a strip. Consequently
$ k=6(1+I) sum_(n>=0) 2^(-2n(n+2)-n-3), quad I=integral_0^1 S(t)^2 dif t . $
After six terms the ratio of successive omitted terms is at most $2^(-31)$. For the shape integral, symmetry gives
$ I=1/2-2 integral_0^(1/2) v/(1+v)^2 dif t, quad v=exp(-1/t+1/(1-t)). $
On this half interval, with $y=-ln v$, the first four derivatives of $v/(1+v)^2$ in $y$ are bounded in absolute value by $(j+1)! v$ at order $j$. The absolute derivative of order $j$ of $y$ is at most $2 j! t^(-j-1)$ for positive $t$. The fourth derivative of the integrand in $t$ is bounded by $5184 v t^(-8)<=5184 dot 8 dot 8!$. Composite Simpson quadrature with spacing $1/16384$, a fourth derivative remainder and directed exponential bounds give
$ 1.06251951557 <= k <= 1.06251951578 . $

== Time integration and evidence
Each run uses 512 swept boxes, with a strictly positive closing velocity throughout. A 112-bit fractional grid encloses the full time step. The smooth extension of the rate law on the compressive branch permits a second-order Taylor update with a third-order remainder bounded on the swept box. The heat argument stays nonnegative by the five rate laws. A separate implementation replays the windows, both endpoint enclosures and all accounts using normalized power series with 192 fractional bits.

#lead[Verification boundary.][Lean proves the reduction and conditional panel theorem for the active system. The moment integrals, individual interval operations, Taylor data and the control calculation are checked outside the kernel. Both implementations use the same enclosure of $k$. The control removes the transverse force, while the active reduction always has $c'=P$.]

#sc(45, [Five resolved changes in heating])
The pressure reading at the final time falls from about $0.43973$ in the control to $0.41717$ in the coupled run. All five terminal heat intervals move down. Even before the Taylor refinement, the lower bound on each relative reduction exceeds $1.3%$.
#table(columns:(1fr,1.35fr,1.35fr,1.21fr),align:center,inset:4pt,
  [*Loss*],[*Coupled*],[*Control*],[*Decrease (%)*],
  [Drag],[$[12.25628,12.25630]$],[$[12.75966,12.75968]$],[$[3.9450,3.9452]$],
  [Fluid],[$[47.76073,47.76077]$],[$[49.72598,49.72601]$],[$[3.9521,3.9522]$],
  [Solid],[$[18.95201,18.95203]$],[$[19.73098,19.73099]$],[$[3.9478,3.9480]$],
  [Slip],[$[11.62868,11.62870]$],[$[12.10808,12.10809]$],[$[3.9592,3.9594]$],
  [Shock],[$[3540.092,3540.097]$],[$[3689.510,3689.514]$],[$[4.0497,4.0499]$])
#caption[Table 11.][Nondimensional losses in units of $10^(-6)$ at $T=1/32$. The last column encloses $100(1-Q_"coupled"/Q_"control")$ using the unrounded intervals. Changing the loading direction also changes input work. These percentages are specific to this experiment.]

== Work and resolution
In the coupled case the input work is in $[0.02822367,0.02822369]$, recoverable compression in $[0.01498853,0.01498855]$ and mechanical energy change in $[0.00960444,0.00960446]$. Adding the five losses and subtracting the input gives a signed closure interval inside $[-1.25,1.20] times 10^(-8)$. Closure is a diagnostic. The component bounds below use the step enclosures and Section 43.
#table(columns:(.7fr,1fr,1fr,1fr,1fr),align:center,inset:4pt,
  [*Steps*],[*Position*],[*Velocity*],[*Pos. grad.*],[*Vel. grad.*],
  [32],[$3.93 dot 10^(-7)$],[$2.35 dot 10^(-5)$],[$6.05 dot 10^(-6)$],[$3.58 dot 10^(-4)$],
  [128],[$6.20 dot 10^(-9)$],[$3.66 dot 10^(-7)$],[$9.53 dot 10^(-8)$],[$5.57 dot 10^(-6)$],
  [512],[$9.70 dot 10^(-11)$],[$5.71 dot 10^(-9)$],[$1.51 dot 10^(-9)$],[$8.79 dot 10^(-8)$])
#caption[Table 12.][Upper bounds for the coupled field at the final time, uniform over material labels, with five displayed strips. The exact profile is evaluated at the retained modes. No reference solution was used.]

== Scope
This motion preserves volume. The incident Mach number parametrizes a compression law at a port. The model does not evolve an interior shock through a vortex. The four passive losses are constitutive assignments. Inferring their physical origin from a single balance would require independent observations. General three-dimensional initial and boundary data, independent phase velocities, unrestricted solid deformation and model error remain outside the result.

#sc(46, [Continuation by observed energy])
#lead[Question.][Can ordinary inertia carry a pulse when a material point can approach zero volume? Sections 46–50 answer this for a class of stress laws and for a three-dimensional lake. Sections 51–52 also construct a gas shock and identify a restriction on joining the two motions.]

== The observed displacement
Let $H$ be the material Hilbert space of Section 36, $G$ its ordinary mass operator, $V$ the stored energy, $Q$ the open set of admissible placements and $S$ the gradient of $V$. The system tests the material balance against every member of $H$. Write $A$ for the applied load before weighting its probes by $G$. With ledger $z$, the equations are
$ q'=v, quad G v' = G A(G v,z) - S(q), quad z'=B(G v,z). $
Here $A,B$ have the port laws of Section 38. The physical mass is injective. Its inverse need not be bounded.

#lead[Continuation theorem.][Suppose $q in Q$ exactly when $G q in D$. On $D$, let $R$ be locally Lipschitz with $S(q)=G R(G q)$. For every finite $E$, suppose a closed set $K_E subset D$ contains all $G q$ with $q in Q$ and $V(q)<=E$. Every initial $q in Q$ and $v in H$ admits a unique forward motion with zero initial ledger.]

#proof[The balance gives an upper bound on $V$ on any bounded time interval. It also bounds $G v$ and all five losses. At a finite endpoint, $G q$ has a limit in $K_E$, even if the range of $G$ is not closed. Thus $R(G q)$ is bounded there. The port estimates bound the acceleration and ledger rates. First the velocity and then the entire state converge. The limit has admissible placement by the condition on $D$. Local uniqueness joins the continued paths.]

#verified("stored_ceiling", "barrier_horizon", "barrier_global", "protected_motion")
The exact range criterion for a pulse survives at each admissible placement. Adding a small Hilbert mass still approximates the ordinary solution on every fixed compact time interval. Taking $D=H$ recovers the earlier triangular case.
#verified("protected_range", "protected_dichotomy")

#sc(47, [A face of zero volume can stop collapse])
Use the cube and submerged sphere of Section 40. Write $s=X_0$. Keep the transverse strips supported in $s>0$ and replace vertical translation by an axial mode. The displacement is
$ u(X) = (a s^2/2, b(1+s^2), f(s)), quad J(X)=1+a s . $
Here $f$ is any member of the strip family. The integral of $J$ stays at eight. One face contracts while the other expands. The map is one-to-one on the cube for $abs(a)<1$ since the first coordinate increases strictly and then the remaining two labels are determined by translations.
#verified("axial_determinant", "swell_volume", "swell_good", "swell_injective")

== A bound near equilibrium and another near collapse
The pressure part of $V$ is $V_p = integral_K (J+1/J) thin d X$. The solid shear term is nonnegative. Integrating in the transverse coordinates yields
$ V_p = 8 + 4 integral_(-1)^1 (d s)/(1+a s), quad
  |a| (V_p-8)=4 log ((1+|a|)/(1-|a|)). $
This identity also holds at zero. At either endpoint $|a|=1$, the bad face has zero volume. The divergence comes from all nearby layers. For $z=a s$ use $1/(1+z) >= 1-z+z^2-z^3$. Integration gives
$ V >= max (16+8 a^2/3, 8-4 log(1-|a|)). $
#verified("slice_identity", "slice_barrier_full", "slice_quadratic", "swell_coercive")

#lead[Consequence.][At energy at most $E$, the minimum determinant is at least $exp((8-E)/4)$. The quadratic estimate resolves small departures from equilibrium more accurately.]
The one-coordinate dependence of $J$ matters. A zero at an isolated point in three dimensions need not make the reciprocal nonintegrable. #link("https://doi.org/10.1051/cocv:2008050")[Healey and Krömer (2009)] derive strict positivity in second-gradient elasticity under different hypotheses. The estimate here uses the explicit geometry and the original pressure potential.
#verified("swell_floor", "swell_rest")

#sc(48, [Recovering stress in ordinary mass])
Write $P q=(a,b)$, let $E$ insert these two coordinates with all fluid strips set to zero, and let $G_2$ be their ordinary mass. Both the full and the two-coordinate kernels are visible. Each strip can be detected in the fluid, and the solid is entirely on the side $s<0$.

== Exact recovery
With bars denoting the two-coordinate system,
$ V(q)=overline(V)(P q), quad
  ⟨G E d,w⟩ = ⟨G_2 d,P w⟩ . $
The energy equality follows from equality of determinants everywhere and of deformation gradients in the sphere. The second identity uses orthogonality of the transverse motion in physical mass. Set $C=E G_2^(-1)$. Then $C^* G q=P q$ and the needed recovery is
$ R(u)=C nabla overline(V)(C^* u), quad D= {u : abs((C^* u)_0)<1}. $
Differentiation along arbitrary lines proves $G R(G q)=S(q)$. The closed constraint $abs((C^* u)_0) <= 1-exp((8-E_0)/4)$ works for energy ceiling $E_0$. This construction covers every initial position with positive determinant, every initial velocity in the infinite space and the weighted port family.
#verified("swell_mass", "swell_stored", "swell_pairing", "axial_read")

== A driven experiment
Normalize the common transverse mode from Section 41 to have unit ordinary mass and call it $e$. The inlet direction is $d=E(1,1)+e$. For initial relative Mach $M>1$ choose $U=2(M^2-1)/(3M)$. From rest, the reading $u=⟨G d,v⟩$ starts at zero and its derivative is strictly positive. Pressure acts on all three coordinates. Initially $a$ and $b$ become positive and $0<U-u<U$.
#verified("transverse_mass", "swell_acceleration", "swell_launch")
The passive readouts now act on a longitudinal and a shear rate. The names of the four mechanisms specify the chosen constitutive assignments. They have no independent experimental calibration here.

#sc(49, [A budget valid for all future times])
Let $P_r$ denote the pressure rise at closing speed $r=U-u$, and $Q_r$ its irreversible heating rate. In compression $P_r=m r$ with $m$ the instantaneous shock Mach number. The law gives
$ 2Q_r=P_r r (m^2-1)/(m^2+2) <= P_r r . $
The inequality holds at a closed inlet as well. Write $H_0,...,H_3$ for the accumulated passive losses, $H_s$ for shock heating and $L=sum_(i=0)^3 H_i$.

#lead[Uniform estimate.][For the pulse from rest, with $w=U e$ and $norm(v)_G^2=⟨G v,v⟩$,
$ 1/2 norm(v-w)_G^2 + V-16 + L + 2H_s <= U^2/2 . $]
#proof[The test direction $w$ does no elastic work and is orthogonal to the passive forces. The applied force does work $P_r U$ on it. Subtract the corresponding momentum balance from the energy balance, complete the kinetic square and use the rate inequality. Initially the square costs $U^2/2$.]
#verified("receiver_loss", "moving_bound", "swell_budget", "compressible_lake")
The coefficient two improves the heat bound. The physical energy balance still counts shock heat once. At every label and every time,
$ max (1-sqrt(3U^2/16), exp(-2-U^2/8)) <= J <= 2 - min_X J . $
At $M=2$ this gives $J >= 0.566987$ without a terminal time.
#verified("swell_geometry", "mach_two_floor", "swell_surface")

== Four correlated measurements
Put $A=a'+b'$ and $B=b'$. The four rates are a common positive factor times the squares of $A,A+B,A+B/4,B$. Integrating the resulting identities and inequalities gives
$ 16 H_2+3H_3=12H_0+4H_1, quad
  74 H_i <= c_i L, quad c=(33,41,26,48). $
For example, the first inequality follows from the square $(5A+33B/4)^2$. Each accumulated loss is strictly positive for every positive time.
#verified("channel_check", "channel_limit", "swell_five", "five_bounds")

#sc(50, [An exact subsystem for the solver])
Write $q=E(a,b)+h e$ with rates $(x,y,c)=(a',b',h')$. The two ordinary masses and the inlet reading are
$ m_a=integral_K s^4/4 thin d m, quad
  m_b=integral_K (1+s^2)^2 thin d m, quad u=m_a x+m_b y+c. $
At rest all three coordinates and the seven ledger entries vanish. The acceleration lies in the image of this three-coordinate embedding for every state. Project onto the omitted component. Its velocity derivative vanishes, and then its displacement derivative vanishes. This proves the reconstruction identity for all time. The scalar $h$ uses the normalized mode, so its kinetic term is $c^2/2$.
#verified("swell_reading", "swell_drive", "omitted_path", "swell_path")

== Forces and energy
Let $g=1+L+H_s$. The laws in Section 49 give
$ m_a (x'-P_r) = -g(3 x+17 y/4) - partial_a V, $
$ m_b (y'-P_r) = -g(17 x/4+121 y/16) - partial_b V, quad c'=P_r . $
These equations keep the full pressure and shear forces. The solid sits where the transverse mode vanishes. With $I=J^2+2+4 b^2 s^2$ and $j=J^(1/3)$, its contribution is
$ integral_(-3/4)^(-1/4) pi (1/16-(s+1/2)^2) I (I-3j^2)/3 thin d s . $
The pressure contribution is given in Section 47. Differentiating both terms gives the derivatives used by the numerical experiment.
#verified("axial_mass", "swell_inverse", "swell_damping", "swell_rates")

#lead[Reproducibility.][The formal reduction keeps mass and stress as material integrals. The Python solver evaluates the moments and uses a twelve-point Gauss–Legendre rule for the solid. Separate Simpson integrals check the two masses and the energy. Finite differences check both force components.]
The seven entries consist of the four passive losses, shock heat, reversible compression and supplied work. Their signed balance is tested independently of the moving energy inequality.

#sc(51, [Shear crossing a moving gas shock])
Fix a positive closing speed $r$, upstream speed $U$ and $m="mach"(r)$. The plane has speed $D=U-m$. In a separate gas time $tau$, write $s=x-D tau$. Use a gamma-two gas with states
#table(columns:(1fr,1fr,1fr,1fr),align:center,inset:4pt,
  [*Side*],[*Density*],[*Pressure*],[*Normal speed*],
  [$s<0$],[$1$],[$1/2$],[$U$],
  [$s>0$],[$R=3m^2/(m^2+2)$],[$1/2+P_r$],[$U-r$])
For either side $i$, choose any $C^1$ function $F$ of two variables and put
$ xi_i=rho_i s - m tau, quad v_i=(u_i,F(xi_i,z),0) . $
The normal mass flux $rho_i (u_i-D)=m$ transports the label $xi_i$. The fields are independent of $y$, and the third velocity component is zero. Each smooth region solves the three-dimensional Euler equations for mass, each momentum component and total energy. At $s=0$, both tangential traces sample the same label $-m tau$.

== A single space-time test
Let $Q$ denote a conserved quantity or physical entropy density. Use its flux $A$ and a four-variable $C^1$ test $psi$ vanishing on the outside of a rectangle in $(y,z,tau,s)$ that meets the plane. The integrals on the two sides satisfy
$ sum_i integral_(B_i) (Q psi_tau + (A_x-D Q) psi_s + A_y psi_y + A_z psi_z)
  = -integral_(s=0) sigma psi . $
Here $sigma$ is zero for all five conservation laws and strictly positive for entropy. The proof first integrates over the moving normal section, then cancels the transverse integrals and applies Fubini. The Euler trace decomposition gives precisely the irreversible and reversible rates of the inlet at this fixed reading.
#verified("classical", "face_balance", "spacetime_balance", "transmission")
#mini[This family has two spatial arguments in its tangential speed. It excludes front corrugation. For the vorticity jump at an unsteady curved shock see #link("https://doi.org/10.1017/S0022112097005752")[Kevlahan (1997)].]

#sc(52, [Recovering heat from vorticity])
The measured component $omega_z=partial_x v_y-partial_y v_x$ is $rho_i partial_1 F$ at the common face label. If its upstream value is nonzero, the ratio of the transmitted and incident components determines $R$. In this model $1<R<3$ and
$ m^2=(2R)/(3-R), quad P_r=(2(R-1))/(3-R), quad
  Q_r^2=(R-1)^6/(2R(3-R)^3) . $
The reversible rate is $m(R-1)/2$. These are normalized rates per area. Both squared expressions increase on the admissible interval, and the heat is positive. A gain interval gives bounds without a reference flow.
#verified("gain_ratio", "gain_inverse", "gain_mono", "measured_heat")
#lead[Kernel-checked example.][For a ratio between 1.99 and 2.01, the normal Mach number lies in $[1.9850,2.0151]$ and shock heating in $[0.4791,0.5217]$.]
The companion calculator forms the four endpoint quotients from two independent intervals. It rejects an upstream interval containing zero or a gain box extending outside $(1,3)$. Rational arithmetic and integer square roots round outwards. For general inputs this evaluation runs outside Lean.

== A restriction on coupling the clocks
Freeze the receiver at any compressive instant. Its shock load, reversible power and shock heating agree with the corresponding local gas data. Now try to update a spatially uniform downstream density $R(r(t))$ with the material clock. With spatially uniform normal speed and the same transverse symmetry, bulk mass conservation would require zero density rate.

#proof[At launch $r(0)=U>0$ and $r'(0)=-P_U ⟨G d,d⟩ <0$. The identity $r^2=2(R-1)^2/(R(3-R))$ would give zero derivative on the left if $R'(0)=0$, a contradiction.]
#verified("front_at_reading", "closing_square", "changing_density")
A genuinely time-dependent downstream flow needs additional spatial structure. Uniqueness for the selected material evolution does not imply Euler uniqueness. #link("https://arxiv.org/abs/1912.13074")[Klingenberg et al.] show multiplicity for multidimensional full Euler Riemann problems with a shock under their hypotheses.

#sc(53, [Checking a rounded numerical prediction])
Let $d_m$ be the square root of the integral of the squared Euclidean difference against the ordinary mass measure. In field expressions, identify a coordinate with its displacement function. Section 49 gives
$ d_m (v(t),w) <= |U|, quad d_m (q(t),t w) <= t |U|. $
For the second estimate, test the relative rate against the final difference $q(t)-t w$ held fixed. The nonnegativity of physical mass applied to the difference of this vector and $t(v(s)-w)$ bounds the integral. The pair of comparison fields is known before solving.
#verified("displacement_ball", "swell_distance", "swell_trial_error")

== The actual data used by the proof
For any square-integrable displacement prediction $Q$ add $d_m (t w,Q)$ to the position bound. Likewise add $d_m (w,W)$ to the velocity bound for prediction $W$. For the lake one may enclose these comparisons with $m_a<=5/8$, $m_b<=70/3$. At $M=2,t=2$, multiply the three coordinates by one million and round to nearest. The two triples in the Lean source are
$ 10^6 Q=(-32274,82874,103266), quad 10^6 W=(1112,40965,63491). $
#lead[Certified field errors.][The position error is at most 3.939 and the velocity error at most 1.958 in $d_m$. Both estimates include the comparison to those rounded triples. They use the exact normalized transverse mode.]

#verified("sample_moments", "swell_sample_gap", "swell_sample", "measured_endpoint")
These bounds are coarse. They do not shrink automatically under time refinement. They exclude display truncation, experimental uncertainty and changes of constitutive law. They hold even if the program that proposed the numbers was inaccurate.

== An unavoidable discrepancy
The rounded passive totals in Table 13 give $16H_2+3H_3-12H_0-4H_1=-2 dot 10^(-6)$. Section 49 forces this expression to vanish on the continuous solution. At least one displayed passive error is at least $2 dot 10^(-6)/35$. This test detects a discrepancy of the rounded data even if the signed energy residual is smaller.
#verified("sample_channel_error")

#sc(54, [Compression and heating in the lake])
Use $M=2$, $U=1$, 4096 equal RK4 steps and final time 2. The sign of the axial coordinate reverses. The most compressed face switches sides. The smallest sampled determinant over all step endpoints is $0.967568$ to six places.

#let lakeframes = json("../records/free_result/swell.json").frames
#let history(name, key, scale, baseline, col) = block(width:206pt,height:92pt,[
  #place(top+left,text(size:10pt,fill:col,weight:"bold",name))
  #place(top+left,dy:20pt,line(length:204pt,stroke:.4pt+rule))
  #place(top+left,dy:baseline*1pt,line(length:204pt,stroke:.55pt+grey))
  #place(top+left,dy:78pt,line(length:204pt,stroke:.4pt+rule))
  #for i in range(64) {
    let pt(j)=(j*204pt/64,baseline*1pt - scale*lakeframes.at(j).at(key)*1pt)
    place(top+left,line(start:pt(i),end:pt(i+1),stroke:1.45pt+col))
  }
  #place(top+left,dy:79pt,mini[0])
  #place(top+left,dy:79pt,dx:183pt,mini[$t=2$])
])
#grid(columns:(1fr,1fr),column-gutter:18pt,
  history([Axial coordinate $a$],"a",1300,30,rust),
  history([Surface bending $b$],"b",600,78,teal))
#caption[Figure 5.][Linear joins of 65 saved values. Left scale $[-0.0369,0.0077]$. Right scale $[0,0.0967]$. Grey rules mark zero.]
#table(columns:(1.3fr,1fr,1fr),align:center,inset:3pt,
  [*Assigned loss*],[*Rounded total*],[*Error ceiling*],
  [Drag],[0.001801],[0.221172],
  [Fluid],[0.009473],[0.267555],
  [Solid],[0.003063],[0.172613],
  [Slip],[0.003498],[0.320827],
  [Shock],[0.003617],[0.246383])
#caption[Table 13.][Absolute errors for individual rounded entries. The ceilings use the shared analytic energy bound. All five estimates apply simultaneously.]

== Numerical checks
The largest absolute balance residual over all step endpoints was $2.402 dot 10^(-10)$. At 1024, 2048 and 8192 steps the respective maxima were $6.633 dot 10^(-8)$, $3.945 dot 10^(-9)$ and $1.481 dot 10^(-11)$. The maximum change in the thirteen terminal variables from 4096 to 8192 steps was $1.299 dot 10^(-10)$. These are observations of refinement. The certified field bounds in Section 53 are much wider.
#mini[The simulation, interactive view and vorticity calculator are supplied with the paper. General moving fronts, independent phase velocities, unrestricted elastic motion and full three-dimensional initial and boundary data remain open for this model.]

#set text(size:12.1pt)
#set par(leading:8.6pt,spacing:9.5pt)
#show math.equation: set text(size:11.45pt)
#sc(55, [An accelerating shock and a liquid load])
A spatially uniform state with time-dependent density and spatially constant velocity fails continuity. The next problem gives the gas room to compress between a moving shock and a liquid surface. All variables are dimensionless. Energies are per unit transverse area.

#lead[Existence.][For each incident normal Mach number $M>1$ choose a calorically perfect gas with $gamma=2$. There is a planar accelerating shock, a smooth layer ending at a moving liquid surface, a translating incompressible liquid and a deforming bar in contact with it. A positive liquid thickness and an open time window can be chosen for any two positive material densities. The bar has a matched preload and constitutive law.]

== Data at the shock
Let $x$ be the axial coordinate, $t>0$ and $xi=x/t^2$. Define
$ C=(3M^2)/(M^2+2), quad w=M/C, quad a=w/8, quad P_s=(4 M^2-1)/6. $
The shock is at $x=a t^2$, moving at $2 a t$. The liquid starts at $x=b t^2$ for an unknown $b>a$. Write
$ rho=t^2 R(xi), quad v_x=t V(xi), quad p=t^4 K R(xi)^2/2. $
Set $W=V-2xi$ and $S=K R$. The squared sound speed is $t^2 S$. At $xi=a$ the upstream values of $(R,W,K)$ are $(1,M,1)$, and the downstream values are $(C,w,2 P_s/C^2)$. Thus the upstream gas is moving and already has a positive pressure.

#let snapshot(t, y) = {
  let q=0.370546649454973*t*t
  let a=0.125*t*t
  let start = 41pt
  let dx = 343pt
  place(top+left,dy:y+1pt,mini[$t=#t$])
  place(top+left,dx:start,dy:y,rect(width:dx*1.125,height:14pt,fill:rgb("#f4f5f5")))
  place(top+left,dx:start+dx*a,dy:y,rect(width:dx*(q - a),height:14pt,fill:rgb("#c1ded5")))
  place(top+left,dx:start+dx*q,dy:y,rect(width:dx/8,height:14pt,fill:teal))
  place(top+left,dx:start+dx*(q+0.125),dy:y,rect(width:dx*(1 - q),height:14pt,fill:grey))
  for i in range(1,16) {
    let x=q+0.125+(1 - q)*i/16
    place(top+left,dx:start+dx*x,dy:y,line(angle:90deg,length:14pt,stroke:.6pt+white))
  }
  place(top+left,dx:start+dx*a,dy:y - 2pt,line(angle:90deg,length:18pt,stroke:1.8pt+rust))
}
#block(height:78pt,width:100%,[
  #snapshot(0.5,4pt)
  #snapshot(0.75,31pt)
  #snapshot(1,58pt)
])
#caption[Figure 6.][Three snapshots for Section 62, with the axial origin held fixed. The red stroke marks the shock. Downstream gas is pale green, liquid is teal and the bar is grey. White material markers come closer together as the liquid moves right.]

== What is determined
The upstream construction is local to the left of the shock. The downstream equations determine $b$ and the two profiles all the way to $W=0$. They also determine the pressure that the liquid transmits. We choose a compatible bar after finding that pressure. This is an inverse design problem. Section 58 states the constraint for given coefficients.
#verified("accelerating_front", "experiment", "inlet", "coupled_interval")

#sc(56, [Why the profile reaches the surface])
Normal mass and momentum reduce on each smooth side to
$ W R' + R V' = -2 R, quad W V' + K R' = -V. $
Write $Z=S-W^2$, $D=4Z+W(W-2xi)$, $B=S+W^2/2$. Then
$ W'=-D/Z, quad S'=S(W-2xi)/Z, quad B'=-3W-2xi. $
The incoming side has $Z<0$. Immediately behind the shock, $s=K C$ satisfies $delta=s-w^2>0$, even for arbitrarily weak compression.

== A quantitative continuation argument
Use $r=xi-a$ and extend the auxiliary vector field past first contact with $m=max(W,0)$ in place of $W$ on the right and $Z=B-3m^2/2$. Keep the open domain $Z>0$, $D>2Z$. As long as the solution stays there and $0<=r<=w/2$, the equations imply
$ m<=w-2r, quad B>=s+w^2/2-13w r/4+2r^2. $
Substitution gives
$ Z>=delta+r(11w/4-4r)>=delta, quad D-2Z>=2delta. $
The sup norm of the extended right side is at most $4+w^2/delta+5w$. A finite endpoint has a limit inside the open domain. Local existence and uniqueness extend the path to $r=w/2$. The strictly decreasing $W$ therefore has a single zero and $a<b<=a+w/2$. The physical solution ends at this first contact. The auxiliary maximum has no effect on the physical layer.

#lead[Uniqueness in the similarity class.][For a second positive classical layer at the same $K$ with the same shock data and an endpoint where $W=0$, $(R W)'=-4R$ forces $W>0$ before its endpoint. Local uniqueness propagates coincidence up to the shorter endpoint because the constructed profile stays subsonic. A longer layer would still have $W>0$ there. Neither an a priori width bound nor subsonicity is required of the competitor.]
#verified("safety", "continuation", "resolve", "wall_unique")

#sc(57, [Shear transmitted through a moving front])
Take any continuously differentiable $F$ of two real variables. Prescribe the transverse velocities by
$ ell=t^4 R W, quad v_y=F(ell,z), quad v_z=0. $
The label $ell$ is transported. In fact $partial_x ell=-4 t^2 R$, and $partial_t ell+v_x partial_x ell=0$. Hence the shear can vary both across the layer and along the second transverse coordinate. The model is independent of $y$.

== Six currents
On each side the Cartesian mass, three momentum, total energy and entropy currents have zero divergence. At the front, $R W=M$ and $ell=t^4 M$ on both sides. Conservation uses the laboratory flux minus the speed of the front times the conserved density. The mass crossing per unit area and time is $M t^3$. The moving momentum and energy fluxes agree and the physical entropy flux increases strictly.

#lead[Traces.][For the prescribed upstream state and speed there are exactly two possible traces satisfying the jump equations. One leaves the state unchanged. The other is the compressive trace of Section 55. The algebraic dichotomy extends to the stiffened gas law in any finite dimension given an admissible compressive pair.]

== Which curl changes
At the shock, the trace of $omega_z=partial_x v_y-partial_y v_x$ is
$ -4 t^2 R partial_1 F(t^4 M,z). $
It is multiplied by $C$ on crossing the front. The other potentially nonzero component is $omega_x=-partial_2 F$. The multiplier applies to $omega_z$ alone. At $M=2$, $t=1$, $z=1/2$, the choice of Section 61 gives $omega_z=-1.25$ and $-2.5$ on the two sides while both transverse velocities equal $0.375$. The shear does not feed back into $R,V$ in this symmetry class.

At $xi=b$ the normal velocity is $2 b t$. The relative mass flux vanishes, and the momentum and energy currents through that surface are the pressure force and its power. Tangential slip is allowed.
#verified("bulk", "trace_dichotomy", "trace_iff", "joined")

#sc(58, [Pressure through liquid into an elastic bar])
Let $P=K R(b)^2/2$, $q=b t^2$ and $v=2 b t$. Liquid of reference thickness $L$ and density $rho_l$ lies to the right of the gas. A bar of unit reference length and density $rho_s$ lies beyond it. Material distances $Y$ start at the left end of each layer.

#table(columns:(1fr,1.3fr,1.5fr),align:center,inset:5pt,
  [*Quantity*],[*Liquid*],[*Bar*],
  [Placement],[$q+Y$],[$L+Y+q(1-Y)$],
  [Velocity],[$v$],[$v(1-Y)$],
  [Jacobian],[$1$],[$1-q$],
  [Acceleration],[$2 b$],[$2 b(1-Y)$])
#caption[Table 14.][The shared face is at $q+L$. The support at $L+1$ has zero velocity. The bar has nonzero strain and a nonuniform acceleration.]

Liquid pressure is $P t^4-2b rho_l Y$. Use tensile-positive first Piola stress with spatially varying prestress $A$,
$ A(Y)=2b(rho_l L+rho_s (Y-Y^2/2)), $
$ sigma(Y,t)=A(Y)-k q^2-sum_(i=1)^4 d_i v^4. $
Specifically $-partial_Y p_l = 2b rho_l$ and $partial_Y sigma = 2 b rho_s (1-Y)$. The moving liquid surface takes up power $P t^4 v$ and the fixed support does no work. Elastic energy density is $k q^3/3-A(Y) q$ up to a reference constant. Each branch removes power $d_i v^5$ in compression. An unloading law would require a sign convention beyond this branch.

#lead[Exact compatibility.][At any one positive time, traction continuity is equivalent to $k b^2+sum_i d_i (2b)^4=P$. The same equality works throughout the motion. A mismatch produces exactly that coefficient defect times $t^4$.]

Liquid pressure and the Jacobian are positive when $P t^4>2 b rho_l L$ and $b t^2<1$. Choose $T=1/(1+b)$ and $L=P(T/2)^4/(4 b rho_l)$ to obtain the entire interval $[T/2,T]$. A fixed thickness can have an empty time window.
#verified("liquid_at", "solid_at", "receiver", "contact_iff", "active")

#sc(59, [Separating conversions from external work])
Let $P_g=K R^2/2$, $A_g=R V^2/2$. Smooth compression in the gas and the normal kinetic content are represented by
$ G=integral_a^b -P_g V' dif xi >=0, quad I=integral_a^b A_g dif xi. $
The identity $V'=2-D/Z<0$ gives the sign. Integrating the derivative of $W A_g + V P_g$ yields the kinetic balance. The incoming normal mechanical flux coefficient is $J=M(M+2a)^2/2+(M+2a)/2$.

== Two equivalent accounts
Write $r=2(M^2-1)/(3 M)$ for the speed drop divided by $t$. The reversible shock compression coefficient is $H=M(C-1)/2$. The irreversible coefficient is $Q=M r^2(M^2-1)/(2(M^2+2))$. The complete mechanical balance is
$ (6I+2 k b^3)t^5 + (G+H)t^5 + Q t^5 + sum_i d_i (2 b t)^5 = J t^5. $
The first pair gives the derivative of normal gas kinetic energy and the integrated mechanical energy of liquid and bar. The prestress term cancels their kinetic term on this trajectory. Each of the final five losses is strictly positive.

When gas internal energy is included, the shock conversion is already inside the integral. Let $E$ be gas energy integrated from $a t^2$ to $b t^2$, including transverse motion, plus the receiver energy. Then
$ E'(t)+sum_i d_i v^5 = "incoming total energy flux relative to the shock". $
Indeed the transverse kinetic part is $1/8 integral_0^(t^4 M) F(ell,z)^2 dif ell$. The pressure work at $q$ cancels exactly between gas and liquid.

#lead[Time windows.][Integrate a rate $c t^5$ over $[t_0,t_1]$ by multiplying $c$ by $(t_1^6-t_0^6)/6$. Use a positive $t_0$ in the wet interval. Formal integrals from zero may include negative liquid pressure.]
#verified("gas_budget", "moving_energy", "receiver_integral", "ledger", "ledger_window")

#sc(60, [How to certify the entire downstream layer])
Use $h=w-W$ as the independent variable. Since $h'=D/Z>2$, the inverse $X$ is $1/2$-Lipschitz. This replaces an unknown terminal position with the fixed interval $[0,w]$. Write $S$ for $S(X(h))$. With $W=w-h$ and $D=4(S-W^2)+W(W-2X)$ the checked equations are
$ (dif X)/(dif h)=(S-W^2)/D, quad (dif S)/(dif h)=S(W-2X)/D. $
The endpoint derivatives are within the closed interval.

== An independently checkable certificate
At $M=2$ we have $w=1$, $K=5/4$, $X(0)=1/8$ and $S(0)=5/2$. For each unknown we fit a degree 19 polynomial at Chebyshev nodes, rationalize the power coefficients and surround the fit with a half-width $10^(-10)(1+h)^3$. These choices only propose bounds. Four exact rational polynomials and eight sign identities suffice to check them.

For a candidate position boundary $f$ evaluate $D f'-(S-W^2)$ with $X=f$. For a sound boundary $g$ evaluate $D g'-g(W-2X)$ with $S=g$. Each expression is affine in the other variable. Its extreme values are attained at the two ends of that variable’s interval.

#lead[No first exit.][After choosing the inward sign, each of the eight expressions equals $10^(-11)+sum_j c_j h^j (1-h)^(n-j)$ with $c_j>0$. Lean checks these polynomial identities by exact arithmetic. At a first contact the derivative of the signed excess would be nonnegative from the left. Every active boundary has a strictly negative derivative of excess, even at the final endpoint.]

Both exact centers therefore have error at most $8 times 10^(-10)$ at every label. The proof does not depend on the quality of the floating-point fit.
#verified("chart", "chart_unique", "inward_all", "box_two", "uniform_box")

#sc(61, [The field behind the shock and both materials])
Use $M=2$, $1/2<=t<=1$, $0<=h<=1$, $abs(z)<=1$ and any $y$. Take $F(ell,z)=(z ell+ell^2/2)/8$. Evaluate each gas quantity at the exact $x=t^2 X(h)$ and compare with its reconstruction using the two polynomial centers at the same $h$. The pressure formula uses $R=4S/5$. The bar and liquid comparison uses the two stored binary64 measurements as exact dyadic rationals.

#table(columns:(1.1fr,1.8fr,1fr),align:(left,left,right),inset:4.5pt,
  [*Region*],[*Observable*],[*Absolute bound*],
  [Downstream gas],[Position],[$8.0 times 10^(-10)$],
  [],[Density],[$7.0 times 10^(-10)$],
  [],[Pressure],[$2.2 times 10^(-9)$],
  [],[Axial velocity],[$1.6 times 10^(-9)$],
  [],[Transverse velocity],[$4.0 times 10^(-10)$],
  [],[Curl component $omega_z$],[$2.1 times 10^(-9)$],
  [Liquid and bar],[Position],[$8.1 times 10^(-10)$],
  [],[Axial velocity],[$1.62 times 10^(-9)$],
  [Liquid],[Pressure],[$1.83 times 10^(-9)$],
  [Bar],[Piola stress],[$4.26 times 10^(-9)$])
#caption[Table 15.][Uniform Lean bounds. The third gas velocity vanishes. Material distances cover the entire liquid and the entire reference bar. The gas bounds use exact polynomial evaluation, before display rounding.]

== Why the bounds transfer
The derivative of $S+W^2/2$ with respect to $xi$ is $-3W-2xi$, giving $S<=3$. This controls quadratic products. The gas marker becomes $ell=t^4 R(1-h)$. For the matched bar the stress simplifies to $A(Y)-P t^4$, so only $b$ and $P$ need to be enclosed. This avoids treating the inferred modulus and the four resistances as independent errors.

The incoming profile is covered locally by existence, with its trace known exactly. The uniform numerical bounds here concern the downstream region. They compare corresponding labels and allow the two reconstructed physical positions to differ.
#verified("stagnation_bound", "field_error", "material_error", "read_two")

#sc(62, [Five heat increments during physical contact])
Take $L=1/8$, $rho_l=1$, $rho_s=3$, $k=P/(2 b^2)$ and $d_i=i P/(20(2 b)^4)$ for $i=1,2,3,4$. The gas flux, both material equations and both contact laws hold over $[1/2,1]$. The largest recorded time gives the smallest bar Jacobian, about $0.62945335$.

#let dr = json("../records/free_result/driven.json")
#let profile-plot(name,key,lo,hi,col) = block(width:205pt,height:100pt,[
  #place(top+left,text(size:10pt,fill:col,weight:"bold",name))
  #for j in range(3) {
    place(top+left,dy:(21+28*j)*1pt,line(length:204pt,stroke:.45pt+rule))
  }
  #let point(j) = {
    let row = dr.samples.at(j)
    let a = dr.samples.first().x.rk
    let b = dr.samples.last().x.rk
    (204pt*(row.x.rk - a)/(b - a),77pt - 56pt*(row.at(key).rk - lo)/(hi - lo))
  }
  #for i in range(32) {place(top+left,line(start:point(i),end:point(i+1),stroke:1.55pt+col))}
  #place(top+left,dy:80pt,mini[Shock])
  #place(top+left,dy:80pt,dx:181pt,mini[Liquid])
])
#grid(columns:(1fr,1fr),column-gutter:18pt,
  profile-plot([Gas pressure],"pressure",2.48,2.64,teal),
  profile-plot([Axial speed],"u",0.7,1.3,rust))
#caption[Figure 7.][At $t=1$ the 33 recorded positions run from $0.125$ to $0.37054665$. Vertical scales are 2.48 to 2.64 and 0.7 to 1.3. Segments guide the eye. The proof covers every intermediate label.]

#table(columns:(1.35fr,1.6fr,1.1fr),align:(left,right,right),inset:4pt,
  [*Measured quantity*],[*Saved value*],[*Absolute bound*],
  [Liquid position $b$],[0.370546649454973],[$8.1 times 10^(-10)$],
  [Liquid face pressure $P$],[2.532419093538233],[$1.62 times 10^(-9)$],
  [Shock heat],[0.082031250000000],[$0$],
  [Branch A],[0.015395287197386],[$4.4 times 10^(-11)$],
  [Branch B],[0.030790574394772],[$8.8 times 10^(-11)$],
  [Branch C],[0.046185861592158],[$1.32 times 10^(-10)$],
  [Branch D],[0.061581148789544],[$1.76 times 10^(-10)$])
#caption[Table 16.][Seven exact dyadic entries are bound to the saved run by a separate test. Values are printed to 15 decimal places. Heat entries are increments from $1/2$ to 1.]

The shock entry equals $21/256$ exactly. Each branch contributes $21 i b P/1280$. Replacing just these five integrals by their stored values changes the mechanical balance by at most $4.4 times 10^(-10)$. This leaves the mechanical and compression integrals exact. Replacing every term numerically gives a signed residual of about $-2.20 times 10^(-15)$, with a separate interval bound of $3.11 times 10^(-8)$.
#verified("certified_front", "heat_record", "ledger_window")

#sc(63, [What the measurements identify])
#lead[An obstruction.][Swap two positive unequal coefficients in the bar. Every material position, velocity, stress, total loss and boundary force stays the same for all times. The two individual heat rates change. Even a noiseless mechanical history cannot identify the split.]

Known branch laws specify four losses. If only their sum is available, three individual readings suffice to recover the fourth by subtraction. Its absolute error is bounded by the sum of the four input error limits. These four bar terms do not establish a physical decomposition into fluid viscosity, interphase drag, solid dissipation and slip in a general mixture.

== Independent checks
A 512-step Runge–Kutta calculation uses the inverse coordinate. A second computation encloses the swept state of each step and its Taylor remainder in intervals rounded outwards to multiples of $2^(-112)$. A third calculation integrates the original profile in $xi$ and stops at the first $V=2xi$. Only the first produces the reported numerical readings.

The rational replay evaluates the four bounding polynomials at 33 labels. For six gas quantities, two terminal readings and five increments, all 205 intervals intersect the independently computed Taylor intervals. The certificate, the sampled value checks and the executable have distinct scopes. The Lean kernel checks the analytic statements and the seven specified numbers. The Python reader, numerical integrators and file formats remain outside that kernel.

== Scope and prior work
The construction has a planar shock and a planar material surface, a one-dimensional compressive strain and a transported shear. It proves piecewise classical equations and jump laws. It leaves arbitrary shock geometry, multidimensional interactions, temperature evolution and general initial and boundary data unresolved.

#verified("indistinguishable", "fourth_error", "accelerating_front")
#tight[
#ref(10)[M. Krief, #link("https://arxiv.org/abs/2401.05150")[Piston driven shock waves in non-homogeneous planar media]. Accelerating similarity shocks have precedents. Here the incident pressure is positive and the liquid and elastic receiver are matched explicitly.]
#ref(11)[F. Immler, #link("https://doi.org/10.1007/s10817-017-9448-y")[A Verified ODE Solver and the Lorenz Attractor]. Formal ODE enclosure also has precedents. The present calculation certifies eight exact polynomial inequalities for four boundaries. No priority claim is made.]
]

#sc(64, [A cylindrical contact with measurable losses])
#lead[Question.][Section 63 showed that even a complete motion record can hide the division of power between four devices. Can a single set of mechanical readings separate four losses if they act through different stresses?]

Use three coaxial regions. A shock moves out through gas inside the expanding gas–liquid interface. The liquid flows through a stationary resistive medium. An incompressible elastic tube surrounds it. A sliding sleeve applies axial traction to the tube. We count heat generated at the shock, by drag, by liquid and solid viscosity, and by sliding.

#let ann = json("../records/free_result/annulus.json")
#let rings(t) = block(height:135pt,width:135pt,[
  #let q = ann.budget.b.rk*t*t
  #let layer(r,c) = place(top+left,dx:(67 - 51*r)*1pt,dy:(67 - 51*r)*1pt,
    circle(radius:51pt*r,fill:c))
  #layer(calc.sqrt(q*q+0.75),grey)
  #layer(calc.sqrt(q*q+0.25),teal)
  #layer(q,rgb("b4e1d7"))
  #layer(0.125*t*t,rust)
  #layer(0.125*t*t - 0.027,white)
])
#grid(columns:(1fr,1fr,1fr),align:center,
  rings(0.8),rings(1.25),rings(1.8))
#caption[Figure 8.][The Mach-two example at $t=0.8$, $1.25$ and $1.8$ on a common scale. The thin red circle bounds the inside of the downstream gas (light), followed by liquid (teal) and solid (grey). The upstream solution exists in a collar of the shock. No data at the axis are asserted.]

== Quantifiers
For each shock-relative incident Mach number $M>1$, the gas determines a unique downstream radial profile in the class of Section 65. For any positive densities, layer areas, elastic modulus and loss coefficients, we give a compatible loading for all $t>0$. Section 68 treats prescribed loads on the liquid and solid. The two assertions have different input data.

The model allows dependence on radius and azimuth in three-dimensional space. Axial translation symmetry and circular surfaces remain essential. All quantities are dimensionless. Power and area refer to one radian and one unit of axial length.
#verified("cylindrical_contact", "experiment", "joined")

#sc(65, [Reaching a curved wall])
Let $xi=r/t^2$, $rho=t^2 R$, $v_r=t V$, $p=t^4 K R^2/2$. Write $W=V-2xi$, $S=K R$, $Z=S-W^2$. At $a=w/8$, set
$ C=3 M^2/(M^2+2), quad w=M/C, quad K_d=(4 M^2-1)/(3 C^2). $
The two traces $(R,W,K)$ are $(1,M,1)$ and $(C,w,K_d)$. Pressure, density and sound speed are positive. The downstream state has $delta=K_d C-w^2>0$. The equations for the normal motion are
$ W R'+R V'=-2 R-R V/xi, quad W V'+K R'=-V. $
The extra radial flux changes both rates. Set $D_0=4 Z+W(W-2xi)$, $D=D_0+S V/xi$ and $B=S+W^2/2$. Direct elimination gives
$ W'=-D/Z, quad S'=S(W-2xi+W V/xi)/Z, quad B'=-3W-2xi. $

== Continuation and uniqueness
For the continuation argument put $m=max(W,0)$ and extend the auxiliary equations by replacing $W$ with $m$ in the vector field. On the open region $Z>0$, $D_0>2Z$, $xi>0$, the extra term in $W'$ is
$ -(1+m^2/Z)(m/xi+2). $
It accelerates the decrease and leaves the equation for $B$ unchanged. The comparison in Section 56 therefore still gives $Z>=delta$ and $D_0-2Z>=2delta$ up to $xi=a+w/2$, with $m/xi<=8$. Bounded drift precludes an earlier exit. The first $W=0$ is unique, at $a<b<=a+w/2$. The contact pressure is $P t^4$ with $P=K_d R(b)^2/2$.

A competing positive classical profile that reaches its wall satisfies $(xi R W)'=-6 xi R$. Hence it moves forward relative to the similarity coordinate before that wall. Local uniqueness along the constructed subsonic branch forces agreement up to the nearer wall and then equality of the two radii. No safety margin is assumed for the competitor.
#verified("shared_safety", "stop_ring", "resolve", "wall_unique")

#sc(66, [Gas currents at every angle])
A uniform axial velocity would carry no signal about shock amplification. Instead allow any continuously differentiable $F(ℓ,theta)$, periodic in $theta$ for a single-valued tube. Set
$ ℓ=t^6 xi R W, quad v_z=F(ℓ,theta), quad v_theta=0. $
This label is advected. Its radial derivative at fixed time is $-6 t^4 xi R$. It agrees across the shock because $C w=M$. It vanishes at the liquid surface. For the example take
$ F(ℓ,theta)=(ℓ cos theta+ℓ^2/2)/8. $
The proof checks periodicity for this choice. The azimuthal component of vorticity is $-partial_r v_z$. Its downstream trace equals $C$ times the upstream trace, including at a zero of that trace. The evolving radial profile carries the shear through a curved shock without an axial pressure gradient.

== Conservation and moving boundaries
For each conserved quantity $U$ and its currents $J$, the cylindrical equation after multiplication by radius reads
$ partial_t (r U) + partial_r (r J_r) + partial_z (r J_z)
  + partial_theta J_theta = B_U. $
The radial momentum has $B_U=p$. The other rows have zero source in this flow. On the shock the moving fluxes agree, with a strict increase in the entropy current. At the gas–liquid surface the mass current is zero and the normal energy current is pressure times surface speed.

For each angle, differentiation of the moving radial integral of gas energy, including axial kinetic energy, yields the entering energy current at the shock minus $2 b^2 t^3 P t^4$. This is exactly the pressure power supplied to the liquid. The profile argument for this integral only requires continuity of $F$.
#verified("ring_rates", "tube_currents", "joined", "moving_energy")
#tight[
#ref(12)[M. Van Dyke and A. J. Guttmann, #link("https://doi.org/10.1017/S0022112082002845")[The converging shock wave from a spherical or cylindrical piston] (1982). Their contracting cavity gives a different cylindrical shock problem.]
]

#sc(67, [Liquid and a sheared elastic tube])
The gas radius is $q=b t^2$. Write $H=q dot(q)=2 b^2 t^3$. The material coordinate $y=(r^2-q^2)/2$ makes $d y=r thin d r$. The liquid fills $0<=y<=L$ and the solid $L<=y<=L+A$. Denote the two outer radii by $u$ and $v$. With $R_0^2=b^2+2 y$, the map satisfies
$ r^2=q^2+2 y, quad dot(r)=H/r, quad dot.double(r)=dot(H)/r-H^2/r^3. $
It preserves volume and gives matching normal speeds. Let $T$ denote tensile radial stress. The difference of hoop and radial stresses is $4 mu H/r^2$ in the liquid and
$ G(r^2/R_0^2-R_0^2/r^2)+4 eta H/r^2 $
in the solid. Add liquid body force $-alpha H/r$. The elastic radial energy density is $G(r^2/R_0^2+R_0^2/r^2-2)/2$.

== Sliding and acceleration
Let $s>0$ be the sleeve speed relative to the solid and $gamma=beta s$ its axial force per radian and unit length. The axial displacement adds to the initial axial coordinate. It is
$ Z_s=gamma (t-1)^2/(2 rho_s A)
  + gamma/(2 G A) (y-L - (b^2/2+L) log((b^2+2 y)/(b^2+2 L))). $
Here and below logarithms are natural. Then $U=dot(Z)_s=gamma (t-1)/(rho_s A)$ and
$ r tau_(r z)=G R_0^2 partial_y Z_s=gamma (y-L)/A,
  quad partial_y (r tau_(r z))=rho_s dot(U). $
The liquid transmits zero tangential traction. The axial speed may jump at the bond. The stored shear term $G R_0^2 (partial_y Z_s)^2/2$ is time independent. Tracking its derivative explains why the radial storage suffices in the energy rate. The solid is sheared in the reference configuration. We prescribe this initial shear.

At the sleeve the axial power $gamma (U+s)$ supplies the increase in axial kinetic energy and the heat $beta s^2$. The coefficient $beta$ relates slip to integrated traction $v tau_(r z)$.
#verified("material_laws", "radial_jacobian", "axial_point", "axial_laws")

#sc(68, [When the pressure difference is the input])
Allow any $Q=q^2>0$ and any signed $H$. Set $r^2=Q+2 y$ and keep the same reference radius $R_0$. Let $p_g$ be the internal pressure, $g=p_g+T(v)$ the signed resultant pressure. In the liquid and solid, respectively, the local equations read
$ partial_y T=(rho_l dot(H)+alpha H)/r^2-(rho_l H^2-4 mu H)/r^4, $
$ partial_y T=rho_s dot(H)/r^2-(rho_s H^2-4 eta H)/r^4
  +G(1/R_0^2-R_0^2/r^4). $
Require $T(q)=-p_g$, continuity of traction at $u$ and $T(v)=g-p_g$. The expressions include ordinary mass in both materials. No spatial smoothing of acceleration is used.

== Elimination of the stress
Let $J(Q,H)$ be the sum of the integrals in $y$ of the two right sides with $dot(H)=0$. Integrating the remaining terms gives
$ I(Q)=rho_l log(u/q)+rho_s log(v/u)>0, $
$ dot(Q)=2 H, quad dot(H)=(g(t,Q,H)-J(Q,H))/I(Q). $
The proof constructs both stress profiles and proves the converse by their endpoint differences. Thus the local stress equations with these boundary data and the reduced dynamics give the same motion.

For any $C^1$ input $g$ on $Q>0$, every initial state in this domain admits a positive-length forward interval with a solution. The state is unique on common intervals. The inner pressure fixes the stress offset. An explicit feedback $g=I(Q) 6 b^2 t^2+J(Q,H)$ reproduces the similarity trajectory with matching initial data.

Changing this feedback generally changes the motion. Section 74 closes the gas side with a finite model. This local assertion alone gives no continuation through $Q=0$.
#verified("load_reduction", "load_equivalent", "load_matched", "prescribed_load")
#tight[
#ref(13)[J. K. Knowles, #link("https://doi.org/10.1090/QAM/112336")[Large amplitude oscillations of a tube of incompressible elastic material] (1960). The radial reduction of tube motion has a long history.]
]

#sc(69, [One balance for five heating rates])
Write $a=w/8$, $W=V-2 xi$. At unit upstream density and sound speed let $j=M(M^2-1)/(M^2+2)$ be reversible shock compression and $h$ the excess over this isentropic reference. The shock contribution is fixed by the incoming state. In the normalization of Section 55,
$ h=2 (M^2-1)^3/(9 M (M^2+2)). $

#let five-table = table(columns:(1.1fr,1.4fr,1fr),align:(left,left,left),inset:5pt,
  [*Location*],[*Power*],[*Origin*],
  [Shock],[$a t^7 h$],[Entropy increase],
  [Liquid],[$alpha H^2 log(u/q)$],[Drag],
  [Liquid],[$2 mu H^2(q^(-2)-u^(-2))$],[Viscous stress],
  [Tube],[$2 eta H^2(u^(-2)-v^(-2))$],[Viscous stress],
  [Sleeve],[$beta s^2$],[Sliding],
)
#five-table
Each rate $Q_i$ is strictly positive with the stated positive parameters. The remaining compressive power is
$ cal(C)=t^7 (a j - integral_a^b K_d R^2/2 (xi V'+V) thin d xi). $
The smooth compression term is nonnegative. Put $E$ equal to the gas radial kinetic energy between shock and contact plus the two materials' kinetic energy and radial strain energy. Then
$ dot(E) + cal(C) + sum_(i=1)^5 Q_i =
  t^7 a (M(M+2a)^2 + M+2a)/2 + H T(v)+gamma(U+s). $
The gas kinetic term in $E$ is $t^8 integral_a^b xi R V^2/2 thin d xi$. Material integrals are differentiated on fixed label intervals using a common integrable majorant near each positive time. The pressure work at the two liquid boundaries cancels with the work on the adjacent regions.

A second identity keeps total gas energy including the axial flow. Only the last four rates occur as sinks there. The gas internal energy already contains shock heating and compression. A signed discrepancy in either identity measures closure error. It has no assigned physical heating mechanism.
#verified("radial_total_budget", "positive_five", "mechanical_rate", "total_rate", "balance")

#sc(70, [Recovering four losses from six readings])
Place radial stress probes at $q<m<u<v$. Observe the four stresses, the integrated sleeve force $gamma$ and the slip $s>0$. Take the motion, densities and $G$ as known. At the interface between materials the stress is continuous. Remove the known inertia and elastic increments from each successive stress difference, using the primitives of Section 68. This yields three corrected differences $x,y,z$.

For a band $i<j$ use two weights
$ A_(i j)=H log(j/i), quad B_(i j)=2 H (i^(-2)-j^(-2)). $
Number the bands from the inside. Then
$ x=A_1 alpha+B_1 mu, quad y=A_2 alpha+B_2 mu, quad z=B_3 eta. $
For $H>0$ these weights are positive. Apply $log a<a-1$ to both squared radius ratios. It follows that $i^2 B_(i j)<4 A_(i j)<j^2 B_(i j)$. The ratios $A_i/B_i$ strictly increase. With $D=B_1 A_2-B_2 A_1>0$,
$ alpha=(B_1 y-B_2 x)/D, quad mu=(A_2 x-A_1 y)/D,
   quad eta=z/B_3, quad beta=gamma/s. $
The common pressure offset cancelled. The integrated result uses $m^2=q^2+L$, the equal-area probe. The two-band analysis also permits arbitrary intermediate radii.

== Cancellation in the measured balance
Summing the three inferred radial heating rates gives exactly $H(x+y+z)$. Thus both interior stress errors cancel. Suppose each reading has absolute error at most $epsilon$ and the measured slip exceeds it. Let $g_0,s_0$ denote measured force and slip. The total error from replacing all five powers in Section 69 is at most
$ 2 epsilon H+epsilon (abs(g_0)+abs(s_0)+epsilon). $
This result holds with the shock state and geometry fixed and the other terms exact. It does not require an independent thermal reference. There is no claim that the readings identify arbitrary unknown thermal mechanisms.
#verified("tap_det_pos", "recover_exact", "recovered_work_error", "identified", "balance")

#sc(71, [The best intermediate radius])
Take $H>0$, $epsilon>0$. Let $A=A_(q u)$, $B=B_(q u)$ denote full liquid weights on this page. Given only the two corrected liquid differences, the exact smallest worst-case error for either individual heating rate is
$ E(m)=(2 epsilon H A B)/(D(m)), quad
  D(m)=B_(q m) A - A_(q m) B. $
We allow any estimator, arbitrary positive coefficients without upper limits, and independently bounded stress errors at the three taps. The two differences share the middle error.

== Matching lower bound
The linear inverse attains the displayed bound. Set $d=2 epsilon B/D$, $e=2 epsilon A/D$. The pairs $(1,1+2e)$ and $(1+2d,1)$ with opposite signed error triples $plus.minus (epsilon,-epsilon,epsilon)$ yield identical observations. The true powers differ by $2E(m)$ in each channel, in opposite directions. Any estimate therefore misses at least one case by $E(m)$ or more.

The unique best tap is at $r_*^2=4 A/B$. It lies strictly inside the layer. With $z=r_*^2/m^2$ the exact loss of determinant is
$ D(r_*)-D(m)=H B/2 (z-1-log z). $

#let risk(f) = {
  let q = ann.budget.q.rk
  let u = ann.budget.rL.rk
  let m = calc.sqrt(q*q + 0.25*f)
  let a = calc.ln(u/q)
  let b = 2*(1/(q*q) - 1/(u*u))
  2*ann.budget.H.rk*a*b/(2*(1/(q*q) - 1/(m*m))*a - b*calc.ln(m/q))
}
#block(height:105pt,width:100%,[
  #let pt(f) = ((28 + 480*(f - 0.1))*1pt,(85 - 4.9*risk(f))*1pt)
  #for k in (0,5,10,15) {
    place(top+left,dx:10pt,dy:(80 - 4.9*k)*1pt,mini(str(k)))
    place(top+left,dx:28pt,dy:(85 - 4.9*k)*1pt,line(length:384pt,stroke:0.4pt+rule))
  }
  #for k in range(10,90) {place(top+left,line(start:pt(k/100),end:pt((k+1)/100),stroke:1.6pt+teal))}
  #for k in (10,30,50,70,90) {place(top+left,dx:(18+4.8*(k - 10))*1pt,dy:87pt,mini(str(k)+"%"))}
  #for k in (0.3273231706,0.5) {
    let (x,y)=pt(k)
    place(top+left,dx:x - 3pt,dy:y - 3pt,circle(radius:3pt,fill:rust))
  }
])
#caption[Figure 9.][Worst-case error in units of $10^(-6)$ against area fraction $(m^2-q^2)/(2L)$, with $epsilon=10^(-6)$ at the snapshot in Section 73. Choosing 32.732% instead of 50% reduces the bound from 3.53006 to 3.12676, about 11.42%. These are nominal design values.]
#verified("liquid_pair", "minimax", "determinant_loss", "optimal_sensor")
#tight[
#ref(14)[Y. C. Eldar, A. Beck and M. Teboulle, #link("https://ieeexplore.ieee.org/document/4471880/")[A Minimax Chebyshev Estimator for Bounded Error Estimation] (2008). Our result uses a two-point bound for this particular stress observation map.]
]

#sc(72, [Error across the curved gas layer])
Use $h=w-W$ as independent coordinate. The liquid endpoint is at $h=w$, even though its radius is unknown. Write $X(h)=xi$ and $S(h)=K_d R(X(h))$. The inverse is Lipschitz with constant $1/2$ and satisfies
$ X'=Z/D, quad S'=S(W-2X+W V/X)/D, quad V=W+2X. $
Here $D$ is the positive gas denominator from Section 65. At $M=2$, $a=1/8$, $w=1$, $S(0)=5/2$. Four degree-16 rational polynomials bound $X,S$ from below and above on $[0,1]$.

== Checking the signs
On a candidate boundary multiply the derivative residual by $X D>0$. For the $X$ faces the expression is affine in $S$. For each $S$ face it is quadratic in $X$. Checking only the corners of this moving rectangle would miss a possible sign reversal. We also use the middle Bernstein coefficient for each quadratic. All ten signed expressions in $h$ are expanded in nonnegative basis functions with a strictly positive margin. At a first exit the appropriate derivative points inward, a contradiction even at the terminal endpoint.

Let $d=10^(-12)$. The midpoint errors are bounded by $16d$ for $X$, $64d$ for $S$ and $52d$ for $R$. For the periodic shear in Section 66 and any positive time the following bounds hold simultaneously at matching labels and every angle.
#table(columns:(1fr,1.65fr),inset:4pt,
  [*Field*],[*Absolute error*],
  [Radius and density],[$16 d t^2$ and $52 d t^2$],
  [Pressure and radial speed],[$163 d t^4$ and $32 d t$],
  [Axial speed],[$92 d t^6 (2+6 t^6)/16$],
  [Azimuthal vorticity],[$6 t^4 dot.op 92 d (1+6 t^6)/8$],
)
Both azimuthal velocities vanish. This compares the exact solution with polynomial reconstruction in the same phase. Pointwise comparison at a fixed point that can change sides of a shock requires a different error measure.
#verified("chart", "box_two", "uniform_box", "field_error")

#sc(73, [The stored Mach-two experiment])
Set $t=5/4$, $L=1/8$, $A=1/4$, $(rho_l,rho_s)=(1,3)$, $G=2$, $(alpha,mu,eta,beta)=(1/4,1/32,1/16,3/4)$ and $s=1/2$. The following comparisons use the recorded binary64 numbers as exact rationals. Displayed decimals are shortened.
#table(columns:(1.4fr,1.6fr,1fr),inset:4pt,align:(left,right,right),
  [*Quantity*],[*Nominal value*],[*Absolute bound*],
  [$b$],[0.230179767873774],[$1.61 times 10^(-11)$],
  [$P$],[3.215408304871913],[$1.46 times 10^(-10)$],
  [Gas radius $q$],[0.359655887302772],[$2.51 times 10^(-11)$],
  [Gas face pressure],[7.850117931816194],[$3.55 times 10^(-10)$],
  [Shock],[0.298023223876953125],[$0$],
  [Drag],[0.005760773641771],[$2.5 times 10^(-12)$],
  [Liquid viscosity],[0.013639283351436],[$1.3 times 10^(-12)$],
  [Solid viscosity],[0.008025331090153],[$1.8 times 10^(-12)$],
  [Sleeve],[0.1875],[$0$],
)
The five absolute errors sum to at most $5.6 times 10^(-12)$. For the drag logarithm a finite series with a remainder at a rational centre and two tangent inequalities control the full radius interval. Reducing the viscous powers to rational functions of $q^2$ avoids interval dependency.

== Three distinct checks
The kernel checks the analytic bounds and nine rational comparisons. The file test checks identity with the stored numbers. A separate rational replay intersects all 213 intervals from a 512-step numerical run, covering six gas quantities at 33 positions, four interface values, five powers and six probe centres. Neither the Python program nor the sensors are kernel verified.

== Why a solution class matters
For the full Euler Riemann problem of [16], $c_v>1/2$ and a shock in the one-dimensional similarity solution allow infinitely many admissible weak solutions. If two possible fields have distance $d>0$, an error ball covering both has radius at least $d/2$ by the triangle inequality. A general theorem aiming at vanishing error must specify which solution is selected. This observation is external to the Lean comparison above. No priority claim is made.
#verified("certified_ring", "read_two", "log_ratio_bound", "heat_deviation")
#tight[
#ref(15)[E. Chiodaroli and O. Kreml, #link("https://arxiv.org/abs/1704.01747")[Non-uniqueness of admissible weak solutions to the Riemann problem for the isentropic Euler equations]. Their planar examples concern a different class.]
#ref(16)[C. Klingenberg, O. Kreml, V. Mácha and S. Markfelder, #link("https://arxiv.org/abs/1912.13074")[Shocks Make the Riemann Problem for the Full Euler System in Multiple Space Dimensions Ill-posed], Theorem 1.1. This gas result alone does not prove nonuniqueness for the coupled boundary conditions here.]
]

#sc(74, [Pressure feedback])
Section 68 leaves the pressure on the gas side open. We now give the interior its own dynamics. Only the exterior normal load is prescribed in the radial problem. The gas is spatially discrete, while the annular momentum equations hold at every material label.

#lead[Theorem.][For any finite $N >= 1$, positive initial cell volumes and adiabatic variables, arbitrary finite face velocities and any $C^1$ exterior pressure, a unique forward state trajectory exists for all times. The liquid and solid admit stress profiles along it. Sections 75–77 give the hypotheses and proof.]

== Moving gas volumes
Number the moving faces $i=1,...,N$ and start at the fixed axis $Q_0=H_0=0$. Write $Q_i=r_i^2$, $dot(Q)_i=2H_i$. Per radian and per unit axial length,
$ V_i=(Q_i-Q_(i-1))/2, quad D_i=dot(V)_i=H_i-H_(i-1). $
For an insulated gas with heat capacity ratio two, take $K_i=p_i V_i^2>0$, $U_i=K_i/V_i$. Given bulk coefficients $kappa_i >= 0$, set
$ p_i=K_i/V_i^2, quad P_i=p_i-kappa_i D_i/V_i, quad dot(K)_i=kappa_i D_i^2. $
Thus $dot(U)_i=-P_i D_i$. Only the thermodynamic pressure $p_i$ must be positive. For interior faces give each node a mass $m_i>0$ and impose
$ dot(H)_i=H_i^2/Q_i+Q_i (P_i-P_(i+1))/m_i. $
The shared face carries the inertia of both annuli and no additional gas mass. The adjacent cell still stores internal energy. Moving this face changes its pressure and hence the load on the next interior node.

#let runs = json("../records/free_result/feedback.json").cases
#let section-view(z) = block(width:130pt,height:120pt,[
  #let layer(u,c) = {
    let r = 43pt * calc.sqrt(u)
    place(top+left,dx:65pt - r,dy:60pt - r,circle(radius:r,fill:c,stroke:.45pt+white))
  }
  #layer(z.Q.last()+.75,grey)
  #layer(z.Q.last()+.25,teal)
  #for i in range(8).rev() {layer(z.Q.at(i),if calc.even(i) {rgb("c2e5dc")} else {rgb("89c6bb")})}
])
#grid(columns:(1fr,1fr,1fr),align:center,
  section-view(runs.first().rows.at(16)),section-view(runs.first().rows.first()),section-view(runs.last().rows.at(16)))
#caption[Figure 10.][The two runs of Section 80 at $t=1$ flank their common initial state. From left to right, increased load, rest and reduced load. The alternating fills distinguish gas cells. The liquid is teal and the solid grey.]
#verified("adjoint", "wall_balance", "internal_rate", "kinetic_rate")
#tight[
#ref(17)[E. J. Caramana et al., #link("https://www.sciencedirect.com/science/article/pii/S0021999198960296")[The construction of compatible hydrodynamics algorithms utilizing conservation of total energy] (1998). The pairing of nodal work with cell energy on a staggered grid has this precedent.]
]

#sc(75, [Two mechanical regions])
Let $Q=Q_N$, $H=H_N$. Keep the annular laws of Section 68. Liquid and solid areas $L,A$, densities $rho_l,rho_s$, reference inner radius $b$ and shear modulus $G$ are positive. Drag and viscosity coefficients are nonnegative. In terms of the inertia $I$ and resistance $J$ already derived, the wall law is
$ I(Q) dot(H) + J(Q,H) = P_N - p_e (t). $
The gas fixes the inner radial traction at $-P_N$. Stress continuity fixes the solid's inner traction. The outer value is $-p_e (t)$, so changing the exterior drive can change the gas state.

== Material reconstruction
At area label $y$ the physical radius is $r=sqrt(Q+2y)$. Its velocity and acceleration are $H/r$ and $dot(H)/r-H^2/r^3$. The stress gradient and local energy balances hold throughout each layer with one-sided material values at the join. Put $F(Q)=log((Q+2(L+A))/(Q+2L))$. The integral of kinetic and elastic energy for the radial motion is
$ E_m = I(Q) H^2/2 + G/4 (Q-b^2)(F(b^2)-F(Q)). $
The elastic term controls the outer displacement from the reference. For $R=sqrt(Q+2(L+A))$, $R_0=sqrt(b^2+2(L+A))$ it is at least
$ G A (R-R_0)^2/(2 R_0^2). $

== Independent sleeve drive
Keep a constant relative axial slip $s$ with friction $beta >= 0$. The solid speed $u=beta s t/(rho_s A)$ starts at zero. The axial shear traction times radius equals $beta s (y-L)/A$. Its value vanishes at the liquid contact, which permits tangential slip. The sleeve moves at $u+s$. The energy reference subtracts the constant axial prestrain energy.
== Why the wall cannot be an independent actuator
Integrating the local traction power over the two materials gives
$ dot(E)_m = H(P_N - p_e) - B_m, $
where $B_m$ is defined on the next page. The inner face contributes $H P_N$ exactly once. Prescribing that pressure separately would replace one of the gas equations. If the last node were given an additional mass, its kinetic power would also have to enter the wall equation.
#verified("stresses", "shell_local", "shell_integrals", "shell_radius_bound")
#verified("sleeve_laws", "sleeve_power")

#sc(76, [Where the heat goes])
The following powers are nonnegative. The last four use the laws of the annulus. The first measures a prescribed constitutive mechanism in the finite gas model. It differs from the entropy jump in Section 69.
#table(columns:(1fr,2fr),inset:4pt,
  [*Mechanism*],[*Power*],
  [Gas bulk viscosity],[$B_g=sum_i kappa_i D_i^2/V_i$],
  [Liquid drag],[$B_d=alpha H^2 log((Q+2 L)/Q)/2$],
  [Liquid viscosity],[$B_l=2 mu H^2(1/Q-1/(Q+2 L))$],
  [Solid viscosity],[$B_s=2 eta H^2(1/(Q+2 L)-1/(Q+2(L+A)))$],
  [Sleeve slip],[$B_f=beta s^2$],
)
Set $U=sum_i U_i$, $C=-sum_i p_i D_i$ and $B_m=B_d+B_l+B_s$. The reversible transfer $C$ may change sign. The radial total and mechanical energies are
$ E=U+sum_(i<N) m_i H_i^2/(2Q_i)+ E_m, $
$ M=E-U+rho_s A u^2/2. $
Interior kinetic powers are $H_i (P_i-P_(i+1))$. Their sum plus $H P_N$ equals $sum_i D_i P_i$. The latter cancels the gas internal power. Differentiating the shell energy and using the wall equation gives
$ dot(E)=-p_e H-B_m, quad dot(U)=C+B_g. $
#lead[Integrated balance.][With $W=-p_e H+beta s(u+s)$, every forward time obeys
$ M(t)-M(0)+ integral_0^t (C+B_g+B_m+B_f) dif tau = integral_0^t W dif tau. $]
Gas viscous heat stays in $U$. Deducting it again from the total energy would count it twice. The other losses are recorded without resolving heat conduction or solid temperature.
== Interpretation of the five channels
Radial drag is relative to a stationary medium, so it can produce heat even with no applied axial motion. The sleeve term, in contrast, can remain positive when all radial velocities vanish. The gas term vanishes for $kappa_i=0$ in every cell, even when cell volumes change. These are predictions with known coefficients. The single balance does not reconstruct five unknown inputs from an observed total.
#verified("match_power", "energy_rate", "gas_identity", "work_identity")

#sc(77, [Preventing collapse])
Adjoin a clock to the vectors $Q_i,H_i,K_i$. The vector field is locally Lipschitz on the open region $V_i,K_i>0$. The obstruction to continuing a solution would be escape from every compact subset.

== A bound for signed exterior pressure
Let $Y=E+(Q+2L)/2$, $c=1+1/(rho_l L)$. The inertia satisfies $I(Q)>=rho_l L/(Q+2L)$. Young's inequality gives
$ abs(H) <= I(Q) H^2/2 + 1/(2 I(Q)) <= c Y. $
By Section 76, $dot(Y)=(1-p_e)H-B_m$. On $[0,T]$ take $d>=max abs(1-p_e)$. An exponential integrating factor yields
$ Y(t) <= Y(0) exp(c d T) =: B. $
Thus $Q_i<=2B$, $V_i<= B$ and $K_i/V_i<=B$. Since $K_i$ cannot decrease,
$ V_i >= K_i (0)/B >0, quad K_i (0) <= K_i <= B^2. $
The kinetic terms bound $abs(H_i)$ by $2 B/sqrt(m_i)$ at interior nodes, and $abs(H)<=c B$ at the wall. Along with the clock interval these bounds define a compact set inside the admissible region. The vector field is bounded there, so every finite limit from the left at a proposed terminal time exists and stays admissible. Uniqueness joins the solutions into one forward path.

== Resolution and the gas core
If $K_i (0)>=c_0 w_i^2$ for nonnegative $c_0$, any cell set $A'$ satisfies
$ c_0 (sum_(i in A') w_i)^2 <= (sum_(i in A') U_i) (sum_(i in A') V_i). $
This protects a group of fixed total weight under a common energy bound. The individual floors can deteriorate with refinement. No gas continuum limit follows.
== Why the finite cell argument works
For the standard data, $K_i (0)=1/(4N^2)$. The barrier above for a single cell therefore scales as $1/N^2$ at fixed $B$, whereas the initial volume scales as $1/N$. For the entire gas take $w_i=1/(2N)$ and $c_0=1$. Then $U Q >= 1/2$, independent of the number of cells. A lower bound for the whole gas can coexist with very small individual volumes.
#verified("growth", "trapped", "group_floor", "existence", "pressure_feedback")

#sc(78, [A pulse of either sign])
Take $b=1$, zero radial velocity, $V_i (0)=v=1/(2N)$ and $K_i (0)=v^2$. Use the material constants of Section 73, $m_i=v$ on interior nodes, and $kappa_i=3/200$. Apply $p_e=1+a f$ with $a> -1$ and
$ f(t)=sin^2(pi t) quad (0<=t<=1), quad f(t)=0 quad "otherwise". $
The two ends have zero slope. The following comparison only uses a single monotone rise of $f$ from zero to one and a monotone return within $[0,1]$. The verified experiment instantiates it with this particular pulse.

== A bound independent of duration and cell count
Define the excess $e=E+Q/2-1$, the accumulated radial loss $J_m=integral_0^t B_m dif tau$ and $e_* = e+J_m$. All three are nonnegative. Indeed
$ U_i + V_i - 2v >= (V_i-v)^2/V_i. $
Summation and Cauchy–Schwarz give $(Q-1)^2<=2e Q$. By the radial energy identity, $W=2e_*+f a Q$ satisfies $dot(W)=dot(f) a Q$.

#proof[Set $Z=a Q$. During the rise, let $M$ be the largest $Z$. Then $W<=f M$. At an instant realizing $M$ this forces $e_*=0$ and $Q=1$, so $M=a$. Let $m$ be the smallest $Z$ over the whole observation window, which includes the peak. On the descent $W<=a-(1-f)m$. Together the two inequalities give $2e_*<=a-m$. At a minimizing instant this implies $(Q-1)^2<=Q(a-a Q)$. Factoring yields $m>=a/(1+a)$ for either sign of $a$.]
#lead[Conclusion.][Writing $k=1+a$ and $B=a^2/(2k)$,
$ e+J_m <= B, quad min(k,1/k)<=Q<=max(k,1/k). $
The wall estimate follows by factoring $(Q-k)(Q-1/k)<=0$.]
== The two experiments
#table(columns:(1.2fr,1fr,1fr,1fr),inset:4pt,align:(left,right,right,right),
  [*Input amplitude*],[$B$],[$min(k,1/k)$],[$max(k,1/k)$],
  [$3/5$],[$9/80$],[$5/8$],[$8/5$],
  [$-3/10$],[$9/140$],[$7/10$],[$10/7$],
)
These intervals bound squared radii. They cover the ringing after the load has returned to baseline. If $a=0$, the same argument gives $Q=1$ and zero excess at every time.
#verified("displacement_bound", "pulse_bound", "response", "roots", "caps")

#sc(79, [Reference-free limits])
For any subset of cells with total volume $V$ and initial volume $V_0$, the same inequality gives $(V-V_0)^2<= B V$. It applies to noncontiguous sets too. It does not require a numerical approximation.

== Accumulated heat
Write $J_g=integral_0^t B_g dif tau$. Each nonnegative contribution $g_i=U_i+V_i-2v$ satisfies $sum_i g_i<=e$. Take $F=B+2v$. Then
$ v^2/F <= V_i <= F, quad K_i-v^2<= V_i g_i. $
Because $dot(K)_i>=0$, summing and integrating gives
$ J_g <= F/v^2 sum_i (K_i (t)-v^2) <= (F/v)^2 e(t). $
Each radial loss is bounded by $J_m<= B-e(t)$, while slip produces exactly $3 t/16$. The bound for $J_g$ deteriorates with $N$. In particular it does not establish convergence to a continuum shock heating rate.

== What a candidate value certifies
If an observable lies in $[l,u]$, the absolute error of any reading $y$ is at most $max(y-l,u-y)$. The proof applies to the radius and the five accumulated heats simultaneously. It can reject a reading outside the admissible interval, but an enclosure can be far wider than the discrete trajectory's time integration error.

#lead[Example.][With eight cells and $a=3/5$, $B=9/80$ and $J_g<=3249/2000$. The final computed bulk heat is about $0.002898$. This bound alone cannot certify its significant digits.]
== Reading the bounds
For $a=3/5$ the exact radius lies between $sqrt(5/8)$ and $sqrt(8/5)$. At the stored time $t=2$ the reading is about $1.07865$. The lower endpoint is farther away, so its distance determines the outer bound. In contrast the slip reading $0.375$ is exact because the drive fixes that heat independently of the radial evolution.
#verified("entropy_gain_cap", "bulk_cap", "accumulated_bounds")
#verified("reading_error", "pulse_experiment")
#tight[
#ref(18)[D. Breit and S. Schwarzacher, #link("https://arxiv.org/abs/2101.00824")[Navier–Stokes–Fourier fluids interacting with elastic shells]. They study a continuum weak solution up to possible geometric or elastic breakdown. Our forward uniqueness concerns the reduced finite state.]
]

#sc(80, [When the load returns to baseline])
In both runs the exterior pressure returns to one at $t=1$. The gas at the centre is still responding to earlier motion. The interface then reverses direction.
#block(height:134pt,width:100%,[
  #for (j,case) in runs.enumerate() {
    let x = 25 + 223*j
    let pt(i,p) = ((x+5.8*i)*1pt,(108 - 40*p)*1pt)
    for k in (0.5,1,1.5,2) {
      place(top+left,dx:(x - 17)*1pt,dy:(104 - 40*k)*1pt,mini(str(k)))
      place(top+left,dx:x*1pt,dy:(108 - 40*k)*1pt,line(length:185.6pt,stroke:0.4pt+rule))
    }
    for i in (0,8,16,24,32) {
      place(top+left,dx:(x+5.8*i - 4)*1pt,dy:95pt,mini(str(i/16)))
    }
    for (c,fn) in ((grey,r=>r.external),(teal,r=>r.P.last()),(rust,r=>r.p.first())) {
      for i in range(32) {
        place(top+left,line(start:pt(i,fn(case.rows.at(i))),end:pt(i+1,fn(case.rows.at(i+1))),stroke:1.6pt+c))
      }
    }
    place(top+left,dx:(x+58)*1pt,dy:111pt,mini(if j==0 {"Increase by 60%"} else {"Decrease by 30%"}))
  }
])
#caption[Figure 11.][Pressure versus time. Grey gives the exterior input, teal the effective wall pressure and rust the centre cell pressure. Lines join the 33 stored samples.]
#table(columns:(1fr,1fr,1fr,1fr,1fr),inset:4pt,align:(left,right,right,right,right),
  [*Pulse*],[$r_N (1)$],[$p_1(1)$],[$r_N (2)$],[*Error cap*],
  [$+60%$],[0.894469],[2.082649],[1.078647],[0.288078],
  [$-30%$],[1.059237],[0.783578],[0.989602],[0.205627],
)
The last column bounds the error of the stored final radius. Python interprets binary64 readings as rational numbers, encloses square roots by integer arithmetic and rounds limits outwards. Lean checks the general formulas. Parsing, integration code and rendering are outside the kernel.

#table(columns:(1fr,1fr,1fr,1fr,1fr,1fr),inset:3pt,align:(left,right,right,right,right,right),
  [*At $t=2$*],[$J_g$],[Drag],[Liquid],[Solid],[Slip],
  [$+60%$],[0.002898],[0.001681],[0.000782],[0.001752],[0.375],
  [$-30%$],[0.000823],[0.000352],[0.000151],[0.000352],[0.375],
)
== Numerical checks
On eight cells, the largest absolute difference between 1024-step RK4 and a separate DOP853 implementation was about $2.37 times 10^(-9)$ across the sampled state vectors, works, compression and heats. The maximum absolute energy-balance residual was below $5.71 times 10^(-12)$. Neither quantity proves the trajectory error.

With 90 cells the same time step gave a residual of $0.271$ despite positive volumes. The solver now rejects this run. At 2048 and 4096 steps the squared wall radius at $t=1/2$ agrees to ten decimal places at $0.9464945886$. Such time refinement still leaves the error of the gas model unresolved.

#set text(size:12.5pt)
#set par(leading:10.8pt,spacing:11.4pt)
#show math.equation: set text(size:11.9pt)
#sc(81, [An accelerating gas continuum])
A small mechanical residual leaves two questions unanswered. How close is the gas field to a continuum solution? And how much of a measured increase in internal energy was produced as heat? We first give a continuum example for which both questions have exact answers.

== A family with nonzero radial acceleration
Use Cartesian position $(X,Y,Z)$, constants $c>0$, $a>c/2$, $kappa >= 0$ and $t>=0$. The gas occupies $X^2+Y^2 <= S(t)$, where
$ S=1+c t^2, quad x=(X^2+Y^2)/(2S), quad K(t,x)=a-c x+4 kappa c^2 t^3/3. $
The field is independent of $Z$. For any differentiable scalar function $F$ the density, velocity, specific internal energy and pressures are
$ rho=1/S, quad u=(c t X/S,c t Y/S,F(x)), quad e=K/S, $
$ p=rho e, quad P=p-kappa "div" u=K/S^2-2 kappa c t/S. $
The ratio of specific heats is two. Only volume viscosity enters the stress. The material derivative of $x$ vanishes. The acceleration of $(X,Y)$ is $c (X,Y)/S^2$, exactly the acceleration due to $-nabla P/rho$. The curl is $F'(x)(Y,-X,0)/S$, which may be nonzero away from the axis.

#lead[Local balances.][Lean checks mass, three components of momentum and total energy in Cartesian coordinates, including the axis. The internal power per unit volume splits as $-p "div" u + kappa ("div" u)^2$.]
The normal gas velocity at the wall is $c t/sqrt(S)$. The tangential trace $F(1/2)$ is free. There is no tangential traction in this gas model.
#verified("gas_point", "gas_conservation", "gas_transport", "gas_curl", "gas_wall")
#tight[#ref(19)[T. C. Sideris, #link("https://arxiv.org/abs/1512.03288")[affine motion of ideal fluids in vacuum]. Here the contact traction can be nonzero, axial shear need not be affine and the shell has inertia.]]

#sc(82, [One load for every mesh])
Couple the gas to the incompressible liquid and elastic solid of Section 75. Use the same positive geometry, densities and shear modulus. At a material label $y$ in the two layers the radius is $sqrt(S+2y)$. The common interface has squared radius $Q=S$, radial variable $H=c t$ and $dot(H)=c$.

== Specifying the load
Let $I$ and $J$ denote the exact shell inertia and resistance in the load equation. Apply the exterior pressure
$ p_e (t)=P(t,1/2)-I(S)c-J(S,c t). $
This signed input realizes the motion. There is no constraint forcing compressive contact. For $c=a=kappa=t=1$ the thermodynamic pressure at the wall is $11/24$ while the effective pressure is $-13/24$. The example would require a different boundary law if tensile traction caused separation.

== A continuum balance with five mechanisms
Use energy per unit angle and axial length. With $r^2=X^2+Y^2$, the substitution $r thin d r=S thin d x$ gives the gas internal and total energies
$ U=(a/2-c/8+2 kappa c^2 t^3/3)/S, $
$ E_g=U+c^2 t^2/(8S)+integral_0^(1/2) F(x)^2/2 dif x. $
The gas power is $-c t P(t,1/2)$. Its opposite acts on the wet side. Write $C$ for the integral of $-p "div" u$, and use $M$ for gas kinetic energy plus shell storage and sleeve kinetic energy. Then
$ dot(M) + C + sum_(i=1)^5 B_i = -p_e c t + beta s (u_s+s). $
Here $B_1=2 kappa c^2 t^2/S$. The other terms are the drag, liquid viscosity, solid viscosity and external slip rates in Section 76. The sleeve speed $u_s$ follows the prescribed axial drive.
#verified("gas_radial_integral", "gas_total_rate", "continuous_contact", "continuous_mechanical_rate")

#sc(83, [A constant energy defect])
For every integer $N>=1$, set $Delta=1/(2N)$ and $x_i=i Delta$ for $1<=i<=N$. Give each interior face mass $Delta$ and the wall zero extra mass. Use the same $p_e$ and $kappa$ for every mesh. The following samples solve the finite system of Section 74 exactly.
$ Q_i=2 x_i S, quad H_i=2 c t x_i, quad K_i=Delta^2 K(t,x_i). $
#lead[Continuum to mesh.][This is the unique forward solution of the finite system with these initial data. Linear reconstruction in the material coordinate gives the exact $Q$ and $H$. The interface and all five accumulated heats agree for every $N$.]
== An error that the balance cannot detect
Within a cell use the pressure at its outer face. At $x in [x_i-Delta,x_i]$ both thermodynamic and effective pressure errors have magnitude
$ c(x_i-x)/S^2 <= c/(2N). $
The bound is attained at the axis at time zero. It gives uniform convergence on the entire forward half-line. The cell internal and interior radial kinetic energies use opposite quadrature endpoints.
#table(columns:(1.65fr,1fr,1fr),inset:5pt,align:(left,right,right),
  [*Gas quantity*],[*Continuum*],[*Mesh minus exact*],
  [Internal],[$U$],[$-c Delta/(4S)$],
  [Radial kinetic],[$c^2 t^2/(8S)$],[$-c^2 t^2 Delta/(4S)$],
  [Sum],[$U+c^2 t^2/(8S)$],[$-c/(8N)$],
)
#block(height:107pt,width:100%,[
  #for (j,n) in (4,8).enumerate() {
    let x = 30 + 223*j
    let pt(r,y) = ((x+180*r)*1pt,(79 - 65*y)*1pt)
    for k in (0,0.5,1) {
      place(top+left,dx:(x - 19)*1pt,dy:(74 - 65*k)*1pt,mini(str(k)))
      place(top+left,line(start:pt(0,k),end:pt(1,k),stroke:.4pt+rule))
    }
    for i in range(n) {
      let a = i/n
      let b = (i+1)/n
      place(top+left,line(start:pt(a,4/n),end:pt(b,0),stroke:1.4pt+teal))
      let (u,v) = pt(a,4/n)
      place(top+left,dx:u - 1.6pt,dy:v - 1.6pt,circle(radius:1.6pt,fill:rust))
    }
    place(top+left,dx:x*1pt,dy:82pt,mini("Axis"))
    place(top+left,dx:x*1pt+70pt,dy:82pt,mini(str(n)+" cells"))
    place(top+left,dx:x*1pt+163pt,dy:82pt,mini("Wall"))
  }
])
#caption[Figure 12.][Absolute pressure error divided by $c/8$, at $t=0$. The horizontal axis is $2x$. The maximum halves on refinement even though every mesh has exact wall motion.]
The bias is constant, hence invisible to a time derivative or an energy increment. Both totals include the same analytic axial integral when shear is present. The finite state carries no axial samples. For $F(x)=x$ omitting this integral would lose another $1/48$, even in the limit. The calculation proves convergence for the chosen load and initial profiles.
#verified("radial_continuum", "sample_limit", "sample_error_sharp", "sample_total", "sample_accumulated")

#sc(84, [Resolving the shock layer])
We now use a planar front in its rest frame. The upstream density and sound speed are one, the upstream pressure is $1/2$ and the incident normal Mach number $M$ is any real number greater than one. The stress uses the same gas law as Section 81 with $kappa>0$.
== A material clock
Let $r$ be time along a particle, measured from the middle of its compression. Its specific volume $v$, downstream value $d$ and internal energy are
$ d=(M^2+2)/(3M^2), quad v(r)=d+(1-d)/(1+exp((M^2-1)r/kappa)), $
$ e(v)=1/2+(1-v)/2+M^2 (1-v)^2/2. $
Writing $A(v)=v e(v)$, the derivative of $A$ with respect to $v$ is $3M^2(v-1)(v-d)/2=kappa v'$. It follows that
$ p=e/v, quad P=p-kappa v'/v=1/2+M^2(1-v), $
$ d/(d r) A(v(r))=kappa (v')^2. $
The normal speed $M v$ and mass flux $M$ give the same two far states as the corresponding ideal jump.
== From time to distance
The map $X(r)=integral_0^r M v(s) dif s$ has derivative between $M d$ and $M$. This gives a global inverse $R$ with $R'(x)=1/(M v(R(x)))$. In space the divergence is $v'/v$. Integrating local power over distance therefore introduces a factor $M v$ even when the front is very thin.
#verified("traction_eq", "heating_rate", "downstream_state", "position_bijective", "travel_rate")
#tight[#ref(20)[B. M. Johnson, #link("https://arxiv.org/abs/1305.7132")[analytical shock solutions at large and small Prandtl number]. Exact viscous profiles have precedents. We compare measures on one profile without heat conduction.]]

#sc(85, [Shear and transported surfaces])
Fix $M,kappa$ as in Section 84. Take an axial profile $F(a,y)$, continuous jointly and differentiable in each variable. The three components of the velocity at $(x,y,z)$ are
$ u=(M v(R(x)),0,W), quad W=F(R(x)-t,y). $
Since $R'(x) u_1=1$, axial velocity is transported without any change along a trajectory. The axial kinetic-energy flux contributes $M W^2/2$ to the normal energy current. Its time derivative in the energy density cancels the spatial derivative of this extra current. Lean checks all five conservation equations.

== Tracking a set without regularity assumptions
At time zero write $a=R(x_0)$. The particle with initial coordinates $(x_0,y,z_0)$ moves to
$ Phi_t (x_0,y,z_0)=(X(a+t),y,z_0+t F(a,y)). $
The first coordinate fixes $a$ uniquely. Subtraction recovers the initial axial position. Lean proves uniqueness of trajectories and constructs a homeomorphism carrying the frontier of every set $B subset RR^3$ onto the frontier of $Phi_t (B)$. The marker can be curved or disconnected. Its motion adds no traction, mass or surface energy.
#lead[Vorticity along one particle.][The normal component is $partial_y F$. The transverse component is $-partial_a F/(M v(a+t))$. Thus its downstream limit is the upstream limit divided by $d$. For $M=2$ the amplification factor is two.]
This mechanism transports an arbitrary axial shear through a plane layer. It leaves the pressure profile unchanged. It cannot predict the distortion of a shock by an incident three-dimensional vortex. In particular the curved marker is a surface in a single gas, separate from the loaded material interfaces in Section 82.
#verified("conserved", "particle", "particle_unique", "surfaces", "curl_at", "curl_jump")

#sc(86, [Two heat measures and one entropy jump])
There are three distinct questions about the same fluid crossing the shock. What viscous heat was released? How much warmer is the downstream gas than an isentropic compression would predict? How much entropy was generated? Set $D=kappa ("div" u)^2$ and take specific heat at constant volume equal to one.
#table(columns:(1.27fr,0.74fr,1.38fr,0.63fr),inset:4pt,align:(left,center,center,right),
  [*Diagnostic*],[*Density*],[*Integral over $x$*],[$M=2$],
  [Viscous heat],[$D$],[$B$],[0.341117],
  [Energy excess],[$D v/d$],[$J=M (A(d)-A(1))/d$],[0.500000],
  [Entropy],[$D/e$],[$M log(A(d)/A(1))$],[0.446287],
)
$ B=(3 M^3)/2 ((1-d^2)/2 +d log d), quad J=2(M^2-1)^3/(9 M (M^2+2)). $
The primitive of $kappa (v')^2/v$ in material time reduces to an elementary function of $v$. Weighting each contribution by $v/d$ accounts for further compression. The entropy calculation integrates the logarithmic derivative of $A$. Entropy has different units from either energy.
#block(height:127pt,width:100%,[
  #let pt(k,y) = ((28+3.2*k)*1pt,(99 - 151*y)*1pt)
  #let val(k,w) = {
    let z = calc.exp(3*(k/30 - 2))
    let v = .5+.5/(1+z)
    let dv = 1.5*z/(1+z)/(1+z)
    2*dv*dv/w(v)
  }
  #for y in (0,0.2,0.4,0.6) {
    place(top+left,line(start:pt(0,y),end:pt(120,y),stroke:.45pt+rule))
    place(top+left,dx:8pt,dy:(94 - 151*y)*1pt,mini(str(y)))
  }
  #for i in (-2,-1,0,1,2) {
    place(top+left,dx:(216 + 96*i)*1pt,dy:102pt,mini(str(i)))
  }
  #for (col,w) in ((rust,v=>0.5),(teal,v=>v)) {
    for k in range(120) {
      place(top+left,line(start:pt(k,val(k,w)),end:pt(k+1,val(k+1,w)),stroke:1.6pt+col))
    }
  }
  #place(top+left,dx:42pt,dy:17pt,text(size:9pt,fill:rust)[Downstream weighting])
  #place(top+left,dx:303pt,dy:46pt,text(size:9pt,fill:teal)[Local heating])
])
#caption[Figure 13.][Power density in material time $r$, with $M=2$ and $kappa=1$. Multiplication by $M v$ converts each spatial density to this coordinate. The area between the curves is approximately 0.158883.]
#lead[Three limits.][For any bounded continuous test function $phi$, each density integrated against $phi(x)$ tends to its tabulated mass times $phi(0)$ as $kappa$ decreases to zero. The strict inequality $0<B<J$ holds for every $M>1$.]
Indeed $X_k (k r)=k X_1 (r)$ for viscosity $k>0$. After rescaling, each integral has the fixed integrable weight at viscosity one. Dominated convergence gives the limit. The entropy mass times $t^3$ also equals the entropy flux jump at the moving front used earlier. This last equality matches fluxes. It does not turn the steady layer into an accelerating solution.
#verified("shock_vortex", "whole_layer", "bulk_strict", "spatial_deltas", "entropy_delta", "entropy_flux_match")

#sc(87, [Heating along any material path])
The discrepancy in Section 86 also occurs away from shocks. Follow a material parcel from $a$ to $b$ with positive specific volume $v$, its rate $v'$, specific internal energy $e$ and continuous specific heating power $q$. Assume the calorically perfect gas law with $g=gamma-1$ and the first law
$ e'=q-g e v'/v. $
The result allows both signs of $q$ and any differentiable volume history. No spatial symmetry or velocity bound occurs in this argument.
#lead[Weighted heat identity.][Define $w(t)=(v(t)/v(b))^g$. The energy in excess of reversible compression from the same initial state is
$ J=e(b)-w(a)e(a)=integral_a^b w(t) q(t) dif t. $
Thus $J-integral_a^b q(t) dif t=integral_a^b (w(t)-1) q(t) dif t$.]
#proof[Differentiating $w e$ cancels the mechanical compression term exactly. The positive volume keeps the real power differentiable. Integrate the remaining continuous derivative on the closed interval.]
== Bounds from a volume range
For $q>=0$ and measured bounds $0<l<=w<=u$, the actual heating lies in $[J/u,J/l]$. In pure compression with $g>0$, $w>=1$ and $J$ overstates or equals the generated heat. In expansion the inequality reverses. With compression followed by expansion, the timing of the heating matters.
== Two direct applications
On the shock profile use $g=1$ and $q=kappa (v')^2/v$. For a moving gas cell use the extensive version with $v=V_i$, $e=K_i/V_i$ and $q_i=kappa_i D_i^2/V_i$. Lean derives the first law in both settings. The latter applies to every forward evolution in Section 77.
#verified("history_identity", "history_gap", "history_bounds", "layer_first_law", "cell_first_law")

#sc(88, [A sign change after release])
Replace the gas term in the five-channel balance by the endpoint quantity $J(t)=sum_i (K_i (t)-K_i (0))/V_i (t)$. Let $B_g$ denote cumulative gas viscous heat on this page. The resulting excess on the left of the balance is
$ b(t)=J(t)-B_g (t)=sum_i integral_0^t (V_i (r)/V_i (t)-1) q_i (r) dif r, $
$ b'(t)=-sum_i (K_i (t)-K_i (0)) D_i (t)/V_i (t)^2. $
The other four heat terms are unchanged. The difference represents mechanical work on energy that was generated earlier.
#block(height:124pt,width:100%,[
  #for (j,case) in runs.enumerate() {
    let x = 29 + 221*j
    let lim = if j==0 {0.0006} else {0.00015}
    let zero = (1.3783531751,1.5589647489).at(j)
    let pt(i,b) = ((x+5.8*i)*1pt,(55 - 45*b/lim)*1pt)
    for k in (-1,0,1) {
      place(top+left,dx:x*1pt,dy:(55 - 45*k)*1pt,line(length:185.6pt,stroke:0.5pt+rule))
      place(top+left,dx:(x - 23)*1pt,dy:(50 - 45*k)*1pt,mini(str(calc.round(k*lim*1000000))))
    }
    place(top+left,line(start:pt(zero*16,lim),end:pt(zero*16,-lim),stroke:(paint:grey,thickness:.6pt,dash:"dashed")))
    for (i,r) in case.rows.enumerate() {
      let b = -r.heat.bulk
      for h in range(8) {
        let l = if h==0 {0} else {r.Q.at(h - 1)}
        b += 2*(r.K.at(h) - 1/256)/(r.Q.at(h) - l)
      }
      let (u,w)=pt(i,b)
      place(top+left,dx:u - 2pt,dy:w - 2pt,circle(radius:2pt,fill:if b>0 {rust} else {teal}))
    }
    for i in (0,8,16,24,32) {
      place(top+left,dx:(x+5.8*i - 4)*1pt,dy:102pt,mini(str(i/16)))
    }
  }
])
#caption[Figure 14.][The two pulse experiments, in the order used in Figure 11. Dots show $10^6 b$ from the stored states. Dashed lines mark interval estimates of the crossing. Vertical scales differ.]
#table(columns:(1fr,1fr,1fr,2.2fr),inset:4pt,align:(left,right,right,center),
  [*Load*],[$10^6 b(1)$],[$10^6 b(2)$],[*Zero in the interval $[1,2]$*],
  [$+60%$],[125.059],[$-597.234$],[$[1.3783531751457,1.3783531751459]$],
  [$-30%$],[$-11.754$],[127.651],[$[1.5589647489098,1.5589647489100]$],
)
After release each run has exactly one crossing. On each time step, interval evaluation either excludes zero or proves strict monotonicity. In the latter case endpoint signs decide existence. On the crossing step we bisect 38 times. Lean proves the rate and the criterion. Section 89 describes the external computation supplying the inequalities.
#verified("corrected_balance", "bias_value", "bias_rate", "bias_crossing")

#sc(89, [Bounding a full time interval])
Each run uses the exact rational constants of the standard model. The state consists of eight values each of $Q,H,K$ and four integrated powers. The remaining slip integral is $3t/16$. Compression and exterior work follow from the energy balances. No auxiliary solution enters the enclosure.
== A check before a step
On a slab of length $h$ set $theta=(t-t_0)/h$. Given the initial box $[p,q]$, enclose the scaled right-hand side $h f$ by $[a,b]$ on a tentative box $[l,u]$ for the full slab. Require, component by component,
$ l<p+min(0,a), quad q+max(0,b)<u. $
If any component first reached a face, the mean value theorem up to that contact would put it strictly inside. In the implementation every accepted box also has strictly positive volumes, gas invariants and shell inertia. Failure to enclose any step stops the calculation.

== Normalized coefficients
Let $A_0$ be one component and $A_k'=(k+1)A_(k+1)$ in normalized time. Only the open interval needs these derivative relations. Lower and upper bounds on $A_k (0)$ for $k<m$, together with bounds on $A_m$ throughout the slab, enclose $A_0(theta)$ between the two corresponding polynomials for $0<=theta<=1$. Lean proves the comparison by downward induction and propagates it over any finite sequence of steps.
#lead[Scope of verification.][Lean proves these implications. Python evaluates the recurrences using Arb at 512-bit working precision. The coefficient code, ball operations, numerical inequalities and saved bits are outside the Lean kernel.]
The pulse has a change of analytic branch at $t=1$. No Taylor step straddles the switch. Each closed slab uses its own analytic extension, even at the common endpoint.
#verified("tube_strict", "taylor_enclosure", "taylor_nodes", "taylor_dense", "taylor_reading_error")

#sc(90, [What survives time sampling?])
Compare the 1024-step RK4 run to enclosures of the same eight-cell differential system. The independent enclosure uses 512 time steps, Taylor coefficients through order 41 and an interval coefficient of order 42 on each slab. The saved observations are interpreted as exact binary64 numbers. Each interval endpoint is rounded outwards on a lattice of spacing $10^(-20)$.
#table(columns:(1.53fr,1fr,1fr,1fr),inset:4pt,align:(left,right,right,right),
  [*Quantity*],[*Load*],[*Saved times*],[*Linear trace*],
  [Wall radius],[$+60%$],[$2.63 times 10^(-11)$],[$0.000337$],
  [Gas pressure],[$+60%$],[$5.37 times 10^(-9)$],[$0.02733$],
  [Effective pressure],[$+60%$],[$5.32 times 10^(-9)$],[$0.02709$],
  [Five heats, $ell_1$],[$+60%$],[$2.20 times 10^(-12)$],[$0.00001244$],
  [Wall radius],[$-30%$],[$2.99 times 10^(-12)$],[$0.000164$],
  [Gas pressure],[$-30%$],[$4.41 times 10^(-10)$],[$0.003358$],
  [Effective pressure],[$-30%$],[$4.24 times 10^(-10)$],[$0.003285$],
  [Five heats, $ell_1$],[$-30%$],[$1.24 times 10^(-13)$],[$0.000003133$],
)
#caption[Table.][Absolute upper bounds, maximized over the cells where applicable. The saved column covers 33 times. The trace column covers every time from zero to two for straight segments through the very same samples.]
== How large is the interpolation error?
Subtract the linear trace from the first two normalized coefficients before interval evaluation. For derived pressures and radius use first-order expansions with second-order remainder on the slab. The five-heat column bounds the sum of absolute deviations at the same time.
#lead[A lower bound.][At $t=35/32$ the increased-load centre pressure differs from the displayed straight line by at least $0.0268788$. At $61/32$ the corresponding error for reduced load is at least $0.00329835$.]
These lower bounds compare an enclosed pressure at a time node of the verifier with the exact rational value of the interpolant. Even an accurate set of saved readings can conceal a large excursion.

#sc(91, [Time queries with integer coefficients])
The verifier already computes the data needed to evaluate between frames. For each slab keep coefficients through degree 18 for every state component, pressure, radius and heat. Round each to an integer multiple of $delta=10^(-20)$. Drop trailing zeros.
== A bound after storage
Write $I_j$ for the ball containing the normalized initial coefficient, $C_j$ for the stored integer and $R_(19)$ for the ball containing the nineteenth coefficient on the entire slab. Since $0<=theta<=1$, a uniform absolute error bound for the stored polynomial is
$ sum_(j=0)^18 sup_(x in I_j) abs(x-delta C_j)+sup_(x in R_(19)) abs(x). $
We use the upper endpoint of interval arithmetic for this expression and round upwards. Each step is initialized from the higher order enclosure in Section 90. Errors from the stored polynomials do not feed back into integration.
#table(columns:(1.8fr,1fr,1fr),inset:5pt,align:(left,right,right),
  [*Maximum in ticks of $delta$*],[$+60%$],[$-30%$],
  [Any of 40 gas readings],[5],[5],
  [Wall radius],[4],[4],
  [Any one heat],[4],[4],
  [Five heats, $ell_1$],[15],[13],
)
== Evaluating a rational time
Use exact rational Horner evaluation and expand by the stored error before rounding both endpoints outwards. At $35/32$ the centre pressure for the increased load is enclosed by
$ [2.35486690615252563732,2.35486690615252563742]. $
Each adjacent pair of polynomials need only agree within its error intervals. A checksum binds the coefficient blocks, the units, the error vector and the amplitude. The CAE tests compare the one-sided values at all 1,022 joins of the two runs.
#tight[#ref(21)[See #link("https://www.cs.toronto.edu/pub/reports/na/Taylor_Models_ODES_2006.pdf")[On Taylor Model Based Integration of ODEs] for the validated integration method and #link("https://flintlib.org/doc/arb/elementary.html")[FLINT] for ball evaluation of elementary functions.]]

#sc(92, [What the three results establish])
The same pressure convention runs through the work. The gas has $p=rho e$ and normal traction corresponding to $P=p-kappa "div" u$. This permits direct comparison of local heating, energy excess and compression work. It does not identify all the solutions as one motion.
#table(columns:(1fr,1.5fr,1.5fr),inset:5pt,
  [*Problem*],[*Controlled inputs*],[*Conclusion*],
  [Expanding cylinder],[Matched exterior load, arbitrary axial shear],[Exact continuum fields, sharp mesh error and a constant energy deficit],
  [Planar shock],[Any normal $M>1$, axial shear and arbitrary material markers],[Transported vorticity and three concentrated measures],
  [Pressure pulses],[Two prescribed loads, eight gas cells and continuous material layers],[Time enclosures, five heats and the sign of the endpoint bias],
)
== What was checked independently
For two amplitudes and seven expansion points or one-sided extensions per amplitude, a second series implementation reconstructs the unsimplified material stresses. It checks the 28 differential equations through the order used in integration. A separate run with 480 steps and order 48 gave overlapping intervals at all 6,716 comparisons on 73 rational times per case. Both implementations use the same physical equations. Agreement is a check on the computation.
== Limit of the result
The pressure pulses have no proved continuum limit here. The planar layer does not deform a solid. No argument transfers the mesh estimate of Section 83 to an arbitrary moving shock. The shear is transported without changing the normal pressure. General three-dimensional feedback with a free interface, shock selection and deformable solid still needs a solution class, existence and stability estimates for that class, and a computable bound for the spatial residual.
#lead[Practical consequence.][A reliable comparison must identify the heat observable, the spatial model and the time representation. Changing any of the three can change a result even with an exact energy balance.]

#sc(93, [A single reversal along a material path])
A gas can keep producing heat while the difference between two readings changes sign. Let $v$ denote specific volume and $e$ specific internal energy along one particle. Take a constant $g=gamma-1>0$ and a continuous heating rate $q$. On $[0,T]$ assume
$ v>0, quad e'=q-g e v'/v, quad q>=0. $
Write $J=e(t)-(v(0)/v(t))^g e(0)$ for internal energy in excess of the reversible value, $Q=integral_0^t q(r) dif r$ for released heat and $b=J-Q$. Section 87 gives
$ J(t)=integral_0^t (v(r)/v(t))^g q(r) dif r, quad b'(t)=-g J(t) v'(t)/v(t). $

== When is there exactly one positive zero?
Suppose $0<s<T$. Require $v'<0$ and $q>0$ on $(0,s)$, then $v'>0$ on $(s,T)$ and $v(T)>=v(0)$. In particular the volume recovers its initial value or exceeds it. No symmetry around the turn is required.
#lead[Reversal theorem.][There is exactly one $tau in (s,T)$ with $J(tau)=Q(tau)$. The difference is positive on $(0,tau)$ and negative on $(tau,T]$. Both readings vanish initially.]
#proof[Every positive prefix contains an interval of positive heating, so $J>0$ there. The derivative above makes $b$ strictly increasing up to $s$ and strictly decreasing afterwards. For $0<r<T$ the volume is below $v(T)$, and the kernel $(v(r)/v(T))^g-1$ is negative. Integrating against $q$ gives $b(T)<0$. Continuity and strict decrease give the claim.]
The result uses only the first law along a path. A motion satisfying the momentum balance and compatible tractions must be supplied separately. We do this for one cylinder in Section 95.
#tight[#ref(22)[The inverse problem for pressure traces has a long engineering history. J. A. Gatowski et al., #link("https://doi.org/10.4271/841359")[Heat Release Analysis of Engine Pressure Data] (1984), also consider heat transfer, crevices and fuel injection. Here a closed particle obeys the first law and the comparison is between an endpoint excess and the integral of its heat source.]]
#verified("excess_pos", "bias_end", "bias_profile", "profile_unique")

#sc(94, [Particles that turn at different times])
Let $mu$ be a nonzero measure on a space of material labels. Each label $x$ has its own heat history, specific volume, exponent $g_x>0$ and turn $s_x$. Assume the conditions of Section 93 for almost every label. Consider
$ B(t)=integral b_x (t) dif mu(x). $
The zero of this integral need not occur at the zero of any particular particle.

== An overlap condition
Suppose there is a time $0<L<T$ with $s_x <= L$ and $b_x (L)>0$ almost everywhere. Thus the particles have turned by $L$ and their excesses still exceed the heat released. Require measurable readings at each time up to null sets and integrability of the two functions $x arrow.r b_x (s_x)$ and $x arrow.r b_x (T)$.
#lead[One zero for a continuum of labels.][There is a unique $tau in (L,T)$ where $B$ vanishes. Its sign is positive on $(0,tau)$ and negative on $(tau,T]$. The condition holds in particular for a common turn with $L=s$.]
#proof[The individual peaks and final values give one integrable bound $abs(b_x (t)) <= b_x (s_x)-b_x (T)$. Dominated convergence gives continuity. Each bias is positive through $L$ after the initial instant. From $L$ to $T$ almost every bias strictly decreases, so the integral does too. Its terminal sign is negative. Apply the intermediate value theorem.]

The argument never differentiates the integral and needs no monotonicity of $B$ before $L$. The overlap condition is sufficient. Sections 102–104 show why positive heat and recovery of every volume alone cannot guarantee one zero.
#verified("profile_bound", "continuum_reversal", "asynchronous_reversal")

#sc(95, [Compression and release in a cylinder])
Shift the radial clock of Section 81 by one. Put $u=t-1$, $S=1+c u^2$, $x=(X^2+Y^2)/(2S)$. The gas starts at radius $sqrt(1+c)$, reaches unit radius at $t=1$ and recovers its initial radius at $t=2$. For $c,kappa>0$ choose
$ a>c/2+4 kappa c^2/3, quad K=a-c x+4 kappa c^2 u^3/3. $
This condition keeps $K$ positive on $0<=x<=1/2$ and $t>=0$, including the compression phase. The gas density, velocity and normal pressure are
$ rho=1/S, quad bold(v)=(c u X/S,c u Y/S,F(x)), quad P=K/S^2-2 kappa c u/S. $
The axial profile $F$ may be any differentiable function. Its radial variation can carry vorticity. This variation does not enter the normal pressure in this model.

== A matched external load
Use the liquid and solid layers of Section 82. The exterior pressure is the signed load $P(u,1/2)-I(S)c-J_"shell" (S,c u)$, with the same inertia and resistance as before. The sleeve drive starts at physical time zero. This choice satisfies the local gas equations, normal interface motion, radial traction and sleeve laws throughout the cycle.
#lead[Power balance.][Let $M$ be kinetic energy plus elastic storage. In the notation of Section 82 the instantaneous balance is $dot(M)+C+sum_(i=1)^5 B_i =-p_e c u+beta s (u_s+s)$. All five rates use the same interface radius.]
For this load the continuum fields are constructed explicitly. Uniqueness is proved for the dynamics on each finite gas grid. No uniqueness assertion about the full continuum boundary problem is needed.
#verified("interior_gas", "physical_contact", "storage_rate", "shifted_unique")

#sc(96, [The same zero on every mesh])
Use the per-radian energies of Section 82. Compare the internal energy $U$ against its reversible transport from the initial cylinder. Only the gas term in the five-channel ledger is replaced. The two readings are
$ J(t) = U(t) - (1+c)/S U(0) = 2 kappa c^2 (1+u^3)/(3 S), $
$ Q(t) = integral_0^t integral_0^sqrt (S(r)) kappa ("div" bold(v))^2 R dif R dif r
       = 2 kappa c^2 integral_(-1)^u r^2/(1+c r^2) dif r . $
Here $S(r)=1+c(r-1)^2$ uses physical time in the radial integral. Define $G(c,u)=(J-Q)/(2 kappa c^2)$. Its derivative is
$ partial_u G = - (2c u(1+u^3))/(3(1+c u^2)^2). $
Since $G(c,-1)=0$, the gap is positive through the turn. It is negative at $u=1$ by the integral above. On $u>0$ it strictly decreases, giving a unique positive-time reversal at $tau=1+D(c)$, with $0<D(c)<1$.

== What survives spatial discretization
Use $N>=1$ equal mass cells. On the unique solution for the matched initial state, the sum of the cell biases is exactly $J-Q$ for every forward time. Each of the five cumulative heats also agrees with its continuum integral. Neither statement requires a limit.
#lead[An observable can be exact on an inaccurate grid.][Both thermodynamic and effective pressure have maximum absolute reconstruction error $c/(2N)$, attained at the axis at $t=1$. Yet every $N$ gives the same reversal time.]
#block(height:110pt,width:100%,[
  #let tick(t,y) = ((26+200*t)*1pt,(92 - 65*y)*1pt)
  #for y in (0,0.5,1) {
    place(top+left,line(start:tick(0,y),end:tick(2,y),stroke:0.5pt+rule))
    place(top+left,dy:(86 - 65*y)*1pt,mini(str(y)))
  }
  #for t in (0,1,1.68780724,2) {
    place(top+left,line(start:tick(t,0),end:tick(t,1.32),stroke:(paint:grey,thickness:0.4pt,dash:"dashed")))
    place(top+left,dx:(23+200*t)*1pt,dy:94pt,mini(if t > 1 and t < 2 [ $tau$ ] else {str(t)}))
  }
  #let j(t) = (1+calc.pow(t - 1,3))/(1+calc.pow(t - 1,2))
  #let q(t) = 3*(t - calc.pi/4 - calc.atan(t - 1).rad())
  #for (f,col) in ((j,teal),(q,rust)) {
    let pts = range(201).map(i=>tick(i/100,f(i/100)))
    place(top+left,curve(curve.move(pts.first()),..pts.slice(1).map(p=>curve.line(p)),stroke:(paint:col,thickness:1.5pt)))
  }
])
#caption[Figure 15.][Readings for $c=1$, divided by $J(1)$. The teal curve is $J$ and the rust curve is $Q$. The first vertical guide inside the graph marks the turn. At the second guide the bias vanishes, even though viscosity is still producing heat.]
With the exact axial integral included, total gas energy on the grid is short by $c/(8N)$. The discrete equations here use continuous time.
#verified("grid_gap", "heat_reversal", "shifted_limit", "shifted_total")

#sc(97, [Reading compression from a time])
Suppose the start and the turn are known. Can one recover the strength of the compression from a single measurement of $tau$? Put $u=tau-1$.
#lead[Identifiability.][The map $c arrow.r D(c)$ is strictly decreasing on $c>0$. Its image consists exactly of $u>1/2$ satisfying $3-5u^2-2u^5>0$. For each such reading there is exactly one $c$.]
The positive viscosity, initial pressure offset, axial profile and mesh count disappear from the equation for the zero. They cannot all be identified from it.

== A monotone integral
Define $M$ and $A$ on this page by
$ M(c,u)=integral_(-1)^u ((r^2-u^2)r^2)/(1+c r^2) dif r, quad A(c,u)=(1+c u^2)M(c,u). $
Then $G=c M/(1+c u^2)$. The integrand of $A$ has a useful decomposition,
$ u^2(r^2-u^2) + (r^2-u^2)^2/(1+c r^2). $
For fixed $u>0$ the integral decreases strictly with $c$. The second term is dominated by the polynomial $(r^2-u^2)^2$ and tends to zero except at $r=0$. Hence
$ A(0,u)=(3-5u^2-2u^5)/15, $
$ lim_(c arrow.r infinity) A(c,u)=u^2(1-3u^2-2u^3)/3. $
The two strict endpoint signs give the stated image. Continuity gives existence. Since $G$ switches from positive to negative with increasing $u$, strict decrease of $A$ in $c$ also orders the zero times. No small-compression expansion enters this argument.
#verified("gap_moment", "normalized_kernel", "delay_range", "delay_inverse", "delay_fall")

#sc(98, [A bound for timing errors])
The fractional decrease of the initial volume at the turn is $sigma(c)=1-S(1)/S(0)=c/(1+c)$, using physical time. While $c$ has no upper limit, $sigma$ is between zero and one.

#lead[Global inverse estimate.][For every $c,d>0$,
$ abs(sigma(c)-sigma(d)) <= 175 abs(D(c)-D(d)). $
The constant is sufficient. We do not establish optimality.]

== Separation in compression
Take $c<=d$ and $u=D(d)<=v=D(c)$. Subtract the two integrands of $A$. On $-1<=r<=u$ both denominators are bounded by their values at $abs(r)=1$. Thus
$ A(c,u)-A(d,u) >= (sigma(d)-sigma(c)) integral_(-1)^u r^2(r^2-u^2)^2 dif r. $
The integral equals $4/175+(u^2-3/5)^2/3+8u^7/105$. In particular it stays away from zero throughout the admissible range.

== Spread in time
Since $A(d,u)=M(c,v)=0$, it remains to bound
$ A(c,u)=(1+c u^2)(M(c,u)-M(c,v)). $
Extending the first integral to $v$ adds a nonnegative tail. The difference of the kernels on this larger interval, multiplied by $1+c u^2$, is at most $v^2-u^2$ because $(1+c u^2)r^2<=1+c r^2$. Its integral is bounded by $(v+1)(v+u)(v-u)<=4(v-u)$. Combining the two estimates gives the result.
If two candidates fit the same recorded time within $epsilon$ and $delta$, their fractional reductions differ by at most $175(epsilon+delta)$.
#verified("normalized_separation_precise", "moment_spread", "inverse_stability", "observation_error")

#sc(99, [A machine-checked time bracket])
For $c=1$ the integral in Section 96 has primitive $r-arctan r$. Write $x=(1-u)/(1+u)$. For $0<=u<=1$,
$ G(1,u)=(1+u^3)/(3(1+u^2))-(1+u)+pi/2-arctan x. $
Near the zero, $x<0.19$. Let $P$ denote the alternating odd polynomial for the arctangent through degree 17. The derivative of $P(x)-arctan x$ is $x^18/(1+x^2)$. Integration from zero yields
$ P(x)-x^19/19 <= arctan x <= P(x). $
With rational bounds for $pi$, the proof checks both signs using exact arithmetic.
#lead[Lean result.][The positive-time reversal for $c=1$ satisfies
$ 1.68780724030480 < tau < 1.68780724030481. $
The width is exactly $10^(-14)$.]

== Inverting an observation
The CAE program takes a rational time and an absolute uncertainty. It intersects that interval with the open range in Section 97 and bisects $sigma$ at both ends in reverse order. It evaluates $G$ by ball arithmetic with the primitive $r/c-arctan(sqrt(c)r)/(c sqrt(c))$. An unresolved sign stops the calculation after precision retries.
#table(columns:(1.65fr,1fr,1fr),align:(left,right,right),inset:5pt,
  [*Quantity*],[*Lower*],[*Upper*],
  [Fractional reduction],[0.498983],[0.501015],
  [Parameter $c$],[0.995940],[1.004069],
  [Peak error, $N=64$],[0.0077807],[0.0078443],
)
#caption[Example.][Midpoint reading $1.687807240304805$ with uncertainty $10^(-4)$. Bounds are rounded outwards. The program uses FLINT independently of the Lean proof. An interval reaching $tau=1.5$ from above gives no finite upper bound for $c$.]
#verified("gap_one_reduced", "atan_enclosure", "number_signs", "time_bracket")

#sc(100, [A refinement test with two pressure pulses])
The matched load of Section 95 was chosen for the exact motion. To test the sensitivity to spatial resolution with a specified input, return to the initially stationary gas of Section 88. Use the two exterior pressures $1+A sin^2 (pi t)$ through time one and unity afterwards. All meshes share the same input and shell parameters. The inverse law in Section 97 does not apply.

== Detecting a change of sign
We integrate the gas, two material layers and accumulated work with classical fourth-order Runge–Kutta and compensated state updates. The code evolves $K_i-K_i (0)$ directly. On $[1,2]$ a cubic Hermite interpolant matches both the bias and its rate from Section 88 at each end of each step. We search all intervals, including those with the same sign at both ends.
#let refined = json("../records/free_result/pulse_refine.json").cases
#let time-row(i) = {
  let a = refined.at(0).rows.at(i)
  let b = refined.at(1).rows.at(i)
  ([#a.cells], [#a.steps], [#calc.round(a.zero,digits:9)], [#calc.round(b.zero,digits:9)])
}
#table(columns:(1fr,1fr,1.45fr,1.45fr),align:(right,right,right,right),inset:6pt,
  [*Cells*],[*Steps*],[*$A=0.6$*],[*$A=-0.3$*],
  ..range(6).map(time-row).flatten(),
)
#caption[Table.][Time of the single interpolated zero after release. Steps cover the full interval $[0,2]$. The sign changes from positive to negative for compression and from negative to positive for the opposite pulse.]
#block(height:114pt,width:100%,[
  #for (i,r) in refined.enumerate() {
    let x = 14+222*i
    let a = r.rows.first().zero
    let d = r.rows.last().zero - a
    let pt(j) = ((x+39*j)*1pt,(86 - 67*(r.rows.at(j).zero - a)/d)*1pt)
    for j in (0,5) {
      let (_,y) = pt(j)
      place(top+left,dy:y,line(start:(x*1pt,0pt),length:195pt,stroke:0.55pt+rule))
    }
    let col=if i==0 {rust} else {teal}
    for j in range(6) {
      let (u,v)=pt(j)
      if j>0 {
        place(top+left,line(start:pt(j - 1),end:pt(j),stroke:1.25pt+col))
      }
      place(top+left,dx:u - 2.7pt,dy:v - 2.7pt,circle(radius:2.7pt,fill:col))
      place(top+left,dx:u - 6pt,dy:91pt,mini(str(r.rows.at(j).cells)))
    }
    place(top+left,dx:(x+2)*1pt,dy:0pt,mini(if i==0 [Compression, +60%] else [Release, −30%]))
  }
])
#caption[Figure 16.][Time of reversal by number of cells. Each panel spans the interval between its first and last times in the table. Lines connect observations. No fitted limit is used.]
Each fine run was paired with a computation using half as many steps. Across all twelve pairs the largest absolute change in the zero time was below $8 times 10^(-15)$. The two eight-cell times and slopes lie in the separate enclosures of Section 90. The larger meshes have no such enclosure here.
#lead[Mesh dependence.][Changing from eight to 256 cells moves the crossing by about 0.0126 and 0.0170 time units. Reducing the time step alone cannot measure this effect.]

#sc(101, [How the five heat readings change])
For the same two pressure pulses, compare the heat accumulated by time two. The drive is unchanged, so the external slip contribution is prescribed. The other four respond to the computed gas and interface motion.
#let heat-row(k) = {
  let h(i,j) = calc.round(refined.at(i).rows.at(j).heat.at(k),digits:8)
  ([#h(0,0)], [#h(0,5)], [#h(1,0)], [#h(1,5)])
}
#set text(size:11.6pt)
#table(columns:(1.28fr,1fr,1fr,1fr,1fr),align:(left,right,right,right,right),inset:4pt,
  [*Mechanism*],[*+60%, 8*],[*+60%, 256*],[*−30%, 8*],[*−30%, 256*],
  [Gas bulk],..heat-row("bulk"),
  [Liquid drag],..heat-row("drag"),
  [Liquid strain],..heat-row("liquid"),
  [Solid strain],..heat-row("solid"),
  [Slip],..heat-row("slip"),
)
#set text(size:12.65pt)
#caption[Table.][Per radian and unit axial length. The column headings give the peak pressure change relative to the initial value and the number of gas cells.]
== Three separate checks
The gas stores the heat from volume viscosity. Its change in internal energy equals compression work plus this heat. The mechanical equation loses both terms and all four other heats. Adding the two equations leaves only the latter four heats on the loss side. We checked these three balances at every accepted time on both step sizes.
Across all 24 runs, the largest absolute residual was below $1.23 times 10^(-15)$ and the smallest gas cell volume at any Runge–Kutta stage exceeded $0.00123$. All five cumulative heats were nondecreasing at the recorded steps.

== Interpretation
The first four terminal heats fall on each doubling in this experiment. These comparisons concern binary64 calculations. A small residual cannot certify the spatial error or the location of a zero in the continuum. For the eight-cell problem, the validated computation in Sections 89–91 supplies additional information about the exact trajectory in time.

#sc(102, [How many reversals can a sum have?])
Consider $n>=1$ equal-mass particles with positive turn times $s_i$. Prescribe the following histories with $g=1$ and specific heating rate $q=1$,
$ v_s (t)=1+(t-s)^2, quad e_s (t)=(1+t+((t-s)^3+s^3)/3)/v_s (t). $
The identity $(v_s e_s)'=v_s$ gives the first law. Energy stays positive. For $T>=2 max_i s_i$ all volumes have recovered and each particle meets the hypotheses of Section 93. The individual bias has the simple form
$ b_s (t)= e_s (t) - (v_s (0))/(v_s (t)) e_s (0) - t
  = (t^2(s-2t/3))/(1+(t-s)^2). $
Its single positive zero is $3s/2$. What can happen when the turn times are far apart?

#lead[Sharp count.][For this family the sum $B(t)=sum_i b_(s_i) (t)$ has at most $2n-1$ distinct positive zeros, counting contacts as well as crossings. For every $n$ there are admissible histories attaining the bound with strict sign changes.]

== The upper bound
Remove $t^2$ and multiply by the product of the $n$ positive quadratic denominators. Each summand has a linear numerator and $n-1$ remaining quadratic factors. The resulting polynomial has degree at most $2n-1$. It is strictly negative for sufficiently large $t$, so it cannot vanish identically. The real root bound gives the result even if turn times coincide.
The specific volume, heat and energy in this construction are prescribed histories. No pressure or force causing these histories in a spatially connected gas is assumed to exist.
#tight[#ref(23)[A related degree count occurs in the #link("https://sites.stat.washington.edu/jaw/COURSES/580s/581/LECTNOTES/ch4-rev1.pdf#page=19")[Cauchy location likelihood equation, Example 3.4]. Half its score at $t$ sums $(s_i-t)/v_(s_i) (t)$. The heating signal $B(t)/t^2$ adds the positive term $(t/3) sum_i 1/v_(s_i) (t)$. The degree argument is classical. Attainment here must also respect the first law and the recovery time of every particle.]]
#verified("turn_cycle", "turn_energy_pos", "blend_physical", "blend_upper")

#sc(103, [Attaining the bound at every size])
Start with a particle turning at one. Its bias is positive at one and negative at two. Suppose $m$ particles give $2m$ strictly alternating samples, the last negative at $T$, and every turn is at or before $T/2$.

== Adding a late turn
At each fixed sample time $t$, the contribution $b_s (t)$ of one more particle tends to zero as $s$ tends to infinity. Finitely many strict signs therefore persist. Take $s>T$ sufficiently large to preserve all of them and also require $s>3m$.
At $t=s$ the new contribution equals $s^3/3$, whereas the sum from the earlier particles is at least $-m s^2$. Thus the total is positive. At $2s$ every term is strictly negative. These two samples extend the alternating list and restore the terminal volume condition.
#lead[Conclusion.][Induction gives $2n$ positive sample times. The intervening open intervals are disjoint and each contains a root. The upper bound forces exactly one root in each interval and excludes every additional positive zero.]
#verified("late_part", "flip_stable", "blend_lower", "attained_flips", "flip_roots", "capacity")

== Two particles already suffice
For turns at 1 and 12, Lean verifies alternating signs at $1,2,12,24$. The three roots are enclosed below using rational polynomial arithmetic. The formal sign proof and the numerical isolation use separate implementations.
#table(columns:(1fr,1.3fr,1.3fr),align:(center,right,right),inset:5pt,
  [*Direction*],[*Lower*],[*Upper*],
  [$+ arrow.r -$],[1.735691791],[1.735691792],
  [$- arrow.r +$],[4.393673128],[4.393673129],
  [$+ arrow.r -$],[16.620635079],[16.620635080],
)
#block(height:112pt,width:100%,[
  #let f(s,t) = (s - 2*t/3)/(1+(t - s)*(t - s))
  #for (x,a,b,scale) in ((14,0,6,63),(235,6,24,15)) {
    let pt(t,y) = ((x+196*(t - a)/(b - a))*1pt,(66 - scale*y)*1pt)
    place(top+left,line(start:pt(a,0),end:pt(b,0),stroke:0.65pt+grey))
    for i in range(200) {
      let t = a+(b - a)*i/200
      let u = a+(b - a)*(i+1)/200
      let y = f(1,t)+f(12,t)
      let v = f(1,u)+f(12,u)
      let segment(a,b,z) = place(top+left,line(start:a,end:b,stroke:(paint:if z>0 {rust} else {teal},thickness:1.45pt)))
      if y*v < 0 {
        let mid = pt(t+(u - t)*y/(y - v),0)
        segment(pt(t,y),mid,y)
        segment(mid,pt(u,v),v)
      } else {
        segment(pt(t,y),pt(u,v),y+v)
      }
    }
    for t in (a,a+(b - a)/3,a+2*(b - a)/3,b) {
      let (u,v)=pt(t,0)
      place(top+left,dx:u - 4pt,dy:92pt,mini(str(t)))
    }
  }
])
#caption[Figure 17.][Values of $B(t)/t^2$ on successive time intervals, with different vertical scales. At zero we plot the continuous extension. Rust and teal indicate positive and negative values on the interpolated lines.]
#verified("three_changes", "sharp_reversals")

#sc(104, [An agreement without a sign change])
Take five turns at $s=2$ and four at $s=11$. Clearing the two distinct denominators gives
$ B(t)=(-6 t^2(t-4)^2(t-15))/((1+(t-2)^2)(1+(t-11)^2)). $
At four the readings agree without changing order. At fifteen they cross. A detector that only compares signs at adjacent sample points can miss the first event entirely.

== Resolving the double root
The offline calculator forms a polynomial over the rationals. It divides by the greatest common divisor with the derivative, counts distinct roots using Sturm variations and subdivides until each interval contains one root. It keeps split points off the roots and compares the original signs at both ends.
#table(columns:(1.5fr,1fr,1fr),align:(left,right,right),inset:5pt,
  [*Later group*],[*Contacts*],[*Crossings*],
  [$11-10^(-20)$],[0],[1],
  [$11$],[1],[1],
  [$11+10^(-20)$],[0],[3],
)
#caption[Exact rational inputs.][For the last case the two roots near time four are about $1.27 times 10^(-10)$ apart. The interval width used for classification is at most $10^(-15)$. This computation is separate from the Lean root-count theorem.]

== What a recorded time can tell us
The matched cylinder identifies a compression from a single event. The history class of Section 94 ensures one event without identifying a unique motion. In the last example even the number of events is sensitive to the inputs. Inferring a pressure field or five separate heat histories from a single unrestricted crossing time would need further measurements and a stability estimate for the selected solution class.
#tight[#ref(24)[M. Eberl, #link("https://isa-afp.org/entries/Sturm_Sequences.html")[Sturm’s Theorem], Archive of Formal Proofs (2014). Our rational computation uses the classical algorithm.]]

#sc(105, [Material motion with a compression energy])
#set text(size:12.6pt)
#set par(leading:10.4pt,spacing:11pt)
When can the stress used to prevent local collapse be removed? We return to the common material map of Section 1. The question concerns the evolution law itself, including its acceleration and thermal feedback. No particular trajectory is prescribed.

== The test space
Let $K$ be a compact body equal to the closure of its interior. Assign the three labels by measurable sets. For a real Hilbert space $H$ and three $C^2$ functions $e_i : RR^3 -> H$, put
$ u_i (q,X) = ⟨e_i (X),q⟩, quad y_q (X)=X+u(q,X), $
$ F = nabla_X y_q, quad J=det F, quad G = {q : J(q,X)>0 " for every " X in K}. $
The mass form $m$ is bounded and coercive on $H$. The stored energy $W$ includes the pressure contribution $p (J+1/J)$ in all phases and quartic shear in the solid. The four loss observations and the compressive inlet act on the common velocity.

#lead[An adjustable law.][Define $g(J)=(J-1)^4/J^3$ and $P(q)=integral_K g(J) dif X$. For each test $w in H$ require
$ m(dot(v),w) + D W(q) w+r D P(q) w = ⟨f(v,z),w⟩, $
where $dot(q)=v$ and the book $z$ follows the original seven scalar rates. The coefficient $r$ is nonnegative. At zero the equation is exactly the previous material test law.]

The new stress is $r g'(J) "cof"(F)$ with $g'(J)=(J-1)^3(J+3)/J^4$. Its power is an exact time derivative. Counting that work as dissipated heat would change the balance. Lean differentiates the volume integral on the open admissible set and proves local Lipschitz bounds for both the energy and its force.
#verified("original", "guard_rate", "guard_work", "flow_lip", "motion_iff")

#sc(106, [How much material near a vanishing determinant?])
Suppose the parameter tends to $a$ from admissible states and $P$ stays bounded. At a label $X$ say that the body has positive upper volume density if there is a $d>0$ such that, at arbitrarily small positive radii $s$,
$ |K inter B(X,s)| >= d s^3. $
Neither a common coefficient for all labels nor a fixed ratio of successive radii is required.

#lead[Local conclusion.][At every such label $J(a,X)>0$. The assertion includes boundary labels, even if the volume estimate is available only at a sparse sequence of scales.]

#proof[If $J(a,X)<=0$, local Lipschitz continuity in parameter and position gives $0<J(q,Y)<=C s$ when $Y in K inter B(X,s)$ and $q$ is sufficiently close to $a$. Take $C s<=1/2$. Then
$ g(J(q,Y)) >= 1/(16 C^3 s^3). $
Choose an inner ball with volume at most $d s^3/2$. The portion of material between these balls costs at least $d/(32 C^3)$. Start the next shell inside the smaller ball. Given any finite budget, choose sufficiently many shells, then take the parameter close enough for all their estimates to hold together. This contradicts the budget.]

== Why the boundary matters
The hypothesis holds in the interior, at a vertex of any solid cone in the body and on a convex subset with nonempty interior. In particular a finite union of closed solid tetrahedra satisfies it, including the edges and vertices. The exponent three exactly cancels the spatial volume scaling in this argument.
#verified("thick_cone", "thick_convex", "critical_accumulation", "thick_positive")
#tight[#ref(25)[T. J. Healey and S. Krömer, #link("https://www.numdam.org/item/COCV_2009__15_4_863_0/")[Injective weak solutions in second-gradient nonlinear elasticity], ESAIM COCV 15 (2009), 863–871. They obtained strict determinant positivity for finite-energy deformations under different regularity and constitutive assumptions. Here the compactness needed in time comes from a parameter limit.]]

#sc(107, [Continuation without a shape ansatz])
Call a body and kernel protected if at each label either the density hypothesis of Section 106 holds or the kernel guarantees $J(q,X)>0$ for every $q in H$. This condition can be checked from the reference configuration alone. For a convex body every kernel qualifies.

#lead[Existence and uniqueness.][For protected data, $r>0$, $q(0) in G$ and any initial velocity, there is a single trajectory on all nonnegative times. Its restriction to any finite interval is unique. There is no smallness condition on the initial velocity.]

== Energy and continuation
Write $E_r=m(v,v)/2+W(q)+r P(q)$. Denote the five cumulative losses by $Q_i$, reversible compression by $R$ and supplied work by $A$. Along the exact trajectory
$ E_r (t) + sum_i Q_i (t)+R(t) = E_r (0)+A(t). $
The losses and $R$ are nonnegative. The inlet bounds $A(t)$ above by $t$ times a finite cap $U$. If $m(w,w)>=c norm(w)^2$, then for $t<=T$,
$ norm(v(t)) <= sqrt((2(E_r (0)+T U))/c), quad r P(q(t)) <= E_r (0)+T U. $

At a putative finite endpoint the first bound makes $q$ Cauchy. The second and Section 106 keep its limit in $G$. The force is locally bounded there. The port bounds control the acceleration and book rates, so the full state has a limit and local continuation applies. The proof uses completeness even when bounded balls in $H$ are noncompact.
#verified("energy_book", "controls", "extend_motion", "guarded_path", "guarded_horizon")

== What this leaves open
The bound on $r P$ deteriorates when used to estimate $P$ as $r$ decreases. A positive determinant controls local orientation. It cannot by itself rule out a distant part of the body arriving at the same point.

#sc(108, [One map for every material interface])
For geometry we ask for a stronger conclusion at each admissible $q$. Suppose $y_q$ agrees off $K$ with an orientation-preserving $C^1$ homeomorphism $h_q$ of the ambient space whose derivative has positive determinant everywhere. The exterior hypothesis concerns all parameters, so it also protects thin boundary labels.

#lead[Global inversion.][Every admissible placement has a $C^2$ inverse. For any two sets $A,D$ of material labels,
$ partial (y_q (A)) inter partial (y_q (D)) = y_q (partial A inter partial D). $
The result holds simultaneously for all pairs, including triple junctions and irregular interfaces.]

#proof[Off the interior of the body, continuity identifies the spatial derivative with that of the frame. Inside it, admissibility supplies the determinant test. The inverse function theorem gives local homeomorphisms. Compose with the inverse frame. The composition is the identity off a compact set and is a closed map. The set of targets with a singleton fibre is both open and closed. A point outside the compact set and its image has that property. Connectedness gives exactly one preimage everywhere. Now transport frontiers by the homeomorphism.]

== Moving and prescribed boundaries
A translation or a triangular shear may serve as the exterior frame. Three substitutions invert the triangular map. The occupied region is exactly $h_q (K)$, so the exterior constraint has a physical consequence. It prescribes how the outer shape depends on the parameter.

There is another route for a spatially affine placement on a nonempty body. Its derivative is constant in space. Admissibility at one label suffices for global inversion at that parameter. The continuation argument for a thick body can then operate with a freely changing affine outer surface.
#verified("exterior_bijective", "exterior_region", "affine_invertible", "good_interface")

#sc(109, [Local deformations coupling all three axes])
The admissible class contains maps that couple every spatial direction and change volume. Choose any positive integer $n$ and any nonempty reference body of Section 105. Select $n$ different interior labels $X_k$ and disjoint smooth windows $eta_k$ supported in the interior, each equal to one near its centre.

== Prescribing the local deformation
Use one amplitude per window. With vectors $d_k$ and matrices $A_k$, set
$ u(q,X)=sum_k q_k eta_k (X)(d_k+A_k (X-X_k)). $
The displacement and its gradient at the centre are $q_k d_k$ and $q_k A_k$. If every $d_k$ is nonzero, an undetectable amplitude vector must vanish at every centre. This is the visibility needed by the physical inertia construction.

#lead[A fully coupled example.][Take every $d_k=(1,1,1)$ and $A_k$ with diagonal two and every other entry one. At each centre
$ J(q,X_k)=(1+q_k)^2 (1+4q_k). $
There are arbitrarily small admissible states with all amplitudes positive. The nine entries of each gradient of the placement are positive there and the determinant exceeds one.]

The windows fix the exterior and the interface theorem applies. Section 107 gives a global evolution from these data at every positive strength. The centre calculation describes the initial states. It does not require their expansion to persist.
#verified("patches_at", "patch_gradient", "patch_visible", "dense_volume", "expanding_patches")

== Physical inertia and incident speed
In finite dimension visibility permits zero auxiliary inertia. At any chosen initial shock Mach number $M>1$, prescribing a relative closing speed $2(M^2-1)/(3M)$ gives that inlet Mach number at launch. Subsequent speed is determined by the response. In infinite dimension the earlier coercivity obstruction for unmodified physical mass still applies.
#verified("ordinary_launch", "global_guard")

#sc(110, [Removing the additional stress])
Fix $T>=0$, the initial state and inertia. Call a family separated if some $delta>0$ works for arbitrarily small $r>0$. For each selected strength a trajectory must exist on $[0,T]$ and satisfy $J>=delta$ on the whole space-time cylinder of labels. The selected strengths need not form an interval.

#lead[Necessary and sufficient condition.][For every kernel of Section 105 and admissible initial data, the original test law has a solution on $[0,T]$ if and only if a separated family exists. This equivalence requires no protection condition, convexity or independently given exterior frame.]

== From a regular solution to separation
The image of a regular trajectory on a closed time interval is compact in the state space. Around it local Lipschitz bounds yield a tube for the perturbed equation. The additional vector field has size at most $C r$ there. The comparison estimate constructs a perturbed solution at every sufficiently small strength, with uniform state error at most $B r$. Compactness of the original orbit and of the label set gives one strictly positive lower bound on $J$ throughout a smaller tube.
#verified("remove_guard", "uniform_margin")

== From separation to a regular solution
Apply the forward comparison on any closed prefix of the maximal original solution. Uniqueness identifies the perturbed trajectory on that prefix with the restriction of the selected trajectory on the entire interval. Taking arbitrarily small strengths transfers the same volume floor to the original solution.

A finite endpoint of a shorter interval would have a limiting placement by the velocity estimate. Continuity at each label preserves the positive floor at this limit, so continuation is possible. This rules out a shorter existence time. There is no subsequence extraction from a bounded Hilbert ball.
#verified("bounded_prefix", "margin_iff", "collapse_iff")

A finite list of successful computations alone cannot establish the quantifier over arbitrarily small strengths. Section 112 gives a different test for one computed curve.

#sc(111, [A simultaneous test for loss of regularity])
For protected data we may replace the volume floor by a bound on the unweighted integral $P$. The added energy in the equation is $r P$ and the distinction between the two bounds is essential.

#lead[Dichotomy at a fixed time horizon.][Exactly one of the following holds.
+ The original solution exists and is unique. For arbitrarily small positive strengths there are solutions whose unweighted $P$ stays below a common finite constant.
+ For every finite $E$ and every $delta>0$, at every sufficiently small positive strength there is a solution and an instant $t in [0,T]$ at which $P(t)>E$ and some label satisfies $J(t,X)<delta$.]

== Why the witnesses coincide
A regular original orbit gives a uniform bound on $P$ in its neighborhood. Conversely, a cofinal family satisfying that bound transfers it to every regular prefix by the argument of Section 110. The shell estimate prevents collapse at the endpoint.
#verified("bounded_value", "original_iff", "divergent_iff")

For the simultaneous statement note the pointwise comparison
$ p g(J) <= max(1, delta^(-2)) p (J + 1/J) quad (J >= delta). $
For $J>=1$ use $g(J)<=J$. Below one, use $g(J)<=1/J^3$. For $0<r<=1$ the energy bound thus gives
$ P(t) <= max(1,delta^(-2)) (E_1 (0)+T U)/p $
whenever the volume floor holds at $t$. On failure, request an energy larger than both this ceiling and the given $E$. Existence of the perturbed trajectory follows from Section 107. At the resulting instant the floor must fail.
#verified("floor_bound", "joint_failure", "material_dichotomy")

This theorem makes no assertion that a singularity actually occurs for a given body. On a regular branch the recovered motion controls positions, velocities, their material gradients and the full thermal book with error of order $r$.
#verified("uniform_recovery")

#sc(112, [A finite test for a computed trajectory])
Suppose a continuous trial $Y$ with right derivatives has residual at most $epsilon$ for the law with strength $r$. Let $M$ bound the norm of the *unweighted* added acceleration along this trial. The original residual is at most $epsilon+r M$. Both quantities may also be estimated by testing virtual work using the coercivity constant.

== A determinant test for the entire tube
Let $C$ bound the norms of the evaluation kernels and their first derivatives on the body. Pad each of the nine entries of the trial placement gradient by $C R$ on either side, where $R$ is the state radius. Each interval must enclose all times and labels in its cell.
#lead[Corner rule.][For an independent product of nine closed intervals the determinant is bounded below by $m$ throughout if and only if all corner determinants are at least $m$. There are at most 512 different corners.]
#proof[In each entry the determinant is affine, with slope equal to the corresponding cofactor. Move that entry to a nonincreasing endpoint and repeat for the remaining entries. For a correlated family the enclosing box may lose information. A failed check can be inconclusive.]
#verified("box_corner_below", "box_lower_iff", "valid_tube")

== The finite-horizon certificate
Let $K_0$ bound the Lipschitz constant of the original vector field on the tube. For initial discrepancy $a$ use
$ B(t)=a exp(K_0 t)+(epsilon+r M)(exp(K_0 t)-1)/K_0, $
with the continuous limit at zero. Strict corner positivity and $B(T)<=R$ together with the stated trial and Lipschitz bounds imply existence of the original solution and state error at most $B(t)$. The proof does not evaluate that solution.

Positions, velocities and both material gradients have error at most $C B(t)$. Under global inversion a single ambient diffeomorphism matches all interfaces, with this displacement bound on body labels. The state norm already bounds each of the five heat channels.
#verified("bulk_residual", "trial_transfer", "certified_box", "match_fronts")

#sc(113, [A nine-mode specimen with arbitrary tetrahedra])
#set text(size:11.8pt)
#set par(leading:9.4pt, spacing:9.6pt)
To exercise the test, choose $u(Q,X)=Q X$ for a general real three-by-three matrix $Q$ with the Frobenius norm. The state now contains $F=I+Q$, $V=dot(F)$ and seven book entries. All nine modes move independently. Each phase follows the same map. This is a spatially affine restriction of the test law.

== Exact integration of the geometry
A mesh consists of finitely many closed tetrahedra with disjoint interiors and rational vertices. The program tests separation along face normals and cross products of edges. Zero-volume contact is permitted. With phase densities one, two and three, respectively, form $H=integral_K rho X X^T dif X$. A tetrahedron of volume $b$, vertex vectors $a_i$ and sum $s$ contributes
$ rho b (s s^T + sum_i a_i a_i^T)/20. $
For the cube $[-1,1]^3$, centre a solid cube of side one at the origin and fill the lower half outside the solid with water. Then $H=(33/8) I$. In a second partition the largest coordinate determines the phase. Let $X_1,X_2,X_3$ designate solid, liquid and gas in that order. The inverse moment matrix is now
$ H^(-1)=1/8416 mat(1511,114,-9;114,1596,-126;-9,-126,1671). $

== A common momentum equation
Write $b$ for total volume, $s$ for solid volume and $I_1=F : F$. With pressure $1/8$ and rigidity one the stored energy is
$ W=b/8 (J+1/J) + s I_1 (I_1 /3-J^(2/3)). $
The acceleration is the applied load less the gradients of $W$ and $r P$, multiplied on the right by $H^(-1)$. The mass matrix is positive definite since a nonzero linear function cannot vanish on an open tetrahedron.
#lead[Geometric scope.][Adding elements changes the moments and the positions of the material boundaries. It does not increase the number of velocity modes. Independent slip and changes in interface topology remain outside this calculation.]

#let aruns = json("../records/free_result/affine.json").runs
#let slice(name, skew) = block(width: 205pt, height: 115pt, [
  #let f = aruns.at(if skew {1} else {0}).knots.last().at(0)
  #let point(x,z) = ((101+49*(f.at(0)*x+f.at(2)*z)/281474976710656)*1pt,
                       (50-49*(f.at(6)*x+f.at(8)*z)/281474976710656)*1pt)
  #let fillpoly(c,..ps) = place(top+left, polygon(..ps.pos().map(p=>point(..p)), fill:c, stroke:.45pt+ink))
  #let g=rgb("#d2e7df")
  #let w=rgb("#75b7cc")
  #let s=rgb("#d9805c")
  #if skew {
    fillpoly(g,(-1,0),(0,0),(1,1),(-1,1))
    fillpoly(w,(-1,0),(0,0),(0,-1),(-1,-1))
    fillpoly(s,(0,0),(0,-1),(1,-1),(1,1))
  } else {
    fillpoly(g,(-1,0),(1,0),(1,1),(-1,1))
    fillpoly(w,(-1,0),(1,0),(1,-1),(-1,-1))
    fillpoly(s,(-.5,-.5),(.5,-.5),(.5,.5),(-.5,.5))
  }
  #place(top+left,dx:52pt,dy:1pt,rect(width:98pt,height:98pt,stroke:(paint:grey,dash:"dashed",thickness:.5pt)))
  #place(top+left,dy:103pt,block(width:204pt,align(center,mini(name))))
])
#align(center, grid(columns:(205pt,205pt),slice([Centred solid],false),slice([Oblique interfaces],true)))
#caption[Figure 18.][Projection of the material slice $X_2=0$ at $T=1/8$ in the first two records. Dashed lines show the reference cube. Gas, liquid and solid appear in green, blue and rust.]

#sc(114, [Continuous-time enclosures from cubic data])
#set text(size:12.6pt)
#set par(leading:10.4pt,spacing:11pt)
Start at the identity with
$ V_0=mat(-1/2,-1/2,1/4;1/2,-1/4,-1/8;-1/8,1/8,-1/4). $
The inlet observes $-V_(11)$ with wind $3/2$, giving initial closing speed one and shock Mach number two. Four unit ports observe $V_(11),V_(12),V_(22),V_(33)$. Their losses are the squared observations multiplied by one plus one eighth of the positive part of total cumulative heat. The corresponding drag feeds back into momentum.

== From stored knots to a derivative bound
Classical fourth-order Runge–Kutta steps generate candidate states. Save both state and slope at each knot in units of $2^(-48)$. Use the unique cubic Hermite interpolant matching the saved data. On a slab of duration $h$ its four Bernstein controls are
$ y_0, quad y_0 + h d_0 /3, quad y_1 - h d_1 /3, quad y_1. $
The control hull and the tube padding give exact rational input to the corner test. For each component of the continuous residual $D=dot(Y)-f_r (Y)$, use the larger endpoint magnitude plus
$ h^2/8 sup |D''|, quad D''=Y'''-(f_r (Y))''. $
The factor follows by bounding the error of linear interpolation. Interval differentiation encloses the second derivative on the entire slab. If a positive-part branch cannot be certified, direct interval evaluation on 128 subintervals avoids differentiating at a kink.

== Bounding the field variation
Enclose the tube in a convex box and check positivity there separately. Propagate direction intervals $[-1,1]$ through the original field, using slopes in $[0,1]$ for positive parts. Take the maximum of the two matrix Frobenius bounds and all scalar bounds. This overestimates the induced norm and supplies $K_0$. Arb runs at 144-bit precision.
#tight[The interval implementation, geometry reduction and translation to the formal hypotheses are numerical work outside the Lean kernel. The stored certificate rounds upper bounds upward to multiples of $10^(-12)$.]

#sc(115, [Separating two close heat readings])
Consider a heat component whose rate $f_i$ is unchanged by the additional stress. Suppose $L_i$ bounds its Lipschitz constant on the tube. The trial and exact component start at zero. At a query time $t$ let $B$ bound the state error up to that time. The component error satisfies
$ |Q_i (t)-Y_i (t)| <= min(B, t(epsilon+L_i B)). $
#proof[The derivative of the difference is bounded in absolute value by the rate variation $L_i B$ and the trial residual $epsilon$. The added stress has zero book component. Use the mean value inequality with right derivatives and intersect the resulting interval with the common state bound.]

== The two nearest readings
For 64 steps, $T=1/8$ and $r=1/16384$ in the centred cube, the unmodified state has error at most $927808 times 10^(-12)$. The two closest readings differ by about $1.100 times 10^(-6)$. Their common intervals overlap. The rate estimate resolves them.
#table(columns:(1.1fr,1.3fr,1.2fr,1.3fr),align:(left,right,right,right),inset:5pt,
  [*Channel*],[*Trial value*],[$L_i$#h(3pt) *approx.*],[*Radius* #mini[× 10⁻¹²]],
  [Drag],[0.034127082],[1.27769],[153687],
  [Fluid],[0.030583189],[1.17674],[141979],
  [Solid],[0.007579492],[0.55030],[69328],
  [Slip],[0.007578392],[0.55030],[69328],
  [Inlet shock],[0.058361524],[2.60985],[308186],
)
#caption[Component bounds.][Centres and rates are displayed approximately. The order test uses the full dyadic centres and outward rate bounds. Radii are in units of the last column’s scale.]

#block(width:100%,height:88pt,[
  #let test = aruns.first()
  #let x(i) = 280 + (test.knots.last().at(0).at(i+18)/281474976710656 - .007579) * 1e8
  #for (idx,k) in (2,3).enumerate() {
    let a=x(k)
    let col=if k==2 {teal} else {rust}
    for (row,b) in (test.certificate.state_error.last(),test.certificate.heat_error.last().at(k)).enumerate() {
      let y=10+row*46+idx*18
      let r=b/10000
      place(top+left,dx:2pt,dy:(y - 6)*1pt,mini(if k==2 {[Solid]}else{[Slip]}))
      place(top+left,dx:46pt,dy:(y - 6)*1pt,mini(if row==0 {[Common]}else{[Rate]}))
      place(top+left,line(start:((a - r)*1pt,y*1pt),end:((a+r)*1pt,y*1pt),stroke:2pt+col))
      place(top+left,dx:(a - 3)*1pt,dy:(y - 3)*1pt,circle(radius:3pt,fill:col))
    }
  }
])
#caption[Figure 19.][The same horizontal scale in both rows, increasing to the right. Each bar extends one rigorous radius either side of its computed value.]

#lead[Strict order under the certified inputs.][Slip is smaller than solid, followed by fluid, drag and inlet shock. All ten comparisons follow from these four strict inequalities. The scalar companion proof checks the error lemma, the numerical implication and the overlap with the coarser estimate.]
#tight[#label[Lean companion] #h(4pt) #mono("heat_order.lean   /   rate_bound   /   standard_order   /   common_overlap")]
The five rates were specified before solving. Their ordering does not identify five unknown physical sources from a single temperature measurement.

#sc(116, [What the eight runs establish])
The table gives upper bounds for the state error relative to the original affine law. All runs use 64 steps up to $1/8$ and strength $1/16384$ unless indicated. Both geometries use the same force and heat laws.
#let ar(i,name) = {
  let z=aruns.at(i).certificate
  ([#name], [#z.state_error.last()], [#(calc.floor(z.tube_determinants.map(t=>t.first()).sorted().first()/1e6)/1e6)], [#(10-z.unresolved.last().len())])
}
#table(columns:(2.15fr,1.05fr,1fr,.7fr),align:(left,right,right,right),inset:5pt,
  [*Experiment*],[*Error* #mini[× 10⁻¹²]],[*J floor*],[*Pairs*],
  ..ar(6,[Cube, 16 steps, $r=1/1024$]),
  ..ar(7,[Cube, 32 steps, $r=1/4096$]),
  ..ar(0,[Cube, initial $M=2$]),
  ..ar(1,[Oblique interfaces]),
  ..ar(2,[Cube, $r=0$]),
  ..ar(3,[Wind 0.49, switching]),
  ..ar(4,[Zero wind]),
  ..ar(5,[$M=20$, $T=1/2048$]),
)
#caption[Eight computations.][The floor is rounded down over all padded slabs. The last column counts the strictly ordered pairs at the endpoint. Changing both the step and the strength is a sensitivity study. The high Mach experiment has a much shorter duration.]

== Three different diagnostics
For the centred cube at $M=2$, $r=1/16384$, the signed energy discrepancy of the trial in the original law lies in $[-132866,-132865] times 10^(-12)$. After including recoverable compression energy the discrepancy lies in $[0,1] times 10^(-12)$. Neither is the state error. Direct integration at zero strength gives a tighter state bound in this regular case.

The spatial velocity gradient is $V F^(-1)$. The spatial velocity field’s curl component along the third axis stays above 0.987 throughout this run. Compression enters through one boundary observation. The affine velocity field precludes an interior propagating shock.
#tight[#ref(26)[M. Kampschulte, B. Muha and S. Trifunović, #link("https://arxiv.org/abs/2304.11809")[Global weak solutions to a 3D/3D fluid-structure interaction problem including possible contacts] (2023). Their weak formulation admits pressure defects at contact. The present material test class has a different solution concept. Arbitrary initial-boundary data, independent phase motions and an error bound for the unrestricted field remain open here.]]

#let spatial = verified
#sc(117, [Testing a material continuum with finite spaces])
#set text(size:13pt)
#set par(leading:11.8pt,spacing:13pt)
A computation can pass every tested momentum equation and every energy check while missing work in another direction. What additional calculation can cover those directions? We first establish when a finite set of tests suffices in principle. We then bound what the tests omit in an actual run.

== Setting
Use the material law of Section 105 with added compression strength zero. The placement $X + u(q,X)$ has a twice continuously differentiable evaluation kernel linear in the Hilbert variable $q$. The mass form $M$ satisfies $M(w,w) >= c norm(w)^2$ with $c>0$. The state comprises displacement and velocity coordinates and seven accounts. Its norm takes the maximum of both Hilbert norms and all seven absolute values.

#lead[Theorem.][On any closed time interval carrying a regular solution, every sufficiently rich finite material space admits a unique Galerkin motion. States and time derivatives converge uniformly. Both motions balance energy with the same five separate loss terms.]

“Sufficiently rich” means containing a finite set of vectors depending on the solution, interval and tolerance. The result applies without separability or a prescribed basis. Section 118 gives a condition for existence on every finite interval. Section 123 replaces knowledge of the solution by tests on a proposed trajectory.

#tight[#table(columns:(1.03fr,1.8fr,.75fr),inset:5pt,
  [*Question*],[*Information required*],[*Sections*],
  [Can it continue?],[Geometry near volume loss],[118–119],
  [Do tests converge?],[A regular solution on the interval],[120–121],
  [Is this trial accurate?],[Its residual and local stability],[122–128],
)]

== What varies
Liquid, gas and solid labels can have different densities. Their positions come from one map. The inlet models shock work through a prescribed observation. It does not solve an interior shock transmission problem. The theorem concerns the chosen material dynamics, including their inertia.
#spatial("spatial_result", "galerkin_limit", "spatial_bound")

#sc(118, [Pressure alone and the size of low-volume regions])
Let $K$ be the reference body with volume measure $mu$. Write $J(q,X)$ for the volume ratio. The pressure coefficient $p>0$ controls
$ P(q) = integral_K p/J(q,X) dif mu(X) <= E_0 + T C_"in". $
The right side bounds stored energy on any existing portion of the interval. When $J$ is independent of position this immediately bounds $J$ below by $p mu(K)/(E_0+T C_"in")$ for a nonempty body.

#lead[Level condition.][For each $a$ in the closure of the admissible set with $J(a,X)=0$ at some label, assume that for some $d>0$ and arbitrarily small $r>0$,
$ mu {X in K : J(a,X) <= r} >= d r. $
Then every admissible initial position and every initial velocity give a unique forward motion on all finite intervals.]

#proof[Set $J_(star) = J(a,dot)$. For each $n$ build a bounded nonnegative integrable $g$ and $delta>0$ with
$ integral g dif mu >= n d, quad g (J_(star) + delta) <= 4. $
Start with zero. Given $g<=L$, select a qualifying $r<=min(delta,1/(L+1))$. Add $1/r$ on the sublevel set and replace $delta$ by $r$. Off the set the product can only decrease. On it the new product is at most $(L+1/r)2r<=4$. Thus overlapping levels cause no double counting in the bound. Uniform continuity near $a$ on the compact body gives $0<J(q,dot)<=J_(star)+delta$ on admissible nearby states. Consequently $P(q)>=p n d / 4$. Choose $n$ beyond the energy budget. This excludes the finite-time collapse of Section 25 for the original law.]
== Why the exponent matters
An isolated zero with $J$ proportional to the distance in three dimensions gives a sublevel volume of order $r^3$. Its reciprocal is locally integrable. The argument above gives no exclusion in that case.
#spatial("pressure_budget", "pile", "pressure_excludes", "level_path")

#sc(119, [A loss of volume confined to a face])
A simpler condition compares $J(q,P)$ with values on a positive-volume patch. For each point $P$ choose $D$ and $C>0$ independent of $q$ so that $J(q,X)<=C J(q,P)$ almost everywhere in $D$. The energy cost is at least $p mu(D)/(C J(q,P))$. At a limiting zero this forces a zero set of positive volume. The previous page allows thinner sets.

== A check on rectangular subdomains
Suppose a box in the body has positive lengths $l_0,l_1,l_2$ and $J(a,X)$ vanishes on its entire section $X_0=s$. Bounded first derivatives on that box give $J(a,X)<=L abs(X_0-s)$ for some $L>0$. The sublevel volume is at least
$ l_1 l_2 r/L quad (0 < r <= L l_0), $
including when the section is a boundary face. Away from the section all three coordinates may enter the determinant. On a cube this proves the level condition for every kernel whose determinant depends only on the first coordinate.

#lead[Strict extension.][On $[-1,1]^3$ take the placement $(X_0+q X_0^2/2,X_1,X_2)$. Then $J=1+q X_0$. Admissible parameters are exactly $-1<q<1$. At $q=1$ only the face $X_0=-1$ has zero determinant. The patch condition fails, while Section 118 applies.]

At the limiting parameter the sublevel volume for $0<r<=2$ is exactly $4r$, a slab of thickness $r$ along the face. For $0<q<1$ the pressure term is
$ 4 p integral_(-1)^1 1/(1+q x) dif x = (4 p)/q ln ((1+q)/(1-q)). $
This gives a direct example of logarithmic divergence.

The scalar first coordinate is strictly increasing inside the admissible body. Global invertibility on all of space would be a stronger condition. For comparison, Healey and Krömer obtain positivity in a second-gradient variational model under different growth hypotheses.
#spatial("patch_zero_mass", "face_levels", "axial_path", "wedge_strict")
#tight[#ref(27)[T. J. Healey and S. Krömer, #link("https://www.numdam.org/item/COCV_2009__15_4_863_0/")[Injective weak solutions in second-gradient nonlinear elasticity], ESAIM COCV 15 (2009), 863–871.]]

#sc(120, [The finite momentum equations])
Let $V$ be any finite-dimensional subspace of the ambient real Hilbert space $H$ containing the prescribed initial position and velocity. The Galerkin equations require $q,v,a in V$, $q'=v$, $v'=a$ and
$ M(a,w) + W'(q)[w] = ⟨ F(v,z), w ⟩ quad (w in V). $
Here $W$ includes pressure and solid energy, $F$ includes the inlet and four loss forces, and $z$ follows the same seven scalar equations as before. The spatial integrations in this definition are exact.

== Coercivity in the test space
Let $P_V b$ solve $M(P_V b,w)=M(b,w)$ for every $w in V$. Restriction preserves the coercivity constant, so this defines a continuous linear map, equal to the identity on $V$. With $D=norm(M)/c$,
$ norm(P_V b) <= D norm(b), quad
  norm(P_V b-b) <= D norm(b-u) quad (u in V). $
For the second estimate test the coercivity inequality on $P_V b-b$. The term pairing it with $P_V b-u$ vanishes by mass orthogonality and symmetry. Cancel its norm when nonzero.

#lead[Equivalence.][The Galerkin acceleration is precisely $P_V$ applied to the full acceleration at the trial state. Conversely, solving this projected equation in the ambient space yields a Galerkin motion.]

For the converse, project velocity onto the orthogonal complement of $V$. Its derivative and initial value vanish. Apply the same argument to position. Uniqueness now follows from local Lipschitz continuity of the projected field. The formula for the projection serves the proof. A computation solves only the finite mass system.
In an orthonormal basis of $V$, the finite mass matrix has smallest eigenvalue at least $c$. Even when the unweighted observations become nearly dependent, this coercivity bound is unchanged. If the model uses extra inertia to secure it, removing that inertia is a separate limit.
#spatial("ritz_error", "curve_mem", "test_equations", "finite_unique")

#sc(121, [Uniform convergence of states and rates])
Fix a full motion $y$ on $[0,T]$. Compactness of its trajectory gives a neighbourhood inside the admissible set, a tube radius $R>0$ and a Lipschitz constant $K$ for the state field $f$. Write $f_V$ for the field that projects just the acceleration. The constant
$ L = max(1,D) K $
works for every $f_V$. Cover the compact acceleration image by balls of radius $r>0$. Keep their finitely many centres, together with the initial data. Every finite superspace then satisfies
$ norm(f_V (y(t))-f(y(t))) <= D r. $

#proof[Apply the tube argument with $y$ as a trial for the projected dynamics. Let $G$ solve $G'=L G+D$, $G(0)=0$. Put $C=max(1,G(T))$, $B=min(R,epsilon/(L+D+1))$ and $r=B/C$. The projected solution exists through $T$ and the state error is at most $r G(T)<=B$. Its derivative error is at most $L B+D r<=epsilon$. This includes the instantaneous rates of all five heats.]

== Energy is exact at every spatial resolution
The current Galerkin velocity itself is an allowed test. Hence the kinetic and stored energy rates cancel the same port work as in the full equation. Integrating gives the identical ledger with zero signed discrepancy and nonnegative losses. Spatial truncation alone can therefore be invisible to an energy monitor. Time integration adds a separate residual.
The finite spaces are ordered by inclusion. The statement controls every larger space once it contains the selected vectors. It gives no universal cutoff dimension or convergence rate for an arbitrary preassigned sequence.
#spatial("reduced_lip", "reduced_limit", "finite_ledger")
#tight[#ref(28)[M. D. Chekroun, A. Kröner and H. Liu, #link("https://arxiv.org/abs/1704.00427")[Galerkin approximations of nonlinear optimal control problems in Hilbert spaces] (2017). That work studies approximation for evolution and control. Here the finite set can depend on one material trajectory.]]

#sc(122, [What an untested direction can carry])
Fix a finite orthonormal family $(e_i)_(i in I)$. A blind direction $w$ is orthogonal to every member. For any observation vector $b$ the exact worst error on blind unit-ball tests is
$ d_I (b) = sqrt(norm(b)^2 - sum_(i in I) abs(⟨b,e_i⟩)^2). $
Indeed, only the orthogonal remainder pairs with $w$. Taking a normalized remainder proves optimality whenever that remainder is nonzero.

== A residual estimate from physical work
Let $U,G,D$ bound the missing norms of all displacement evaluations, all derivative evaluations and all port probes on their supports. These three bounds can differ. Take a proposed acceleration in the retained span and define
$ R(w) = M(a,w)+W'(q)[w]-⟨F(v,z),w⟩. $
The Hilbert inertia term vanishes on blind tests. For a unit blind test, componentwise absolute values and integration therefore give
$ abs(R(w)) <= U A + G B + D P =: tau. $
Here $A$ integrates the sum of absolute material acceleration components against mass. $B$ integrates the absolute entries of the pressure and solid Piola stresses against their respective measures. $P$ integrates absolute inlet traction and the four absolute loss amplitudes, including their gain.

#lead[Finite to full.][By orthogonality, the squared dual residual is at most $sum_(i in I) R(e_i)^2+tau^2$. The omitted bound covers every test direction simultaneously. No orthogonality of the actual mass matrix is used.]

This separates the accuracy of the finite equations from the quality of the observation space. A small first term alone gives no bound on the second.
For a port supported at a single point with a probe entirely in the span, the corresponding missing norm is zero. A distributed probe must meet the bound at each support point. Verifying only its quadrature nodes could miss a peak between nodes.
#spatial("sharp_missing", "unseen_ports", "test_tail", "projected_defect")

#sc(123, [Finite observations for a general kernel])
The set of observations is a finite union of continuous images of compact sets. Cover it by finitely many balls of radius $eta>0$. Adjoin any finite list of vectors that must be retained exactly. Use an orthonormal basis of the span of the centres and that list.

#proof[A blind test pairs to zero with each centre. Subtract a centre within distance $eta$ of the observation and use Cauchy–Schwarz. Thus $U,G,D<=eta$. If $A+B+P<=M_0$, taking $eta=tau/(1+abs(M_0))$ bounds the omitted residual by $tau$ for every trial satisfying this size estimate whose acceleration lies in the retained span.]

== From a recorded curve to a field error
Divide the full momentum residual by the coercivity constant. Take the maximum with the position and book residuals. Let $epsilon$ bound this maximum along a continuous trial with right derivatives. Assume a radius $r>0$ keeps its tube admissible and the field is $K$-Lipschitz there. For initial error $delta$ solve
$ b'=K b+epsilon, quad b(0)=delta. $
For zero initial error, $b(t)=epsilon ((exp(K t)-1)/K)$ if $K>0$ and $b(t)=epsilon t$ otherwise. If $b(T)<=r$, a unique full solution exists through $T$. Its distance from the trial at time $t$ is at most $b(t)$. A common evaluation bound $C$ gives $C b(t)$ for position, velocity and their label gradients. With global invertibility on admissible states, at each time one diffeomorphism transports all shared fronts and moves material points by at most that distance.

This test accepts a curve without an exact solution as input. It still requires valid bounds over entire supports and intervals.
#spatial("general_resolution", "uniform_test_tail", "spatial_bound")
#tight[#ref(29)[N. C. Nguyen, G. Rozza and A. T. Patera, #link("https://www.mit.edu/~cuongng/project/rbm6/")[Reduced basis approximation and a posteriori error estimation for the time-dependent viscous Burgers equation] (2009). The dual residual and stability factor have precedents in reduced basis analysis.]]

#sc(124, [An infinite family of observable deformations])
Let $(e_i)_(i>=0)$ be an orthonormal sequence. Write $q_i=⟨e_i,q⟩$. With $X,Y,Z$ the three label coordinates, take
$ Phi_q (X,Y,Z)=(a X,Y+s_q (X),Z), quad a=1+q_0, $
$ s_q (X)=sum_(i>=1) q_i X^i / i!. $
This introduces infinitely many transverse shapes. The sum and its first two derivatives converge locally uniformly by factorial majorization. The resulting vector-valued evaluation is an admissible kernel. The determinant is $a$. On any nonempty body admissibility implies $a>0$. Divide the first spatial coordinate by $a$, then subtract the profile evaluated there from the second coordinate. This gives a global twice continuously differentiable inverse.

== The observation space is genuinely infinite
The profile after removing its first term pairs with a vector $w$ to give a power series starting at degree two. If this scalar function vanishes on $[0,1]$, each coefficient vanishes. To isolate a coefficient, remove the lower terms and divide by the corresponding power of $X$. The factorial remainder tends to zero at the origin. Hence a finite-dimensional span of all evaluations would have to contain the entire orthonormal tail, a contradiction.

#lead[Uniform estimates.][Retain indices $0$ through $p$ with $p>=1$. On $abs(X)<=1$, displacement and gradient responses to unit blind tests have bounds
$ U=2/((p+1)!), quad G=2/(p!). $
In both sums each term after the first omitted one is at most half the preceding majorant.]

The series bounds apply in the ambient space even if the sequence is incomplete.
The pointwise tail estimate depends on the choice of profile. Replacing $X^i / i!$ by a different set of features changes both the observation bound and the constitutive response. Section 123 remains available for general kernels without a factorial expansion.
#spatial("series_smooth", "series_infinite", "shear_inverse", "shear_unseen")

#sc(125, [A nonzero tail and a controlled inverse])
For the unit vector $e_(p+1)$ at $X=1$ the displacement and gradient attain $1/((p+1)!)$ and $1/(p!)$. Thus either observation estimate on the preceding page is within a factor of two of its own optimum. This comparison concerns observation norms. The triangle inequality in Section 122 can be more conservative.

== A single mode loads infinitely many tests
With zero wind, release $q=e_(n+2)$ from rest. Assume the solid shear measure gives positive mass to $X!=0$. Initial pressure work on transverse shears vanishes. The shear slopes for degrees $n+2$ and $n+2+2m$ have the same sign off the central section. Their product is positive there, as is the elastic factor. For the initial acceleration $b$,
$ M(b,e_(n+2+2m)) < 0 quad (m=0,1,2,dots). $
This is a statement about force pairings. A nondiagonal inertia can mix the signs of the acceleration coordinates.

#lead[Full shear enclosure.][For arbitrary admissible initial data there is one forward solution on all finite intervals. Suppose the velocity probes lie in the retained span. Use $D=0$ in Section 122. If the trial stretch exceeds the tube radius and the residual and growth tests pass, the same solution lies in the resulting enclosure.]

On the unit cube the displacement and gradient observation norms are at most three. Thus $3 b(t)$ controls the corresponding pointwise errors. The explicit inverse identifies the two material fronts. An energy ceiling bounds compression independently of the spatial cutoff. A common material map still excludes independent motion on opposite sides of an interface.
For finite $p$, the momentum budget in the next experiment is therefore
$ sum_(i=0)^p R(e_i)^2 + (2 A / ((p+1)!) + 2 B / (p!))^2 <= c^2 epsilon^2. $
Both terms must be checked over the entire interpolation interval.
#spatial("shear_mode_witness", "shear_mode_release", "shear_enclosure")

#sc(126, [Computing the residual in a three-phase body])
#set text(size:12.6pt)
#set par(leading:10.4pt,spacing:11pt)
The reference cube is $[-1,1]^3$. The central unit cube is solid with density three. Elsewhere the liquid below $Y=0$ and the gas above it have densities two and one. Integrating in the transverse plane leaves linear mass density $6+3/2$ on $abs(X)<=1/2$ and $6$ outside. The total material mass is $27/2$. Add unit Hilbert inertia, hence $c=1$.

== A polynomial weak residual
Set $sigma=s'_q$, $I=a^2+2+sigma^2$. With pressure $1/8$ and unit rigidity, the stored energy is
$ W=a+1/a + integral_(-1/2)^(1/2) I (I/3-a^(2/3)) dif X. $
For a truncated profile, polynomial moments give every finite mass entry and stress test. Use unit point probes $e_0$ through $e_3$ with gain $1+max(0,Q)/8$ for total heat $Q$, and inlet probe $-e_0$. The four loss names label prescribed damping channels. The model does not resolve independent slip velocities. Use the inlet law of Section 113. Start at zero displacement and velocity coordinates $(-1/2,1/2,-1/4,1/8,0,dots)$.

The mixed inertia between compression and shear is zero. For shear indices $i,j>=1$ the matrix entry is $delta_(i j) + m_(i+j) / (i! j!)$, where $m_k$ integrates $X^k$ against line density. For instance $m_2=33/8$. The inlet wind is $1/2+(2/3)(M_0-1/M_0)$.

A fourth-order Runge–Kutta predictor supplies cubic Hermite knots and slopes, rounded to multiples of $2^(-48)$. For each smooth slab of length $h$ bound the residual by the larger endpoint magnitude plus $h^2 sup abs(R'')/8$ componentwise. A possible branch change triggers direct interval evaluation. The tail uses absolute stress, material acceleration and Section 124.

== Keeping the tube valid
Use radius $1/64$. On the solid, the derivative observation norm is at most $sum_(j>=0) 2^(-j)=2$. A unit perturbation has $abs(delta a)<=1$ and $abs(delta sigma)<=2$. Enclose stress variations with these full-space bounds, and port variations with positive-part slopes in $[0,1]$. The inverse mass norm is at most one. All these numerical checks use external interval arithmetic.

#sc(127, [Where spatial resolution stops helping])
#let sruns = json("../records/spatial_result/spatial.json").cases
#let srow(i) = {
  let c=sruns.at(i)
  ([#c.mach], [#c.degree], [#c.steps], [#c.temporal], [#c.spatial], [#c.state])
}
#table(columns:(1.05fr,.55fr,.55fr,1.55fr,1.9fr,1.65fr),align:right,inset:4.7pt,
  [*$M_0$*], [*$p$*], [*$n$*], [*Retained*], [*Omitted*], [*State*],
  ..srow(0), ..srow(1), ..srow(2), ..srow(3), ..srow(4), ..srow(5), ..srow(6), ..srow(7),
)
#caption[Table of enclosures.][The last three columns are in units of $10^(-12)$. They bound the retained residual, omitted weak residual and total state error over all times. $M_0$ is initial inlet shock Mach number. Duration is $1/32$ except at Mach 20, where it is $1/1024$.]

#block(width:100%,height:122pt,[
  #let xpos(t) = 78+30*(calc.log(t) - 1)
  #for j in range(1,12,step:2) {
    let a=78+(j - 1)*30
    place(top+left,line(start:(a*1pt,3pt),end:(a*1pt,96pt),stroke:.4pt+rule))
    place(top+left,dx:(a - 9)*1pt,dy:98pt,mini[$10^#(j - 12)$])
  }
  #for (i,c) in sruns.slice(0,5).enumerate() {
    let y=11+i*19
    let a=xpos(c.temporal)
    let b=xpos(c.spatial)
    place(top+left,dx:3pt,dy:(y - 6)*1pt,mini([#c.degree / #c.steps]))
    place(top+left,line(start:(a*1pt,y*1pt),end:(b*1pt,y*1pt),stroke:1pt+grey))
    place(top+left,dx:(a - 3.6)*1pt,dy:(y - 3.6)*1pt,circle(radius:3.6pt,fill:teal))
    place(top+left,dx:(b - 3)*1pt,dy:(y - 3)*1pt,square(size:6pt,fill:rust))
  }
])
#caption[Figure 20.][Degree / steps at Mach 2. Green circles show retained residuals, orange squares the omitted bound. Smaller is to the left. The axis shows actual magnitudes.]

#lead[Change one resolution at a time.][At degree 12, increasing the step count from 8 to 32 reduces the retained residual by a factor of 63.7. The omitted term then dominates. At 32 steps, lifting the degree to 15 cuts the total state bound from $2.469 times 10^(-9)$ to $8.9 times 10^(-11)$.]

At Mach 1 the sum of the heat component lower bounds on the first slab is slightly negative. The direct interval check there gives a wider enclosure. This does not establish an actual switch. These eight checks do not establish Mach-uniform accuracy.

#sc(128, [A small imbalance can hide a field error])
Compare degrees 6 and 15 at Mach 2. Both trajectories start from the same full initial data. The signed discrepancy of the degree-six trial at the final time belongs to $[0,1] times 10^(-12)$. Its seventh transverse velocity coefficient is identically zero.

#lead[A lower bound.][In the degree-fifteen trial the seventh transverse velocity coefficient is $244726385/2^48$. Subtract its full-state radius of $89 times 10^(-12)$. The degree-six state error exceeds $8.69 times 10^(-7)$.]

At $X=-1$ the two computed transverse velocity gradients with respect to the first label differ by more than $1170 times 10^(-12)$. The fine gradient costs at most $267 times 10^(-12)$ in error. The coarse gradient error exceeds $903 times 10^(-12)$. Energy and gradient are distinct nondimensional diagnostics. The inference compares one trial against an enclosure for the same initial value problem. It uses no supplied reference solution.

== A moving water surface and five heats
At $Z=3/4$ take three interface labels with $X=-3/4,0,3/4$. The sum of the two outside heights minus twice the middle height is below $-0.0043519$. Their first coordinates remain equally spaced. The interface extends along $Z$ with height independent of $Z$. The section is curved, so the surface cannot be planar. The spatial vorticity component $s'_v/a$ stays positive throughout this run.

#let fine = sruns.at(4)
#table(columns:(1.1fr,1.7fr,1.1fr),align:(left,right,right),inset:4pt,
  [*Channel*], [*Centre* #mini[× 2⁻⁴⁸]], [*Radius* #mini[× 10⁻¹²]],
  ..("Drag","Fluid","Solid","Slip","Inlet shock").enumerate().map(pair => {
    let i=pair.at(0)
    ([#pair.at(1)],[#fine.heats.at(i)],[#fine.heat_errors.at(i)])
  }).flatten()
)
#tight[The common state radius gives $"slip"<"solid"<"fluid"<"drag"<"shock"$. The tighter radii use Section 115. Lean checks the implications from the enclosed state and specified readings. Python evaluates the interval hypotheses, and exact rational tests link the readings to the archive. The model prescribes these channels. Inferring them separately from one measured total requires additional observations.]
#spatial("coarse_floor", "bent_interface", "five_readings")
