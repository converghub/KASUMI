#import "style.typ": *
#show: paper.with(
  id: "WP 47",
  title: "Validating a coupled flow with moving jumps and a heat budget",
  short: "Local existence and full field errors",
  date: "31 December 2026",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let tbl(cols,..xs) = tight(text(size:10.6pt,table(columns:cols,inset:(x:5pt,y:6pt),..xs)))
#let refs(..xs) = text(fill:teal, size:9pt, "["+xs.pos().map(str).join(", ")+"]")
#let verified(..xs) = block(above:10pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(xs.pos().join("  /  "))
])
#let bar(y,x1,x2,color) = place(top+left,dx:x1,dy:y,rect(width:x2 - x1,height:7pt,fill:color,stroke:none))
#let tag(x,y,s,ink:grey) = place(top+left,dx:x,dy:y,text(size:10.5pt,fill:ink,s))
#set text(size:13.1pt)
#set par(leading:11.5pt,spacing:12pt)
#show math.equation: set text(size:12.25pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)

#label[Abstract] \
We give sufficient conditions for a computed field to enclose a solution of a three-dimensional gas, liquid and solid balance system. The same solution satisfies the constituent equations, weighted jump laws and a heat identity. We obtain pointwise bounds off uncertain fronts and integral bounds through them. A second calculation accounts for the heat imbalance of the numerical field even when its forces violate action and reaction. We formalize the results in Lean 4. The hypotheses require analytic estimates throughout a parameter ball. An exact reference trajectory is unnecessary.

= 1#h(.65em)What must a solver supply?

A small heat imbalance can conceal large errors of opposite signs. WP 46 also gives examples where *every* equation has a small residual and the field error remains large. This paper identifies additional information sufficient for a positive conclusion.

#tbl((1.25fr,1.65fr,1.6fr),
 [Question],[Evidence about the reconstruction],[Conclusion],
 [Does a solution exist?],[Iterated update, drift and control of every row],[A root in a closed ball],
 [Is it unique?],[Converse on a larger ball, coverage of the class if claimed],[Uniqueness within the verified class],
 [Where is a jump?],[Graph displacements and branch gains],[A spatial error bound including displaced jumps],
 [Which heat term changed?],[Common coordinates, trace errors and stage readings],[Eight signed intervals and a balance check])

#lead[Scope.][There is no fixed Mach cutoff. The verified radii and stability constants may depend on the Mach number, the material laws and the particular flow. Establishing those constants for a new problem is substantive work.]

#sc(2,"A contracting block and a return condition")

Let $T:B arrow.r B$ be an update on a complete metric space, $a$ a computed parameter and $B_u$ the closed ball of radius $u$ at $a$. Write $F=T^n$ for $n≥1$ consecutive updates. Assume $0≤r≤s$, $0≤q<1$ and
$ d(F x,F y) ≤ q d(x,y) quad (x,y in B_s), quad d(F a,a) ≤ (1-q)r. $

#slot[Return condition.][Suppose $n=1$, or $T(B_r) subset.eq B_s$, or $T$ is continuous on $B_r$ and $T a in B_s$.]

#lead[Theorem 1.][There is a fixed point $x_*$ of $T$ in $B_r$. It is the only one in $B_s$. For every $y in B_s$,
$ (1-q)d(y,x_*) ≤ d(F y,y), quad d(F^k y,x_*) ≤ q^k d(y,x_*). $]

#proof[The drift estimate makes every $B_u$ with $r≤u≤s$ invariant under $F$. Iteration from $a$ converges to a fixed point of $F$ in $B_r$, unique in $B_s$. Since $F T = T F$, the image $T x_*$ also solves the block equation. The second return test places that image in $B_s$ directly. In the third test use $T F^k a = F^k T a$, continuity at $x_*$ and convergence from both initial points. The two displayed estimates follow by the triangle inequality and iteration.]

#slot[Why the test matters.][Set $T(x)=1$ on $[-1/2,1/2]$ and zero elsewhere. Its second iterate is zero on the entire indicated interval, with zero drift at the origin. Yet $T$ has no fixed point. The trial center returns after two updates and solves no one-step equation.]

#block(height:62pt,width:100%,inset:8pt,fill:rgb("#f3f6f6"))[
  #tag(3pt,4pt,[One update],ink:rust)
  #tag(110pt,4pt,[$0 arrow.r 1$])
  #tag(211pt,4pt,[Leaves the interval])
  #tag(3pt,24pt,[Two updates],ink:teal)
  #tag(110pt,24pt,[$0 arrow.r 1 arrow.r 0$])
  #tag(211pt,24pt,[Zero block defect, still a cycle])
]

A zero block gain guarantees an exact answer after $n$ updates from every point of the outer ball. A positive gain gives a geometric error estimate. It gives no general finite termination theorem.

#verified("return_fixed","block_solution","after_blocks","finite_solve","no_return")

#sc(3,"How to verify the block estimates")

For finitely many complete metric components use the maximum metric. At each stage $k$ choose a center $z_k$, with $z_0=a$, and a component box of widths $w_k$. A nonnegative matrix $L_k$ bounds changes of each output by a weighted sum of input distances throughout that box. Denote the componentwise distances between $T z_k$ and $z_(k+1)$ by $b_k$.

#slot[Three recursions.][Start with $w_0 ≥ s bold(1)$, $g_0 ≥ bold(1)$, $e_0 ≥ 0$. Check the following componentwise inequalities for $0≤k<n$.]
$ w_(k+1) ≥ b_k + L_k w_k, quad
  g_(k+1) ≥ L_k g_k, quad
  e_(k+1) ≥ b_k + L_k e_k. $

The first keeps the iterates in the boxes, the second transports sensitivity and the third bounds the accumulated drift along the center path. Induction gives the block estimates when $g_n ≤ q bold(1)$ and $e_n + d(z_n,a) ≤ (1-q) r bold(1)$, with distances taken componentwise. The return test is still required.

#slot[Example.][Take $T(x,y)=(2y+1,x/8)$, $a=(0,0)$, $n=2$, $r=4/3$ and $s=2$. One update doubles a perturbation in $y$. It even sends $(0,4/3)$ outside the larger ball. Yet $T a=(1,0)$, the map is continuous and $T^2(x,y)=(x/4+1,y/4+1/8)$. The gain is $1/4$ and the fixed point $(4/3,1/6)$ attains the inner radius.]

#slot[Derivative test.][In a Banach space put $T x=x-A G(x)$ with $A$ bounded linear. A sufficient one-step test is]
$ norm(I-A G'(a)) + norm(A) sup_(x in B_s) norm(G'(a)-G'(x)) ≤ q, $
$ norm(A G(a)) ≤ (1-q)r. $
The proof uses derivatives within the convex ball. To infer $G(x_*)=0$ from a fixed point require $A G(z)=0 arrow.r G(z)=0$ on the relevant range, or verify the row estimates of Section 5.

#verified("stage_certificate","individual","return_example","newton_block","newton_root")

#sc(4,"The equations being tested")

Space-time is $RR times RR^3$. A finite collection of cells covers the specified zone uniquely almost everywhere. A measured space of oriented sheets records points, adjacent cells, normals and speeds. A variation formula integrates derivatives over the cells and adds the corresponding jumps. It is a geometric hypothesis on the partition. Each constituent has a phase label in every cell.

#tbl((1.3fr, .48fr, 2.65fr),
 [Bulk law],[Rows],[Residual before testing],
 [Mass],[1],[Divergence of the mass current],
 [Momentum],[3],[Flux divergence less net force],
 [Total energy],[1],[Flux divergence less energy input],
 [Piola],[3],[Column divergence],
 [Deformation],[9],[Transport of the mass-weighted deformation gradient])

In addition to these 17 rows per constituent, retain failures of nonnegative viscous power, pair dissipation, opposite reaction forces and zero total energy input. Inequalities use the negative part $min(g,0)$ for a required $g≥0$. A zero of this row certifies the inequality.

#slot[Sheet laws.][A through mode compares both traces. A wave mode tests normal mass transport and its sign, momentum, energy, conduction, the caloric relation and its order conditions. A material sheet checks normal motion, friction, traction and total energy including work. Each constituent can have a different mode on one sheet. The row index can be infinite, for instance when testing a caloric function at every ordered pair of entropy values.]

#slot[Domain conditions.][The geometry, coverage, regularity of currents, positivity of densities and admissibility of the trace arguments must hold on the specified domains. Some conditions are strict. Replacing them by a zero penalty for nonnegativity would admit vacuum.]

#verified("bulk_iff","wave_iff","material_iff","face_iff","site_iff","solution_iff")

#sc(5,"From an update to a solution of the balances")

At a parameter $z$, reconstruct the flow $P(z)$ and choose full-measure evaluation sites in each cell and on the sheets. Write $R(z)$ for all the rows of Section 4 there, extended by zero off those sites, and any extra scalar equations $J(z)$ for initial data, boundary values, material laws or measurements. Indices of sites and additional equations can be continuous.

#lead[Theorem 2.][Assume Theorem 1. On $B_r$ require the domain conditions and for every row $i$ a real coefficient $K_i$ with
$ abs(R_i (z)) ≤ K_i d(T z,z) quad (z in B_r). $
Then $P(x_*)$ solves the balances and $J(x_*)=0$. For uniqueness of the parameter in $B_s$, require there that almost-everywhere satisfaction implies vanishing on the selected sites, and $R(z)=0$ implies $T z=z$.]

#proof[The construction of $x_*$ precedes the use of the row bounds. At this point the right side vanishes. Full measure transfers all the site equations, with a common exceptional set, to the definition of solution. For the converse, visibility on the sites and the update condition make every candidate a fixed point. Apply Theorem 1.]

For a continuous residual on a cell contained in the closure of its interior, zero almost everywhere implies zero everywhere on that cell. A support condition gives the analogous transfer for a general measure. An isolated evaluation site with zero measure may lack this property.

#slot[Quantifiers.][For uniqueness of the flow in a prescribed physical class, one must also show that every solution of that class has an outer-ball representation and that the inner-ball solutions belong to the class. A finite set of parameter values cannot certify a bound over a continuum without an extension argument. The three-dimensional initial and boundary conditions enter through the reconstruction and $J$.]

#verified("detect_support","detect_cell","fixed_sites","enclose","wellposed_ball","unparametrized")

#sc(6,"Keeping a deforming solid in the physical cell")

A matrix field satisfying transport need not have been obtained by differentiating a placement. Include the placement $chi(t,A)$ in the unknowns, on an open nonempty label set. For a solid constituent on a chosen cell add the three families of scalar equations
$ chi(t_0,A)=chi_0 (A), quad
 partial_t chi(t,A)=v(t,chi(t,A)), $
$ nabla_A chi(t,A)=F(t,chi(t,A)). $
These test initial placement, the three velocity components and the nine entries of the spatial derivative. Both $v$ and $F$ are read from the same reconstructed solution.

#slot[Location.][Require the trajectory to stay in the zone, in the closure of its interior and in a unique cell of the solid. The cell must contain a relative neighborhood of each trajectory point within the zone. This permits a time endpoint. It excludes verifying a motion on a smooth extension outside the computational domain. Each point must also belong to the chosen evaluation sites.]

#lead[Theorem 3.][Apply Theorem 2 with the extra equations. On the inner ball assume the placement is locally $C^2$, the velocity $C^1$ and the density differentiable at the required points. At the certified root, positive initial $det F$ remains positive and]
$ rho(t_1,chi(t_1,A)) det F(t_1,chi(t_1,A))
  = rho(t_0,chi_0 (A)) det F(t_0,chi_0 (A)). $

#proof[The bulk mass row gives the continuity equation by differentiating the time and spatial slices. Differentiating the trajectory equation in the labels identifies the evolution of the determinant. Its scalar rate is the velocity divergence along the trajectory times the determinant. The product rule and continuity then give a constant.]

For a measurable subset of labels with injective initial placement and integrable initial mass, spatial Lipschitz control on the velocity preserves injectivity. Change of variables gives the same mass on the deformed parcel. This argument treats a smooth patch throughout its time interval. Crossing into a different cell needs a continuation argument.

#verified("continuity_row","moves","realize","positive_and_conserved","parcel","solid_exists")

#sc(7,"The heat of a field that fails the equations")

Let $phi$ be a compactly supported $C^1$ test with support in the zone. Denote tested thermal storage by $G$, spatial outflow by $O$ and reversible work by $P$. These are weak actions. In particular $G$ pairs the thermal density with $-partial_t phi$. Write $H$ for the vector of five dissipative contributions.

#tbl((1.2fr, 2.5fr),
 [Term],[Definition in the model],
 [Shock],[Incoming relative mass flux times downstream thermal energy above isentropic compression],
 [Drag],[Power lost to relative motion of constituents],
 [Fluid and solid],[Dissipative stress power, accumulated separately by the two labels],
 [Slip],[Interface friction coefficient times squared velocity jump])

The readings $d_s,d_t,d_f$ enter as three successive approximations to $G$. Define the signed eight-vector
$ Y(d) = (H, d_s-G, d_t-d_s, d_f-d_t). $
On a solution $sum_i Y_i (d)=d_f+O-P$. With $phi≥0$ the first five entries are nonnegative. The three differences may have either sign. Identifying them with spatial discretization, time stepping and stopping requires readings of the same quantity at the respective stages.

#lead[Theorem 4.][On a reconstruction satisfying the domain and integrability conditions, let $R$ be its full array of bulk and sheet residuals. There is a tested linear functional $D$ at that fixed state such that
$ sum_i Y_i (d) + D(R) = d_f + O - P. $]

The weights of $D$ depend on the reconstructed state. An exact identity holds even with nonzero conservation rows, net energy input and unmatched forces. This separates the closure defect from the measured stage differences. Treating both as independent losses of the same energy would double count the discrepancy.

#verified("body_projection","face_projection","imbalance_exact","projected_ledger")

#sc(8,"Projection weights and shared uncertainties")

In the bulk each constituent contributes its energy row minus mechanical work terms from momentum, mass, deformation and Piola residuals. For forces $R_(i j)$ on constituent $i$ from $j$, velocities $v_i$ and inputs $b_i$, add
$ sum_i b_i - 1/2 sum_(i,j) v_i dot (R_(i j) + R_(j i)). $
Indeed, expanding pairwise drag work and relabeling the second double sum gives the displayed force correction. It vanishes for opposite forces.

On a wave the extra term is downstream thermal energy times the mass jump, plus the normal heat-flux jump. On a through sheet expand the thermal flux in density, velocity, energy and conduction differences. On a material sheet use total energy, all three normal speeds, traction and force balance. In all cases the remainder is the thermal jump less compression, shock and slip. Integrating these identities gives Theorem 4.

#slot[Shared inputs.][Let $w$ denote the finite projection weights at a point. Each uncertain row is a linear combination of independent readings $u$ with $abs(u_j-c_j)≤epsilon_j$. If $R=A u$, even with infinitely many indices but finitely supported rows, the precise worst absolute deviation about $z$ is]
$ abs(⟨A^top w,c⟩-z)+sum_j abs((A^top w)_j) epsilon_j. $

#proof[Pull the weights back by linearity. Choose each endpoint according to the sign of its coefficient. Applying the triangle inequality before pulling back gives a radius at least as large.]

For instance the defects $R_(i j)+R_(j i)$ and $R_(j i)+R_(i j)$ agree identically. Sorting the pair before summing weights is exact. With $v_i=-v_j$ the two contributions cancel. The independent-row result extends to signed test functions under integrability, with the absolute test in the radius. Its maximizing array need not be a residual of any flow.

#verified("pair_correction","estimate_range","shared_iff","narrower","sorted_projection","opposing")

#sc(9,"Tracking jumps through intersecting graphs")

A finite binary partition represents each branch by a cell label. At an internal node a $C^1$ graph splits the current region along one coordinate. The axis can change at the next split. To compare parameters, match the tree, branch labels and axis at each node. Only the numerical side of each split determines the footprint on which the children need estimates.

Let $W$ be a measurable observation window. At node $j$, let $A_j$ cover the transverse projection of its numerical region. Suppose $h_j$ bounds the absolute height change over $A_j$ throughout the ball. Set
$ D = min(abs(W), sum_j integral_(A_j) h_j (y) dif y). $

#lead[Theorem 5.][The set where the two traversals give different cell labels has outer volume at most $D$. Off the union of the uncertainty regions the labels agree. The two sets can have different volumes.]

#proof[Follow both decisions up to the first different branch. Its transverse coordinates are in the numerical footprint. By slicing along the chosen axis, the length between the graphs is exactly the absolute difference of their heights. Integration bounds the volume of this event by the corresponding summand. A union bound over nodes and the volume of the window give the claim.]

#slot[Why count only the actual change?][For a flat interface known within $delta$ on either side, the uncertainty strip has thickness $2 delta$. A single admissible displacement from the center changes labels over thickness at most $delta$. The factor one is sharp for a uniform translation.]

#block(height:60pt,width:100%)[
  #tag(3pt,4pt,[Possible disagreement],ink:teal)
  #tag(3pt,24pt,[One shift to the right],ink:rust)
  #bar(4pt,169pt,389pt,teal)
  #bar(24pt,279pt,389pt,rust)
  #place(top+left,dx:279pt,dy:0pt,line(angle:90deg,length:36pt,stroke:.9pt+ink))
  #tag(156pt,42pt,[$-delta$]) #tag(266pt,42pt,[Center]) #tag(381pt,42pt,[$+delta$])
]

A three-dimensional estimate at a chosen time uses a separate classification and error hypothesis on that slice. All cuts must then be spatial. An exceptional time slice can have zero four-dimensional volume, so a space-time bound alone would not imply the endpoint result.

#verified("change_volume","first_change","measure_le","slice_le","field_bound","instant","sharp")

#sc(10,"A norm for the reconstructed state")

At a point in its actual cell, the state contains the following values for each constituent, compared using the largest absolute component difference in scaled units.

#tbl((1fr,2.6fr),
 [Group],[Coordinates],
 [Fluid],[Density, velocity, specific thermal energy, pressure, heat flux],
 [Material],[Deformation gradient, stored energy at that gradient, dissipative and total stress],
 [Coupling],[Energy input, entropy label and all pair forces])

Assume the active branch of each reconstruction and its extension at the center differ by at most $L d(x,a)$ for all parameters $x in B_r$. On the numerical field let $J$ bound the spread from each actual branch to any other extension. With $epsilon=L r$, the pointwise error is at most $epsilon$ for matching labels and $epsilon+J$ in general.

#lead[Theorem 6.][For a finite window and measurable state difference $E$, every positive integer $p$ gives a genuine $L^p$ estimate
$ norm(E)_(L^p (W)) ≤ (epsilon^p abs(W) + ((epsilon+J)^p-epsilon^p) D)^(1/p). $]

#proof[Apply Theorem 5 to cover the change set by a measurable set of the same outer volume. Integrate the bound with the larger value only on this cover. Measurability and finiteness give membership in $L^p$ and justify the root. A step of size $J$ translated by $delta$ in a strip, with an additive error $epsilon$ of the same sign there, realizes equality in the scalar estimate.]

For example, on a unit volume take $epsilon=0.01$, $J=1$ and $D=0.02$. The first moment is at most $0.03$ and the second at most $0.0205$. The latter gives a root-mean-square error below $0.144$. The pointwise bound off the uncertainty region remains $0.01$.

The norm omits discrete labels, derivatives and singular sheet measures. The next section controls tested heat on sheets separately.

#verified("moment_le","assemble_error","state_measurable","lp_from_moment","lp")

#sc(11,"From primitive errors to tested heating")

A displacement can change a wave density, a normal and the area element at once. A bulk $L^p$ bound leaves the traces undetermined. For each parameter in the inner ball, pull its cell and sheet integrals and those of the center back to common sample measures. Require the change-of-variables identities for the specified measures and the integrability of the tested quantities and charges.

#slot[Propagation rule.][For center values $a,b$ and absolute errors at most $u,v$, bound the product error by]
$ abs(a) v + abs(b) u + u v. $
Use this rule also for the Jacobian and test weight. Omitting the mixed term fails already at $a=b=0$. A sum of absolute bounds survives integration against a positive measure.

#tbl((1.2fr, 2.65fr),
 [Quantity],[Inputs in addition to coordinates and weights],
 [Drag],[Pair forces and velocities],
 [Viscous power],[Stress, velocity gradient, phase indicator],
 [Thermal current],[Density, thermal energy, velocity, heat flux],
 [Compression],[Pressure, velocity gradient, normal flux and caloric information],
 [Shock and slip],[Wave and friction laws, two traces, normal and speed])

A separate construction handles a moving graph. It transforms the two half-spaces by offsets and controls the surface density, unit normal and normal speed from graph data. It still requires bounds on the transported primitives and the test functions. These are independent analytic inputs.

#slot[What is computed?][The integrated radii depend on the center, its sample maps, the prescribed measures and the error budgets. The evaluated integrals contain no unknown solution. Enclosing an integral by floating-point quadrature requires a further quadrature and rounding estimate. The exact integrals in the theorem do not supply one automatically.]

#verified("mul","chart_gap","local_body","local_sheet","integrated","moving_certificate")

#sc(12,"Using the sum to tighten all eight intervals")

Set $X=(H_1,…,H_5,-G)$ and $N=O-P$. On a solution $sum_i X_i=N$. Section 11 supplies intervals $[l_i,u_i]$ for $X_i$ and $[A,B]$ for $N$. With a nonnegative test, intersect each of the first five intervals with the nonnegative half-line.

#lead[Theorem 7.][For ordered intervals the relaxation is feasible precisely when $sum_i l_i≤B$ and $A≤sum_i u_i$. Its $i$th coordinate has exact endpoints]
$ max(l_i,A-sum_(j≠i) u_j), quad min(u_i,B-sum_(j≠i) l_j). $

#proof[For a fixed value of coordinate $i$ the attainable sum of the other coordinates fills the interval between their endpoint sums. Intersect this interval, translated by the fixed coordinate, with the total constraint. This gives the two inequalities above, including attainment.]

The last three entries of $Y$ are $d_s+X_6$, $d_t-d_s$ and $d_f-d_t$. Include an independent interval for each reading, with nonnegative half-width. Each component extremum is attained in the relaxed problem. Thus simultaneous componentwise radii are possible precisely when each is at least half its interval width. Different endpoints may require different feasible vectors. Even the center of the resulting box need not be a realizable ledger.

#slot[Example.][Suppose one heating term is in $[0,8]$, the sum of independent intervals for the other five coordinates gives $[5,7]$, and $N in [10,11]$. The first range shrinks to $[3,6]$. Its best unconstrained center is $4.5$ and radius $1.5$.]

#block(height:58pt,width:100%)[
  #tag(3pt,4pt,[From the component alone])
  #tag(3pt,24pt,[After the sum constraint],ink:teal)
  #bar(4pt,168pt,408pt,rule)
  #bar(24pt,258pt,348pt,teal)
  #for k in (0,3,6,8) {tag(165pt + 30pt * k,40pt,str(k))}
]

The absolute imbalance of the numerical field is at most the radius for $N$ plus the six component radii. A larger measured imbalance refutes at least one premise. Passing this scalar check alone establishes neither the component equations nor the error estimates.

#verified("feasible_iff","projection_iff","ends","minimax","optimized","nominal_reading")

#sc(13,"What the combined theorem certifies")

#lead[Theorem 8.][Under the block and row conditions and the uniform hypotheses of Sections 9 to 12, a single enclosed parameter satisfies the exact equations, the heat and error intervals and the field estimates. For the norm version assume a finite measurable window containing the support of the nonnegative, nonzero test, and measurable reconstructed states on the inner ball.]

#proof[Choose the point of Theorem 2 once. Evaluate the geometric estimates and the heat budgets at that point. The weak equations follow by testing each constituent with the cellwise masks of WP 42. Homogeneous aggregate transport requires the additional jump compatibility. Apply Theorem 4 at the center. The norm conclusion uses positivity of the test somewhere to ensure that the observation window has positive volume.]

#verified("report","validate","validate_lp")

== Relation to previous work

Newton-type validation has already been formalized in Lean #refs(1). A posteriori existence and field bounds for smooth incompressible evolution are treated in #refs(2). Estimates for hyperbolic systems and the use of shifts for scalar shocks are studied in #refs(3,4). Here motion of each graph is an input to the error estimate. Proving motion from constitutive data can itself be a hard existence problem, as illustrated by compressible flow coupled to a shell #refs(5).

The present result organizes the verification obligations of a particular balance formulation. A calculation on a finite grid still needs a reconstruction and a proof of control over the remaining degrees of freedom. A global existence or uniqueness theorem for arbitrary interacting fronts, loss of regularity, collisions or topology changes would need additional arguments. No priority claim is made.

== Reproduction

Run #mono[python3 -B verify_example.py validation] from #mono[research/]. The five new sources contain 254 named results. The clean build includes the previously checked dependencies. See #mono[records/validation/] for the index, digest and kernel receipt.

#sc(14,"Implementation map and references")

#tbl((1.25fr, .46fr, 2.3fr),
 [Lean source],[New],[Role in the proof],
 [#mono[balance_rows.lean]],[17],[Exact site representation of bulk and transmission laws],
 [#mono[heat_rows.lean]],[36],[Thermal work of bulk and sheet residuals, signed test bounds],
 [#mono[moving_error.lean]],[49],[Graph alignment, finite trees, slice errors and sharp displacement cost],
 [#mono[heat_error.lean]],[83],[Primitive errors, change of variables and optimal intervals under the sum constraint],
 [#mono[validation.lean]],[69],[Existence, uniqueness, material parcels, shared inputs and the joint conclusions])

#slot[Audit.][The five files share a dependency graph. Replaying its entry point rebuilds 72 local modules with Lean 4.19.0. The kernel checks generated declarations as well as named theorems. Their respective counts and the exact mathlib revision are recorded with the source digest. The dependency audit reports propositional extensionality, classical choice and quotient soundness.]

#slot[Reading the code.][Begin with #mono[validate_lp] and #mono[validate]. Inspect #mono[Bounds] and #mono[Consistent] to find the two directions of the residual test. For a material patch see #mono[attach], #mono[Occupied] and #mono[solid_exists]. For a calculation with uncertain readings see #mono[Heat.Strip] and #mono[Heat.optimized].]

== References
#tight[
#set text(size:10.7pt)
#set par(leading:5pt,spacing:6pt)
#ref(1)[F. Wang, K. Mischaikow and M. Gameiro. #link("https://arxiv.org/abs/2610.02335")[A Lean 4 Framework for the Radii Polynomial Method]. arXiv 2610.02335.]
#ref(2)[C. Morosi and L. Pizzocchero. #link("https://arxiv.org/abs/1104.3832")[On approximate solutions of the incompressible Euler and Navier–Stokes equations]. arXiv 1104.3832.]
#ref(3)[J. Giesselmann and A. Sikstel. #link("https://arxiv.org/abs/2305.01340")[A-posteriori error estimates for systems of hyperbolic conservation laws]. arXiv 2305.01340.]
#ref(4)[J. Giesselmann and S. G. Krupa. #link("https://arxiv.org/abs/2306.06538")[Theory of shifts, shocks, and the intimate connections to $L^2$-type a posteriori error analysis of numerical schemes for hyperbolic problems]. arXiv 2306.06538.]
#ref(5)[D. Breit and S. Schwarzacher. #link("https://arxiv.org/abs/2101.00824")[Navier–Stokes–Fourier fluids interacting with elastic shells]. arXiv 2101.00824.]
]
