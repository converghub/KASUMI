#import "style.typ": *
#show: paper.with(
  id: "Integration note",
  title: "Continuum bounds for three-phase flow",
  short: "Simultaneous equations, observation and error",
  date: "1 January 2027",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let verified(..names) = block(above:10pt,below:7pt,breakable:false,[
  #label[Lean] #h(6pt) #mono(names.pos().join("  /  "))
])
#let danger(name, body) = block(breakable:false,width:100%,above:9pt,below:9pt,
  inset:10pt, stroke:(left:1.7pt+rust), fill:rgb("#fbf1eb"),
  [#text(fill:rust,weight:"bold",name) #body])
#set text(size:12.6pt)
#set par(leading:9pt,spacing:10pt)
#show math.equation: set text(size:11.7pt)
#label[1   /   Main question]
#v(4pt)
Can exact conservation, the same initial and boundary values, and complete records of five heating mechanisms identify the underlying fields? A moving-shock example admits two answers even after a strict entropy test. There is a second difficulty. In a chamber with a unique solution, smooth reconstructions can pass every prescribed finite list of probes while missing almost the entire volume.

#lead[Result.][For a complete candidate class with a closed limit rule and finite covers after testing, we characterize existence, uniqueness of observations and upper bounds on all solutions. One finite cover can then enclose every branch. We also prove solvability from constitutive data in a nonlinear three-phase chamber.]

== Four statements with different scopes
#table(columns:(1.08fr,2.15fr),inset:(x:6pt,y:6pt),
  [Object],[Conclusion],
  [Continuum rows],[Simultaneous feasibility at every finite precision characterizes existence under the cover and limit hypotheses.],
  [Fixed mechanics],[Smooth conservative powers pointing into the positive cone give a unique physical state for compatible wall data.],
  [Moving planar shock],[Two admissible solutions defeat universal recovery of the liquid or solid energy from their common observations.],
  [Three-dimensional tank],[A fixed-grid certificate checks 96 time steps. Bounds against continuum fields also require a reconstruction and control of moving interfaces.])
#v(6pt)
The test family includes bulk, interface and auxiliary equations of a single problem. A chart must represent all physical states to which a conclusion is applied. Two parameter values may describe the same observations. We distinguish uniqueness of a parameter from uniqueness of a physical field.

#danger[Scope.][This analysis rules out an unconditional uniqueness theorem for classes retaining the exhibited exchange law. General existence for freely moving interfaces and fully unknown mechanics remains open here.]
#caption[Verification.][All new Lean modules enter through #mono[continuum_result.lean]. The two frame lemmas in #mono[check_continuum.lean] use this entry. The numerical reader runs separately. The index maps each claim to its fully qualified declaration.]

#sc(2, [Simultaneous residual tests])
Let $S$ be a declared class in a metric space $B$. A state $x$ supplies the geometry, the fields and the active sites. Its row function $R(x)$ consists of bulk and face equations, including signed defects, and any chosen additional constraints. Specify the constitutive, initial, boundary and material equations in that class or in the auxiliary rows. Domain constraints include positivity of density, regularity and the geometric integration rules. Visibility allows one to go from almost-everywhere equations to the selected sites. Together these conditions make $R(x)=0$ equivalent to the continuum solution predicate on $S$.

For a finite set of rows $F$ and a common tolerance $eta > 0$, write
$ A(F,eta) = {x in S ∣ forall i in F, abs(R_i (x)) <= eta}. $
Let $q=(F,eta)$. Tests combine by union and the smaller tolerance. Assume
+ $S$ is complete in its state metric.
+ A point of $S$ in the closure of every $A(q)$ has zero residual.
+ For each $d>0$, some $A(q)$ is covered by finitely many open balls of radius $d$. The test may depend on $d$.

#lead[Theorem 1.][There exists a solution in $S$ exactly when every $A(q)$ is nonempty. Given existence, all solutions agree under a continuous observation $V$ exactly when for each $d>0$ some $A(q)$ satisfies $"dist"(V(x), V(y)) < d$ for every pair $x,y$ in it.]

#proof[#h(2pt)Extend the directed family of nonempty acceptance sets to an ultrafilter. At each scale the filter contains a ball of the finite cover, hence is Cauchy. Completeness gives a limit in $S$ and closedness gives zero residual. Repeat the argument for pairs avoiding an open neighbourhood of agreeing observations. If every test admits a bad pair, both limits solve the equations and the pair still lies in the closed bad set. The converse follows by putting exact roots into all the tests.]
#verified("limit", "moving_limit", "exists_iff", "unique_observation", "unique_iff")

== Refinement and moving sites
Open activity in state space and continuity on active sites suffice for the limit rule when inactive rows are zero and the extra rows are continuous. For uniqueness with $V="id"$, the pair condition itself gives one-ball covers when the sets are nonempty. A sequence eventually in $S$ whose residual tends to zero on each fixed row eventually passes every finite test. With that pair condition it converges to the unique root. No enumeration of all sites is needed.
#verified("solve_refinements", "incompatible")
#caption[Quantifiers.][Even if each test is finite, there are infinitely many tests. A single mesh calculation cannot establish all of these hypotheses by itself.]

#sc(3, [Smooth conservative exchange])
Take $D=[0,1] times [-1,1]^3$. Gas, liquid and solid share one cell. Densities and pressures are one, velocities and heat fluxes vanish, and the deformation gradient is the identity. The three energies $u$ evolve by
$ partial_t u = F(t,xi,u), quad u(0,xi)=g(0,xi). $
Here $xi$ is the spatial coordinate. The other bulk equations follow by substitution. The full three sets of seventeen equations and the exchange constraint reduce to these rates when the powers sum to zero.

#lead[Theorem 2.][Let $F$ and $g$ have global $C^1$ extensions. Assume strictly positive initial energies and $sum_i F_i = 0$ for all states on $D$. For nonnegative $u$ with $u_i = 0$, require $F_i >= 0$. A prescribed lateral trace is attainable exactly when it starts from the initial data and follows the same rate equation there. All physical components then agree on $D$ for every solution in this chamber.]

#proof[#h(2pt)Bound the initial sum by $R$ using compactness. Apply one smooth nonnegative cutoff to all powers, equal to one on the required range. This preserves conservation and the inward condition and supplies a uniform state Lipschitz bound. Solve on a unit clock with vector field $t F(t s,xi,u)$ for $0 <= s <= 1$. A parameter variation equation, a uniform first-order remainder along the trajectory and a Grönwall estimate give a continuously differentiable endpoint. On any compact state range, compare the rate at $u$ with its value after setting $u_i$ to zero. Before a first exit this gives $partial_t u_i >= -K u_i$ for some constant $K$. Strict positivity persists. Conservation now traps every component below $R$, so the original law holds. Uniqueness along each fibre gives the wall criterion and agreement on the entire box.]
#verified("smooth_endpoint", "smooth_profile", "invariant", "evolve", "wall_iff", "complete")

== A nonlinear instance from explicit data
For cyclic indices starting at zero put
$ beta(xi)=product_(j=1)^3 (1-xi_j^2), quad F_i=beta(xi) (u_(i+1)^2-u_i^2). $
Take $g=(1,4,4)$ and keep these values on the wall. The powers sum to zero by the cyclic shift. At a vanishing component the incoming power is nonnegative. At the centre the initial gas rate is $4^2-1^2=15$. The sum stays equal to nine throughout the box.
#verified("cycle_data", "cycle_solved")
#caption[Interpretation.][This example transfers energy between phases. A changing energy field here does not require mechanical dissipation. The five dissipative mechanisms are active in a separate shock example.]

#sc(4, [Two obstructions])
== A common ledger with two exact solutions
The planar shock family of WP 48 allows any nonnegative laboratory Mach number $M$ and a shock-relative normal Mach number $Q>1$. Shear, vorticity and solid mechanics are prescribed. Only a liquid and a solid can change their thermal states. At zero regularization the local exchange law contains a square root at onset. Starting from zero transfer, both a waiting branch and an immediate start are possible.

Along a particle, let $A$ increase from zero. On the relevant range the transfer obeys $w' = 2 A' sqrt(w)$. Both $w=0$ and $w=A^2$ start at zero. This dependence on $w$ is non-Lipschitz at onset when $A' > 0$.

The two branches obey the same constitutive law, initial and lateral traces, positivity, weak balances and strict entropy test. Aggregate snapshots agree. For every allowed test and every common set of readouts the eight ledger entries agree as well. All five heating terms are strictly positive in one test window.

#lead[Theorem 3.][Fix a shock flank and one reading, either the liquid or solid energy, or its power input. Any sequence of estimates determined by these common data fails to converge in measure for at least one fixed solution in every open neighbourhood of the encounter on that flank.]

#proof[#h(2pt)For $0<e<1/128$ use threshold $e$ for energy and $2e$ for power. In any such neighbourhood a subset $D$ of finite positive volume has separation larger than twice the threshold. At each stage, the triangle inequality forces a miss on at least half of $D$ for one of the two states. One state incurs misses arbitrarily late. To keep that state fixed over all neighbourhoods and thresholds, intersect a witness of failure of the first alternative with the requested neighbourhood and take the larger threshold. The second alternative must then incur the recurrent misses.]
#verified("pair_exists", "fixed_alternative", "no_recovery")

== A unique solution with invisible reconstruction error
For zero exchange and constant data $(1,4,4)$ the exact chamber state is unique on the box. Given any finite test and any $r<8$ with $r>=0$, a smooth cutoff away from the boundary and probes equals one on a set of volume greater than $r$. Add it to the gas energy and subtract half from each of the two others. This preserves the traces, positivity, total, aggregate observations and ledger. All tested residuals vanish. Gas energy differs by exactly one on that set.

The reconstruction depends on the tests. A class admitting all such reconstructions cannot satisfy the cover and limit package in a topology where a uniform one-sided error below one is open. Otherwise the open-target consequence of Theorem 1 supplies a finite test excluding all of them.
#verified("zero_exchange", "sampling_gap", "failure", "obstruction")

#sc(5, [From a grid to all admitted roots])
For a continuous cost $c$ and the hypotheses of Theorem 1, every root has $c(x)<=r$ exactly when, for every $e>0$, some finite test forces $c(x)<r+e$ on all surviving states. Feasibility must be checked separately to exclude a vacuous bound.

== A finite enclosure with an explicit margin
For the state distance to a reconstruction $a$, cover the candidates passing a coarse test by balls of radius $d$. On each patch certify bounds $g_(y i)$ for the discrepancy between a computed reading $m_(y i)$ at centre $y$ and row $i$ anywhere assigned to that patch. For tolerance $eta$, discard a centre if any checked row satisfies $abs(m_(y i)) > eta+g_(y i)$. If every remaining centre satisfies $"dist"(y,a)+d<=r$, every root lies strictly within $r$ of $a$.

#proof[#h(2pt)Every root passes both tests. On an assigned patch the triangle inequality prevents its centre from being discarded. A second triangle inequality gives the radius. Conversely, with arbitrary positive slack one obtains such a radius certificate by intersecting an open distance test with a sufficiently fine cover and dropping unused balls.]
#verified("error_iff", "screen", "radius_iff", "certificate")

== What the transfer theorem needs
Attach the material equations for initial placement, motion and deformation gradient. Require regularity on the parcel, feasibility, the cover and limit hypotheses and a radius certificate. On the resulting ball certify test integrability, heat discrepancies, classification of the moving cells and field bounds. Given a valid grid ledger, *every* admitted root then satisfies the material equations, masked weak balances, five signs and eight interval bounds. The homogeneous weak balance also requires compatibility.

Let the smooth discrepancy be $b=L r$, let $H$ bound the jump, and let $m$ bound the uncertain volume inside a finite window $W$. For a positive integer $k$, the volume field $U$ and a comparison $G$ with $U_a-G in L^k (W)$ satisfy
$ norm(U_x-G)_k <= (b^k abs(W) + ((b+H)^k-b^k) m)^(1/k) + norm(U_a-G)_k. $
This uses the triangle inequality and a separate budget on the uncertain set. Surface heat is controlled through the heat hypotheses. Each physical interval includes both the reconstruction error and the absolute difference between its centre and the grid target.
For physical sum $P$, use readouts $S,T,D$ for the spatial, temporal and stopped values in irreversible-energy units. Their three increments telescope exactly,
$ P + (S-P) + (T-S) + (D-T) = D. $
If $w_i$ are the five physical widths and $s,t$ the first two readout widths, the corresponding difference widths are $s+sum_i w_i$, $t+s$ and $t$. The stored stopped reading is exact in this comparison.
#verified("every", "outward", "from_archive")
#caption[Practical distinction.][The estimate controls the full Eulerian volume tuple in the chart. The mesh ledger alone supplies neither a state-space cover nor a bound on the motion of a discontinuity.]

#sc(6, [One three-dimensional check])
The supplied case has a sphere crossing the water level, an initial gas vortex and a prescribed incident pressure front. The Cartesian model uses $12^3$ cells, 9,648 face coordinates and 23,109 rows. The rational replay checked 96 steps and 4,110 outputs including the simultaneous encounter at $t=5560/12579$. Its contact and rotation checks refer to this discrete model.

#image("../records/grid_solution/ledger.pdf", width:100%)
#caption[Figure 1.][The first five rows are physical contributions. The final three are signed changes. The shock interval extends upwards from the centre. Widths are rounded upwards here. The bars compare independent integrations against the stored bounds on the same mesh. They have no role in the proof.]

The five physical centres total approximately $3.41093 times 10^(-5)$. Adding the signed differences gives the stopped reading $3.39843 times 10^(-5)$. The interval for the time-step difference lies below zero. The iteration interval contains zero. The total heat radius is below $4.173 times 10^(-11)$ on this grid. For a continuum comparison let $p$ denote the sum of the five physical *widths*. The area difference stays positive if $p < 4.151 times 10^(-8)$ and all reconstruction hypotheses hold. This is a sufficient target, still to be met.

#lead[Between nodes.][In the smooth chamber, if the measured energy residual has maximum norm $c$, evaluation error $rho$, fill distance $h$ and certified residual Lipschitz constant $A$, its continuous bound is $E=c+rho+A h$. An initial error $delta$ and a rate Lipschitz constant $K$ on the energy range give $delta exp(K t)+E (exp(K t)-1)/K$, interpreted as $delta+E t$ at $K=0$. This calculation requires a different set of hypotheses from the tank replay.]
#verified("all_rows", "node_bound")

#tight[
#head[Context and reproducibility.] Klingenberg, Kreml, Mácha and Markfelder studied nonuniqueness for multidimensional full Euler Riemann data (#link("https://arxiv.org/abs/1912.13074")[arXiv 1912.13074]). Breit and Schwarzacher obtained weak existence for a compressible fluid with an elastic shell under geometric restrictions (#link("https://arxiv.org/abs/2101.00824")[arXiv 2101.00824]). The present counterexample uses thermal onset. The companion records contain the Lean indices, audit receipts, compressed transcript and replay commands. This AI-assisted preprint makes no priority claim.
]
