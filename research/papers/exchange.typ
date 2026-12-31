#import "style.typ": *
#show: paper.with(
  id: "WP 46",
  title: "What can 51 small residuals certify in a three-phase flow?",
  short: "Existence, stability and three-phase exchange",
  date: "31 December 2026",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let tbl(cols,..xs) = tight(text(size:10.6pt,table(columns:cols,inset:(x:5pt,y:6pt),..xs)))
#let refs(..xs) = text(fill:teal, size:9pt, "["+xs.pos().map(str).join(", ")+"]")
#let verified(..xs) = block(above:10pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(xs.pos().join("  /  "))
])
#let dista = math.op("dist")
#set text(size:13.45pt)
#set par(leading:12.2pt,spacing:12pt)
#show math.equation: set text(size:12.25pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)

#label[Abstract] \
We test three claims about residuals in a three-dimensional gas, liquid and solid balance model. A continuous exchange law admits two solutions with identical data. For individually unique problems, all 51 residuals can tend uniformly to zero while a fixed region retains order-one error. Even a single 1-Lipschitz law admits arbitrarily accurate smooth approximations without a solution in the required regularity class. We prove an existence criterion, a conditional field estimate and sharp error intervals for a family of uncertain laws. The proofs use the component balances in Lean 4.

= 1#h(.65em)The question and its quantifiers

A residual measures the mismatch in an equation. To infer distance to an actual solution we must also specify which solutions exist and how the equations amplify perturbations. We exhibit the following distinctions in the same chamber, with a different constitutive assumption in each row.

#tbl((1.2fr,1.55fr,1.65fr),
 [Law],[What is controlled],[What can fail],
 [Continuous, fixed],[Exact data, exact equations, positive energies],[Uniqueness on a set of positive volume],
 [Lipschitz, varying],[Unique solution for each law, exact aggregate energy flux],[A common error tolerance across all finite Lipschitz constants],
 [1-Lipschitz, fixed],[Uniform convergence, correct initial and wall traces],[Spatial differentiability of the limit])

#lead[Scope of the negative results.][A universal assertion covering these problems must survive the stationary case. We verify all three blocks of 17 equations. The mechanical fields are prescribed, so 48 equations hold identically. Three energy equations carry the dynamics. Additional constitutive restrictions can exclude the examples.]

All variables are dimensionless. No conclusion about uniqueness for a separately specified compressible fluid and elastic solid model follows without a proof that the model contains the examples.

#sc(2,"Embedding the exchange problem in the balances")

Write $z=(t,x)$, $x=(x_1,x_2,x_3)$ and $Q=[0,1] times [-1,1]^3$. Each of the three phases occupies the entire chamber. There is one space-time cell and no internal interface. Set density and pressure to one and the deformation gradient to the identity. Velocity, heat flux, stored energy, dissipative stress and mechanical transfer vanish. The auxiliary entropy labels are set to zero.

For each phase, the KASUMI field equations are those of WP 42. The time components of the mass and energy currents are 1 and the specific thermal energy $u_i$. Their spatial components vanish. The remaining currents are constant. Let $F(z,u) in RR^3$ be a continuous power law with $sum_i F_i=0$.

#tbl((1.4fr,.58fr,2fr),
 [Balance],[Rows],[Residual per phase],
 [Mass],[1],[Divergence of a constant current],
 [Momentum],[3],[Constant pressure and zero applied force],
 [Total energy],[1],[$partial_t u_i-F_i (z,u)$],
 [Piola identities],[3],[Constant density and deformation],
 [Deformation transport],[9],[Constant currents])

#lead[Theorem 1. Exact reduction.][Any jointly $C^1$ profile on all space-time satisfying $partial_t u=F(z,u)$ on $Q$ induces a solution, including the weak balances. Conversely, every chamber solution supplies such a profile restricted to $Q$.]

#proof[For the forward implication substitute the fields in the 17 rows and use zero net power. The single cell meets the geometric integration identity and has no inner transmission terms. Conversely, regularity of the total time currents supplies a joint $C^1$ extension. Their divergence law holds almost everywhere. Both sides are continuous and the closed box is the closure of its interior, hence equality holds at every point.]

The converse uses the separate component equations. An aggregate weak balance would lose the individual inputs.

#verified("mechanical_rows","energy_rate","install_chamber","install_weak","thermal_rate")

#sc(3,"Two independent conditions for existence")

Assume now that $F$ is continuous and globally $K$-Lipschitz in its energy vector, uniformly on $Q$. Use the maximum norm. Specify initial energy $g(x)$ and lateral energy $h(t,x)$, with the latter prescribed wherever any $abs(x_j)=1$. At every spatial point solve
$ Y_x'(t)=F((t,x),Y_x (t)), quad Y_x (0)=g(x). $
There is a unique trajectory on the whole time interval. Write $U(t,x)=Y_x (t)$. At this stage regularity in $x$ has not been assumed.

#lead[Theorem 2.][A chamber solution exists if and only if both of the following hold.
+ $U$ is the restriction of a jointly $C^1$ space-time profile.
+ $U=h$ on the entire lateral boundary.

When it exists, all attained field values including the interaction powers are unique on the closed box.]

#proof[The time equation has a continuous right-hand side with a common Lipschitz constant. Picard iteration on successive short intervals gives existence. The distance inequality gives uniqueness for every fixed spatial point. Any solution of the balance laws thus agrees with $U$ by Theorem 1. This proves both necessary conditions.

Conversely, restrict a joint extension to a time line. Its derivative agrees with the right-hand side on that line because the trajectories coincide. Uniqueness of the derivative on the closed time interval gives the same conclusion at its endpoints. Applying the forward implication of Theorem 1 constructs a solution with both traces. Every other solution has the same energies, hence the same applied powers. All remaining attained quantities were prescribed.]

#slot[Why regularity appears.][The chamber uses the regular currents of the KASUMI single-cell formulation. Existence of continuous time trajectories alone does not verify that requirement. Section 8 exhibits failure even for smooth initial data and a compatible wall.]

#verified("trajectories","attained","extension_rate","prescribed_iff","chamber_unique")

#sc(4,"A bound with a known stability constant")

Insert a jointly $C^1$ numerical profile $v$ into the prescribed mechanical fields and evaluate its powers using the same $F$ as for the exact problem. Suppose all component residuals are bounded in magnitude by $epsilon$ on $Q$. Let the maximum initial error be at most $d$. By the row identity the residual hypothesis is equivalent to
$ norm(partial_t v(z)-F(z,v(z)))_infinity <= epsilon quad (z in Q). $

#lead[Theorem 3.][Let $B(t)$ be the solution of $B'=K B+epsilon$ with $B(0)=d$. For the trajectory field of Section 3,
$ norm(U(t,x)-v(t,x))_infinity <= B(t). $
If the chamber solution exists, this bounds the three thermal fields everywhere. The power vector error is at most $K B(t)$.]

#proof[Freeze $x$. Along that line the numerical path has the derivative supplied by the time column of its Jacobian. Its deviation from the vector field is bounded by $epsilon$. The exact trajectory and approximate path therefore satisfy the hypotheses of the Grönwall estimate for right derivatives. The common constant gives the result on all lines. Apply the Lipschitz bound to recover the error in powers.]

For $K>0$ the radius is
$ B(t) = d e^(K t) + frac(epsilon (e^(K t)-1),K). $
For $K=0$ it is $d+epsilon t$. The data error, residual and stability constant can be supplied independently of an exact reference field. Each must cover the full domain of its hypothesis.

#slot[Limits of this guarantee.][A finite table of point samples alone does not bound the residual between samples. The approximation uses exactly the prescribed mechanical state. A code with uncertain pressure, moving interfaces or numerical stress requires additional estimates for those fields.]

#verified("row_identity","residual_iff","approximate_path","full_bound","limit_bound")

#sc(5,"Two close conservative laws")

Order the phases as gas, liquid and solid. Set
$ c=(1,4,4), quad d=(1,-1/2,-1/2), quad
 beta(x)=product_(j=1)^3(1-x_j^2). $
Here $d$ denotes an exchange direction. Use $c$ as both the initial and lateral energy vector. Define $w=u_0-1$, with subscript zero denoting gas, and take $delta>=0$. Two rate laws are
$ S_(+)(z,u)=4 t beta(x) sqrt(delta^2+max(w,0)), $
$ S_(-)(z,u)=S_(+)(z,u)-4t beta(x) delta, quad F_(plus.minus)=d S_(plus.minus) . $
Both vanish initially and at the wall. Their three entries sum to zero. At $delta=0$ the laws coincide. Each law approaches this common limiting law uniformly within $4delta$ over the box and all energies.

#lead[Theorem 4.][For $delta>0$ the smallest common state Lipschitz constant is $2/delta$, and each law separately requires this value. The maximum distance between the laws is $4delta$.]

#proof[The projection onto the nonnegative half-line is nonexpansive. Rationalizing the difference of square roots gives a denominator of at least $2delta$. Multiply by $4 t beta<=4$ and use $norm(d)_infinity=1$.

At $t=1,x=0$ compare gas energies $1$ and $1+(2delta+r)r$ for $r>0$. The power difference in the gas is $4r$. Any Lipschitz constant must satisfy $4<=K(2delta+r)$ for every such $r$. Taking $r$ down to zero gives the matching lower bound, and precludes any finite constant at zero regularization. The difference of the laws equals $4t beta delta d$, attaining its maximum at the same point.]

The product of the sharp law distance and sharp Lipschitz constant is 8 for every positive width. Small changes of the law need not leave the conditioning unchanged.

#verified("law_balanced","law_limit","law_regular","law_optimal","law_gap_sharp")

#sc(6,"A common trace with two outcomes")

Let $a=beta(x)t^2$ and $P=a^2+2delta a$. Define the active and stopped profiles
$ u^(+)=c+d P, quad u^(-)=c. $
Both profiles are polynomials with total specific energy 9. Both agree with the prescribed data and have zero powers on the initial and wall traces.

#lead[Theorem 5.][Each profile solves the chamber problem with its own law, including all the weak balances. At $delta=0$ these are distinct solutions of one problem. At positive width each problem is individually unique. For $0<=delta<=1/2$ all three energies stay positive and the two donors each have at least the gas energy.]

#proof[For the active profile, $delta^2+P=(delta+a)^2$. Hence
$ partial_t P=4 t beta (delta+a)=S_(+)(z,u^(+)). $
For the stopped profile $S_(-)(z,c)=0$. Theorem 1 verifies all rows. The wall identity follows from $beta=0$. Theorem 2 gives uniqueness for each positive width. Since $0<=a<=1$, one has $0<=P<=1+2delta<=2$ in the stated range. The gas energy is between 1 and 3, and both donors stay between 3 and 4.]

#slot[An observable difference.][At $t=1,x=0$ the gas energy gap is exactly $1+2delta$. For every smaller threshold the gap exceeds that threshold on a set of positive space-time volume. Indeed the strict superlevel set is open, contains the terminal center, and meets the interior of the box. At zero width this gives nonuniqueness after quotienting by null sets.]

#slot[Energy interpretation.][In the interior at positive time the active gas receives energy and each donor loses half that amount. This is conservative interphase exchange. The mechanical heating terms vanish in this stationary example. No equation identifying temperature from the energies or enforcing an entropy production law has been added.]

#verified("common_data","installed","weak_installed","singular_pair","precise","path_order")

#sc(7,"Why a common residual tolerance fails")

Fix a positive width and keep the active law throughout the comparison. The true solution is $u^(+)$. Use $v=c$ as a numerical approximation. In evaluating the residual, recompute the powers of this approximation with the active law.

#lead[Theorem 6.][For every $epsilon>0$ there is a conservative Lipschitz chamber problem with a unique solution, and a smooth positive approximation with exact initial and wall traces, such that all 51 residuals are at most $epsilon$ in magnitude. The aggregate total-energy currents agree everywhere. The gas energy error exceeds $1/2$ on the same set of positive volume for every $epsilon$.]

#proof[The 48 mechanical residuals vanish. The remaining residual vector is
$ partial_t v-F_(+)(z,v) = -4t beta delta d. $
Its least uniform bound is $4delta$. Summing the energies gives 9 and all spatial energy currents vanish. Choose $delta=min(1/2,epsilon/4)$. The terminal error exceeds 1. Everywhere in the fixed set $Q_star = {z in Q : (beta(x)t^2)^2>1/2}$, the error exceeds $1/2$. The preceding positive-volume argument at width zero proves $abs(Q_star)>0$.]

#slot[Exact arithmetic example.][For $delta=1/4000000$, at the terminal center the evaluator gives the following values. The signs refer to time derivative minus power.]

#tbl((1fr,1.32fr,1fr,1.2fr),
  [Phase],[True energy],[Approximation],[Residual],
  [Gas],[2.0000005],[1],[$-10^(-6)$],
  [Liquid],[3.49999975],[4],[$5 times 10^(-7)$],
  [Solid],[3.49999975],[4],[$5 times 10^(-7)$],
  [Sum],[9],[9],[0])

The exact state Lipschitz constant here is 8,000,000. The example changes the model as the tolerance changes. It is consistent with the fixed-$K$ bound of Section 4.

#verified("least_residual","failure","arbitrarily_small","no_uniform_tolerance")

#sc(8,"A fixed Lipschitz law can lose a derivative")

Consider a different conservative law and smooth initial data
$ F(z,u)=d abs(u_0-1), quad g(x)=c+d C(x), quad
 C(x)=beta(x)x_1/4. $
The boundary is held at $c$. The state Lipschitz constant can be taken as one everywhere. The exchange vanishes at the wall state. The function $C$ is zero at every boundary point.

#lead[Theorem 7.][The unique time trajectories give a continuous and positive energy field with the prescribed wall trace. There is no single-cell chamber solution with the given initial data, even if the lateral constraint is dropped.]

#proof[Let $sigma=1$ for $C>=0$ and $sigma=-1$ otherwise. At each fixed position the gas increment is
$ w(t,x)=C(x)e^(sigma t). $
Indeed $partial_t w=abs(w)$, so $U=c+d w$ solves the vector time equation. The state Lipschitz bound forces all solutions to agree with these trajectories. The formula is continuous across $C=0$ and $abs(w)<=e/4<1$. Consequently all energies stay positive and $U=c$ at the wall.

At time one restrict the gas energy to the spatial line $x=(s,0,0)$. For $abs(s)<1$ the increment is
$ w(1,s,0,0)=cases(
  e^(-1) (1-s^2)s/4 & "if " s<0,
  e (1-s^2)s/4 & "if " s>=0
) $
The left and right derivatives at zero are $e^(-1)/4$ and $e/4$. A single jointly $C^1$ extension would give the same derivative from both sides. This contradicts Theorem 1.]

#slot[Role of the solution class.][The trajectories remain well defined. A formulation allowing spatial kinks might admit this field. The contradiction is to the regularity required of the individual currents on the one cell.]

#verified("kink_regular","kink_track","kink_obstruction","kink_continuous","kink_positive")

#sc(9,"Convergence without existence in the chosen class")

Keep the same fixed law, initial profile and wall data from Section 8. Smooth only the spatial absolute value. For $eta>0$ put
$ l=sqrt(C^2+eta^2)-eta, quad
 w_eta=frac(C+l,2)e^t + frac(C-l,2)e^(-t), quad v_eta=c+d w_eta. $

#lead[Theorem 8.][For every $epsilon>0$ there is a jointly $C^1$ profile attaining both traces exactly with all residuals bounded by $epsilon$. Moreover every such smooth approximation obeys
$ norm(U(t,x)-v(t,x))_infinity <= epsilon (e^t-1) $
throughout the chamber. The limit is the positive continuous trajectory field in Section 8.]

#proof[The regularized absolute value satisfies $0<=l<=abs(C)$ and $abs(C)-l<=eta$. At zero time $w_eta=C$, and at the wall both $C$ and $l$ vanish. The square root is smooth for fixed positive $eta$.

Both exponential coefficients have the same weak sign as $C$. When $C>=0$, the magnitude of $partial_t w_eta-abs(w_eta)$ is $(C-l)e^(-t)$. For $C<0$ it is $(abs(C)-l)e^t$. Both expressions are bounded by $eta e$. With $eta=epsilon/e$, the row identity proves the residual claim. Theorem 3 applies directly to the unique time trajectories with $K=1$ and zero initial error. This gives the asserted uniform estimate.]

#slot[Two different failures.][In Section 7 the solution exists but the stability constants are unbounded. Here the constant stays equal to one, the approximations converge uniformly, and it is the required regularity of their limit that fails. The small residual test cannot establish this regularity.]

#block(width:100%,above:6pt)[
#tight[
  #let X(t) = 38pt + 390pt*(t + .5)
  #let Y(y) = 91pt - 272pt*y
  #let E = calc.exp(1)
  #let W(s,eta) = {
    let c = (1 - s*s)*s/4
    let a = calc.sqrt(c*c + eta*eta) - eta
    ((c + a)*E + (c - a)/E)/2
  }
  #box(width:100%,height:137pt)[
    #for v in (0,.10,.20){
      place(top+left,dx:10pt,dy:Y(v)-4pt,text(fill:grey,str(v)))
      place(top+left,line(start:(X(-.5),Y(v)),end:(X(.5),Y(v)),stroke: .55pt+rule))
    }
    #for v in (-.5,-.25,0,.25,.5){
      place(top+left,line(start:(X(v),Y(.26)),end:(X(v),Y(-.09)),stroke:.38pt+rule))
      place(top+left,dx:X(v)-7pt,dy:119pt,text(fill:grey,str(v)))
    }
    #for (a,color) in ((.04,rust),(0,teal)){
      for i in range(160){
        let s = i/160 - .5
        let t = (i+1)/160 - .5
        place(top+left,line(start:(X(s),Y(W(s,a))),end:(X(t),Y(W(t,a))),stroke:(thickness:1.6pt,paint:color,cap:"round")))
      }
    }
    #place(top+left,dx:48pt,dy:9pt,text(weight:"bold",fill:ink)[Gas energy minus 1])
    #place(top+left,dx:55pt,dy:44pt,text(weight:"bold",fill:teal)[Time trajectories])
    #place(top+left,dx:55pt,dy:68pt,text(weight:"bold",fill:rust)[Smooth approximation, $eta=0.04$])
    #place(top+left,dx:444pt,dy:117pt,[$s$])
  ]
]
#caption[Figure 1.][Section through $(1,s,0,0)$. The two curves meet at zero. The smooth profile rounds off the change of slope required by the time trajectories. Curves are evaluated for display.]
]

#verified("rounded_bounds","rounded_defect","rounded_residual","kink_approx","kink_gap")

#sc(10,"Sharp intervals without a uniqueness assumption")

Return to the constant data $c$. Admit every continuous law $F=d s$ satisfying
$ 0<=s(z,u)<=S_(+)(z,u) $
on the whole box for every state. The rate can depend on all three energies. Take all chamber solutions for all such laws. Both endpoint histories of Section 6 belong to this class.

#lead[Theorem 9.][Every candidate has $u=c+d w$ with $0<=w<=P$ and power $d r$ with $0<=r<=4 t beta (delta+a)$. Both endpoints of each interval are attained at every point. A componentwise absolute error bound for energy or power holds for every candidate exactly when it holds for the two endpoint histories.]

#proof[On each time line the derivatives of $u_i-d_i (u_0-1)$ vanish. The common trace gives the representation. The gas increment starts at zero and has nonnegative derivative, so
$ 0<=w'<=4t beta sqrt(delta^2+w). $
Fix $b>delta$. The derivative of $sqrt(b^2+w)-beta t^2$ is nonpositive. Thus $w<=a^2+2 b a$. Taking the closed limit at $b=delta$ yields $w<=P$, including the singular case. Monotonicity of the square root bounds $r$. The stopped and active histories attain the endpoints. The absolute error of an affine function on a segment is bounded by its endpoint errors.]

#slot[Sharp uniform radius.][The smallest common bound for all three energy components almost everywhere in space-time is
$ R_star = (1+2delta)/2. $
Use the midpoint of the two endpoint fields for the upper bound. Any smaller radius would miss one endpoint on a set of positive volume by Section 6. At $delta=0$, both histories solve the very same law, so $1/2$ is also sharp over all solutions of that single law.]

These are marginal bounds. Arbitrary combinations of the component extrema need not form a solution.

#verified("scalar_envelope","box_envelope","rate_endpoints","class_radius","singular_radius")

#sc(11,"Interpretation and reproducibility")

#slot[What the tests decide.][For a prescribed regular law, first check the time solution against the wall and the required spatial regularity. Then the residual and the stability constant bound the field error. If the law is known only within the family of Section 10, report intervals. No selection principle for one history is implicit in those intervals.]

The use of a continuous reconstruction and its defect is classical in ODE solvers #refs(1). Stability also plays an explicit role in a posteriori bounds for one-dimensional conservation laws #refs(2). The present example is pointwise in space. The selection of trajectories under perturbations of a non-Lipschitz drift has a substantial literature, including stochastic regularizations #refs(3). Our two deterministic families share the same limiting rate and give different limiting histories.

The stationary mechanical constraints isolate the effect of the local heat law. They omit the mechanisms central to fluid and solid interaction with heat conduction #refs(4) and finite strain #refs(5). WP 45 separately treats a pressureless moving model. Combining its motion and this exchange law into a single physical problem would require new balance and regularity proofs. These results establish no priority claim.

== Reproduction

Run #mono[python3 -B verify_example.py exchange] in #mono[research/]. The file #mono[examples/exchange.lean] contains 114 named results. The clean audit under Lean 4.19.0 included 527 named results across 40 local modules. Kernel replay checked 1,015 theorems including generated declarations. The axiom dependencies were propositional extensionality, classical choice and quotient soundness. The index and receipt are in #mono[records/exchange/].

The rational example in Section 7 uses #mono[python3 -B examples/exchange.py 1/4000000]. The evaluator and the plotted curves are outside the formal proof.

== References

#tight[
#set text(size:10.3pt)
#set par(leading:5pt,spacing:6pt)
#ref(1)[W. H. Enright and D. J. Higham. #link("https://webhomes.maths.ed.ac.uk/~dhigham/Publications/P11.pdf")[Parallel defect control]. BIT 31, 647-663 (1991).]
#ref(2)[J. Giesselmann and A. Sikstel. #link("https://arxiv.org/abs/2305.01340")[A-posteriori error estimates for systems of hyperbolic conservation laws]. arXiv 2305.01340.]
#ref(3)[A. Kulik and A. Pilipenko. #link("https://arxiv.org/abs/2007.10911")[On regularization by a small noise of multidimensional ODEs with non-Lipschitz coefficients]. arXiv 2007.10911.]
#ref(4)[D. Breit and S. Schwarzacher. #link("https://arxiv.org/abs/2101.00824")[Navier-Stokes-Fourier fluids interacting with elastic shells]. arXiv 2101.00824.]
#ref(5)[T. Roubíček. #link("https://arxiv.org/abs/2205.10814")[Interaction of finitely-strained viscoelastic multipolar solids and fluids by an Eulerian approach]. arXiv 2205.10814.]
]
