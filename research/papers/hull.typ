#import "style.typ": *
#show: paper.with(
  id: "WP 40",
  title: "What a nearly vanishing heat discrepancy can hide",
  short: "Two-sided certificates from a common physical state",
  date: "30 December 2026",
)
#let tbl(cols,..xs) = tight(table(columns:cols,inset:(x:5pt,y:5pt),..xs))
#let sc(n, title) = linebreak-section(str(n), title)
#set text(size:12pt)
#set par(leading:7.5pt,spacing:10.5pt)
#show math.equation: set text(size:11.6pt)
#show math.equation.where(block:true): set block(above:9pt,below:9pt)

#label[Abstract] \
A comparison calculation returns an energy discrepancy near zero. Can we still separate the space, time and iteration terms? In a family of gas, liquid and deformable solid flows we combine all readings through five nonnegative coordinates. From one observation table we certify simultaneous outer bounds, generate inner witnesses that force a lower bound on the achievable error, and account for rounding on export. In one three-run example, the resulting error bound for the time term is below $1/114$ of any radius protecting the conventional inverse on the full observation cube. Lean verifies the two sides to within $5 times 10^(-20)$. That factor is specific to the table. No reference field is used.

= 1#h(.65em)An experiment with cancellation

At duration $T=1/20$ take four spatial subdivisions per layer, eight steps and two momentum sweeps. Read the energy increment, repeat with frozen velocities, then repeat that frozen experiment with sixteen steps. Each of the three readings has allowed absolute error $10^(-3)$.

#tbl((1fr,.75fr,1.9fr),[Reading], [Sweeps], [Observed increment],
 [Target], [$2$], [$1.0780554914768496 times 10^(-21)$],
 [Frozen], [$0$], [$-0.1407213806633365$],
 [Half step], [$0$], [$-0.14116153285653807$])
#caption[Table 1.][The exact input strings are in #mono[examples/arc-noisy.csv] under #mono[kasumi-cae]. The calculation uses rational interpretations of the decimal strings.]

#lead[Outcome.][For every admissible trial matching this table the time term lies between $0.00045604$ and $0.00052586$. The estimated time term is positive even though the measured total is consistent with zero. The best absolute error radius for this individual table is trapped between
$ 0.00003490602183750752 quad "and" quad 0.00003490602183750757. $]

This is a deterministic conditioning question. There is no sampling distribution, confidence level, or benchmark field in the inference. The key restriction is that one physical state must explain all three readings.

#sc(2,"A single balance for eight quantities")

In the curved three-phase family of WP 30 an incoming shock passes through a gas with shear. Surface tractions couple adjacent layers. A deforming solid stores elastic energy. Choose a moving control band and a duration over which the construction is valid. Write $B_0$ for the physical energy reading after reversible work has been accounted for. Define the heat vector
$ x=(H,D,F,S,L) $
as the shock contribution, drag between constituents, viscous heating of the liquid, viscous heating of the solid and slip heating, in that order.

The stopped comparison cell of WP 36 matches the integrated drag and shear loads. At grid $d=(m,n,j)$ the three signed changes in its increment are $X$ from midpoint integration, $Y$ from time discretization and $Z$ from terminating the solve. Its output is $I_d$. The target vector is $g_d=(H,D,F,S,L,X,Y,Z)$.

#lead[Proposition 1.][For a single physical trial and the matched solver,
$ B_0 + I_d = H+D+F+S+L+X+Y+Z, quad I_d=X+Y+Z. $
Whenever the eight certificates below apply, every component lies in its corresponding reported interval on this same trial.]

#proof[The physical heat account is the integral of the internal energy equation with its reversible contribution removed. The matched energy update telescopes through the three changes and contributes exactly $I_d$. The transfer in Section 6 applies to each coordinate without changing the underlying heat vector. Taking the conjunction preserves both identities.]

The sum of independently selected coordinate midpoints need not reproduce a measured increment. The certificates enclose a common state. They do not assert that every point of the output box is feasible. In particular the eight extrema may require different trials.

== Physical scope

The arc, band, pressure law, boost and calibration satisfy WP 34. In the setting used for lower bounds the prescribed velocity germs include the measurement anchor and have closure of zero transverse measure. Finite sets suffice. One can fix the laboratory Mach number at any $M>=0$, the incoming shock-relative normal Mach number at $N>1$ and the incident signed vorticity. The material offset, density and drive may vary as in that realization theorem.

#sc(3,"Linear coordinates with one closed face")

The physical range theorem of WP 34 under the preceding settings gives
$ H,D,F,L>0, quad 7F<=2S, quad S<7F. $
Use $u=2S-7F$, $v=7F-S$ and write $z=(H,D,u,v,L)$. Thus $H,D,v,L>0$ and $u>=0$. Inversion gives
$ F=(u+2v)/7, quad S=u+v. $
A zero value of $u$ is a legitimate limiting ratio with both viscous heats positive. A zero value of $v$ is excluded. Recording this distinction avoids declaring a trial impossible on one face or claiming attainability on the other.

== The grid map

Let $h=T/n$, $f=1/m^2$, $b=1/(1+h)$, $theta=b+(h/(1+h))^(j+1)$ and $c=2h/(exp(2h)-1)$. Define
$ alpha=(1-b^(2n))/(1-exp(-2T))-c, quad beta=(b^(2n)-theta^(2n))/(1-exp(-2T)). $
With positive integers $m,n$ and integer $j>=0$, the observation row and the three numerical targets are
$ X=-f(2u+3v)/28, quad Y=alpha D+ f v/(28n), quad Z=beta D, $
$ I_d=(alpha+beta)D-f u/14+(1-3n)f v/(28n). $

#lead[Lemma 2.][All observations and target coordinates are linear forms on $z$. Only a coefficient of $D$ can require a transcendental enclosure. For $j=0$ the coefficient of $D$ in $I_d$ reduces to $-c$.]

#proof[Insert the inverse chart into $-f(F/4+S/28)$ and $alpha D+f/n (F/4-S/28)$. Summing with $beta D$ gives the final row. For no sweeps $theta=1$. The thermal forms are given on the next page. Their rationality follows from the calibrated aperture moments.]

The strictly negative iteration term can have magnitude far below the smallest positive binary64 value. Near cancellation, even its sign may matter. The computations below keep exact rational endpoints through the proof step.

#sc(4,"The measurement table")

Five thermal readings at additional width $p=3$ use the baseline total and rational moments of the curved observation masks of WP 37. In physical coordinates the row for moments $(a,b,c,l)$ is
$ H+(1+3a) D+(1+3b) F+(1+3c) S+(1+3l) L. $

#tbl((1fr,1fr,1.2fr,1.3fr,.65fr),[Aperture],[$a$],[$b$],[$c$],[$l$],
 [Flat],[$0$],[$0$],[$0$],[$0$],
 [Wide],[$1$],[$1$],[$1$],[$1$],
 [First mask],[$27/40$],[$423/1000$],[$16677/35000$],[$0$],
 [Second mask],[$11/40$],[$2179/5000$],[$17527/35000$],[$0$],
 [Third mask],[$19/40$],[$2147/2500$],[$0$],[$0$])
#caption[Table 2.][Recorded moments of the broad template. Substituting $F=(u+2v)/7$ and $S=u+v$ gives rational coefficients for the common state.]

== Three input layouts in the application

#tbl((.88fr,2.8fr,1.2fr),[Mode],[Observed scalars],[Targets],
 [Thermal],[All five apertures.],[All eight],
 [Mixed],[Flat, wide, one running, one frozen and one replay increment.],[All eight],
 [Stops],[The target increment and two frozen increments, one at half the time step.],[$X,Y,Z$])
#caption[Table 3.][The mixed design is fixed by $T$. The stops layout is tied to $m,n,j$. Section 1 uses the last row.]

The underlying theorem accepts any finite list of the declared observation types. The three layouts are the implementations supplied here. The stops layout contains no coefficient of $H$ or $L$. It cannot bound all five physical heats. The application omits unidentifiable quantities.

Each observation has a rational centre $y_i$ and a nonnegative error allowance $r_i$. The exact row $A_i$ is a function of the observation type, duration and grid. For each target we seek a centre $c$ and radius $R$ such that
$ abs(g(z)-c)<=R quad "whenever" quad abs(A_i z-y_i)<=r_i quad "for all" i $
and $z$ satisfies the physical sign conditions of Section 3. This is an after-measurement guarantee. A global design calculation appears in WP 41.

#sc(5,"Nesting the feasible regions")

Suppose rational vectors $a_i^-,a_i^+$ enclose $A_i$ componentwise. For $z>=0$ the row with smaller coefficients produces a smaller result irrespective of the signs of those coefficients. Define two systems by imposing the physical sign conditions together with the following inequalities for each row.

#tbl((1fr,1.75fr,1.75fr),[Region],[Upper test],[Lower test],
 [Outer],[$a_i^- dot z <= y_i+r_i$],[$a_i^+ dot z >= y_i-r_i$],
 [Inner],[$a_i^+ dot z <= y_i+r_i$],[$a_i^- dot z >= y_i-r_i$])
#caption[Table 4.][The actual system lies between the two systems. Only the inner test protects against every coefficient selection in the enclosure.]

#lead[Proposition 3.][An inner witness proves physical compatibility at every allowed setting. If the outer region is empty, no trial explains the data. A nonempty outer region alone does not establish compatibility.]

#proof[The two inequalities follow by monotonicity on the orthant. At an inner point invert the chart and use the realization theorem at the prescribed setting. Its actual thermal and increment maps agree with the exact rows, so all measurements hold together.]

The formal test uses $0<T<=100$ with rational $T$. For each row the verified enclosure algorithm of WP 38 computes its own box. It checks containment in the proposed box used by the rational optimizer. Correlations among coefficients, including the common duration dependence, need no independence assumption. Enlarging the boxes can only make the result more conservative.

== Detecting emptiness with a sign test

For a signed vector $w$ set
$ k_j (w)=sum_i min(w_i a_(i j)^-,w_i a_(i j)^+), quad
   C(w)=sum_i (w_i y_i+abs(w_i)r_i). $
Every outer point obeys $k(w) dot z<= C(w)$. A witness with $k>=0$, $C<=0$ and $C<k_H+k_D+k_v+k_L$ excludes one. At zero residual at least one required-positive coordinate then has a positive coefficient. WP 39 proves the converse for this outer system as well. The strict test deliberately omits $u$.

#sc(6,"The two endpoint tests")

Write $l<=g<=u'$ for rational coefficient bounds on a target row. Here $u'$ is a vector distinct from the scalar shear coordinate $u$. Closing a region means relaxing the four strict positivity conditions to nonnegativity while retaining every other inequality. Assume an outer point with strict signs exists. In Sections 6–8 the endpoints $L,U$ carry no heat label.

#lead[Theorem 4.][Find closed outer points $z^-,z^+$ and two signed vectors $w^-,w^+$ satisfying
$ k(w^-)>=-l, quad C(w^-)=-l dot z^-, $
$ k(w^+)>=u', quad C(w^+)=u' dot z^+. $
Then each compatible target lies in $[L,U]=[-C(w^-),C(w^+)]$. For the outer system with the target allowed to range throughout its coefficient box, a proposed estimate $c$ has guaranteed radius $R$ exactly when
$ (U-L)/2+abs(c-(L+U)/2)<=R. $]

#proof[The cost inequalities of Section 5 bound both signs. For tightness, take a convex combination of each closed point with the strict outer witness, assigning positive weight to the latter. All required signs then hold and the observation inequalities are preserved. Let the weight tend to zero. The two target rows $l$ and $u'$ approach the respective bounds. The greater endpoint distance from $c$ gives the formula. WP 39 permits the rational matches to be used in this real assertion.]

== Simultaneous coverage

The coefficient and observation comparisons in Section 5 imply an upper bound for the actual rows. Apply it to the same feasible $z$ eight times. Each comparison interval contains its own true target, and the common vector satisfies Proposition 1. The output archive retains the signed vectors and both closed witnesses so that checking the result requires no trust in the pivot algorithm.

For exact observation and target coefficients the two systems agree. In that case the radius formula is exact for actual trials at every allowed setting. With wider coefficient boxes an optimizer for the outer constraints can use combinations of coefficients that the physical model never realizes. The next step addresses this possible gap.

#sc(7,"A lower bound from actual experiments")

Keep a strict inner witness $z_0$ and choose any two closed inner points $p,q$. We deliberately use the larger row on the left and smaller row on the right. Write
$ P=u' dot p, quad Q=l dot q, quad R_"lo"=max(0,(Q-P)/2). $

#lead[Theorem 5.][At each allowed physical setting and for every $epsilon>0$ there is a compatible trial with target below $P+epsilon$ and one with target above $Q-epsilon$. Every radius $R$ covering the actual target about any centre $c$ therefore satisfies
$ R>=max(c-P,Q-c,R_"lo"). $
With Theorem 4 this bounds the minimum achievable absolute error between $R_"lo"$ and $(U-L)/2$. If they agree, the outer midpoint is optimal.]

#proof[Mix $p$ with $z_0$ by positive amounts tending to zero. This preserves the inner inequalities and restores every strict sign. For each mixture the realization theorem supplies a trial with precisely those five heats. Its target is bounded above by the larger row at that mixture. Passing along the sequence proves the first approximation claim. Apply the lower row to mixtures approaching $q$ for the second. Take endpoint distances and use the existence of a trial to deduce $R>=0$.]

The inner points need not be optimizers. In the application we maximize their separation using two further rational linear programs. A positive gap can reflect the chosen coefficient precision or the use of separate enclosures. No rate of convergence of the gap on arbitrary inputs is presumed.

== Why open faces matter

Suppose only the total heat $4 plus.minus 1$ is measured. Closed inner points in the transformed coordinates can be chosen as $(0,3,0,0,0)$ and $(5,0,0,0,0)$. The point $(1,1,0,1,1)$ restores strict signs and has total $1+1+2/7+1+1$ within the band. Hence the extreme shock heats approach 0 and 5. Neither endpoint is attained. The exact worst error about $c$ is nevertheless $5/2+abs(c-5/2)$. Lean verifies this example separately from the CSV layouts.

#sc(8,"What survives saving the result")

Two clients can disagree about the exact meaning of a printed decimal. A rational reader can parse it literally, while a floating-point reader can convert it to the nearest representable binary64 number. For the saved centre take the smallest rational interval $[a,b]$ containing these two interpretations. For the upper error allowance take the lesser of its two readings, denoted $r$. For a lower bound take the greater, denoted $q$.

#lead[Theorem 6.][If $a<=b$, $b-L<=r$ and $U-a<=r$, any centre in $[a,b]$ is protected by $r$ on all compatible trials. If $q<=R_"lo"$, either reading of the reported lower bound is valid for the minimum achievable error.]

#proof[The largest distance between a point in $[a,b]$ and a point in $[L,U]$ is $max(b-L,U-a)$. Apply Theorems 4 and 5. The conditions are finite rational comparisons. The proof uses the declared brackets. Python separately forms them from the saved values.]

The equality test in the application compares the rational half-width with the exact inner lower bound before export rounding. Even if the optimal centre is exactly known as a rational number, saving it can increase the required allowance. The interface labels this distinction.

== Three possible outcomes

#tbl((1.05fr,1.85fr,2.1fr),[Outcome],[Witness],[Interpretation],
  [Compatible],[Strict point in the inner system],[Existence in the allowed family. Bounds from both sides.],
  [Excluded],[Signed exclusion for the outer system],[No matching trial. Do not report estimates.],
  [Undetermined],[Outer point with no certified inner point],[Conditional upper bounds only. No existence claim.])
#caption[Table 5.][A sign check or another independent incompatibility test can also suppress output. Missing lower bounds are left blank in the CSV.]

A lower bound printed as zero can simply reflect underflow during downward rounding. An absent lower bound means that the inner evidence required by the verifier is missing. Neither observation implies an exactly determined physical quantity.

#sc(9,"The factor of 114, with its denominator")

Let $I_1,I_2,I_3$ denote the three increments in the order of Table 1. In the unconstrained algebraic inverse of WP 36 the time coordinate is a linear form with weights $(k,2-k,-2)$, where $k$ depends on the grid and duration. A simultaneous perturbation $(delta,delta,-delta)$ changes this estimate by $4delta$ for every $k$.

#lead[Theorem 7.][Any centre with radius $R$ covering this inverse throughout the raw observation cube of half-width $delta=1/1000$ has $R>=4/1000$. For the physical trials matching Table 1 the exported centre has a certified error allowance $r$ satisfying
$ 114r < 4/1000. $
The gap between a proved minimax lower bound and the certified upper bound is $5 times 10^(-20)$.]

#proof[Both signs of the stated perturbation are in the cube. Their decoded values differ by $8delta$. For the restricted problem, the exact comparisons in #mono[ImpactHullNoisy] and #mono[ImpactHullGain] prove that every admissible setting has a matching trial, every covering radius is at least the lower endpoint on page 1, and both centre interpretations are protected by the upper endpoint. Multiplication by 114 and subtraction of the endpoints are rational comparisons.]

#{
  let wide=308pt
  let item(title,ratio,col,num)=grid(columns:(99pt,1fr),align:horizon,
    text(size:10pt,weight:"bold",title),
    box(width:100%,height:34pt)[
      #place(top+left,rect(width:wide,height:9pt,fill:tint))
      #place(top+left,rect(width:wide*ratio,height:9pt,fill:col))
      #place(top+left,dy:13pt,text(size:10pt,fill:col,num))
    ])
  item([Raw lower bound],1,rust,[$0.004$])
  item([Joint upper bound],0.00872650546,teal,[$0.00003490602183750757$])
}
#caption[Figure 1.][Absolute error radii on a common linear scale. The physically restricted allowance is less than 0.873% of the raw lower bound.]

These numbers quantify the effect of excluding impossible combinations of readings. They do not describe a speedup, an observed accuracy ratio or an improvement over every method using the same physical constraints. The raw cube contains corners which may have no physical realization.

#sc(10,"Seven checks from the application")

We regenerate every archive from its CSV table. The code parses exact fractions, builds analytic coefficient enclosures and solves small rational linear programs. The following data were compared with the actual saved results. For display the upper bounds in Table 6 are rounded upward to a few significant digits.

#tbl((1.1fr,1.5fr,1.45fr,1.5fr),[Term],[Centre, approx.],[Raw allowance],[Joint allowance],
 [Space],[$-7.6034 times 10^(-4)$],[$5.006 times 10^(-3)$],[$7.604 times 10^(-4)$],
 [Time],[$4.9095 times 10^(-4)$],[$4.006 times 10^(-3)$],[$3.491 times 10^(-5)$],
 [Iteration],[$-5.1691 times 10^(-6)$],[$7.361 times 10^(-8)$],[$6.364 times 10^(-8)$])
#caption[Table 6.][Allowances apply to the full saved centres for Table 1. The abbreviated centres are illustrative. The raw column uses the application’s rowwise inverse, which slightly exceeds the analytical lower bound of Theorem 7.]

#tbl((1.2fr,.9fr,1.05fr,2.35fr),[Case],[Layout],[Outcome],[Purpose],
  [Noisy],[Stops],[Compatible],[Table 1 and Theorem 7],
  [Reject],[Stops],[Excluded],[Positive frozen increment],
  [Thermal],[Thermal],[Compatible],[Exact radii for five heats and space before rounding],
  [Mixed],[Mixed],[Compatible],[All eight terms with grid observations],
  [Uncertain],[Stops],[Undetermined],[No slack on rounded input centres],
  [Short],[Stops],[Compatible],[$T=10^(-14)$, 32 sweeps],
  [Long],[Mixed],[Compatible],[$T=100$, 32 sweeps])
#caption[Table 7.][The last two target grids each have one million layers and one million steps. Their grid factors use compressed powers. These checks do not allocate a three-dimensional mesh of that size.]

The last two examples stress endpoint arithmetic. In the short case the negative upper endpoint of the iteration term is strictly below zero as a rational number. Its magnitude is too small for binary64 to resolve. The reported allowance remains positive. The long case exercises the alternate measurement schedule.

The test suite also inverts the five thermal masks independently and enumerates all 32 corners of a small noise box wholly inside the physical region. In that synthetic experiment all six rational radii agree with the independent corner calculation. Mutated primal endpoints and inconsistent weights must fail verification by the application.

#sc(11,"Reproduction and checks")

From the repository root on the supported system, install the application dependencies and choose a fresh output directory. The example below also compares the generated proof with the one exercised by the research checks.

#block(fill:tint,inset:9pt,width:100%)[
#mono[
#raw("cd kasumi-cae\nmake setup\nP=build/runtime/bin/python\nD=$(mktemp -d build/joint.XXXXXX)\n$P cae.py survey --table examples/arc-noisy.csv --out \"$D/data\"\n$P cae.py verify-survey \"$D/data\"\ncmp \"$D/data/Proof.lean\" \\\n    ../research/proofs/formal/ImpactHullNoisy.lean\nPYTHONPATH=. $P -B -W error tests/encode_hull.py\ncd ../research\npython3 -B verify.py hull",block:true)]
]

The local archive contains the observation table, target grid, report, interval data, conventional reconstruction CSV, joint CSV, rational evidence JSON and the Lean module. The replay command reconstructs these files and compares their bytes. The final command separately checks the archived formal examples and dependencies with the pinned Lean environment.

#lead[Trust boundary.][The proved statement concerns the data embedded in each Lean module. A new archive requires its own Lean run. Its durations, probes, observations and reported brackets must correspond to the experiment. A byte match with a Python rerun does not establish these external facts.]

== Locating the formal statements

The module names use prefix #mono[ImpactHull]. The full mapping is in #mono[records/hull/claims.tsv]. The central namespace is #mono[Kasumi.Impact.Port.Hull].

#tbl((1fr,2.25fr,2fr),[Section],[Module suffixes],[What to inspect],
 [2–4],[Eight, Chart, Linear, Setting],[One balance and physical signal map],
 [5],[Band, Frame, Witness],[Inclusion, rejection and existence],
 [6–7],[Price, Exact, Extrema, Gap],[Upper support, physical limits and gap],
 [8],[Check, Export, Delivery, App],[Finite checks and export],
 [9–10],[Advice, Gain and the seven case files],[Rational comparison and concrete proofs])

#sc(12,"Limits and related work")

== Posterior accuracy and adaptive acquisition

Table 1 is favourable because an unconstrained perturbation would violate the physical inequalities. A different set of observations, especially one well inside all sign constraints, may see no improvement. After seeing the data one should inspect both the joint allowance and the proved lower bound. If they are nearly equal, a better decoder alone has little room left on the specified trial class.

Before seeing the data, measurement choice is a different problem. WP 36 established a rank obstruction for a list padded after early termination. The acquisition modules here count only genuinely visited indices. On a central trial with enough local room, a missing direction would permit another trial with the same queried values but a heat changed by more than twice the error budget. A successful branch must include both thermal chambers and three independent comparison probes. WP 41 gives the complete argument for a larger family and varying errors on repeated queries.

#caption[Formal supplement.][Query lists, their kernels, the one-sided displacement argument and its transfer to a neighbourhood of a trial are in #mono[Queries], #mono[Branch], #mono[Required], #mono[Every] and #mono[Adaptive] with the same module prefix as on page 11.]

== Prior work and scope

Interval compatibility has a classical formulation #link("https://doi.org/10.1007/BF01386090")[[1]]. Describing the feasible parameter set in bounded-error models is an established aim #link("https://doi.org/10.1016/0378-4754%2890%2990005-4")[[2]]. Minimax centres have been studied for ellipsoidal uncertainty #link("https://doi.org/10.1109/TSP.2007.908945")[[3]], and computational optimal recovery with inaccurate data includes local and global criteria #link("https://arxiv.org/abs/2004.00192")[[4]].

Here the particular chain to check is the strict physical range, the verified analytic row enclosures, the two opposing realizations and the delivered allowance for a common energy account. We make no priority claim. Model mismatch, instrument accuracy, unknown surfaces and general flow-field errors remain outside these bounds.

#tight[
#ref(1)[W. Oettli and W. Prager. #link("https://doi.org/10.1007/BF01386090")[Compatibility of approximate solution of linear equations with given error bounds for coefficients and right-hand sides]. _Numerische Mathematik_, 1964.]
#ref(2)[H. Piet-Lahanier and E. Walter. #link("https://doi.org/10.1016/0378-4754%2890%2990005-4")[Exact recursive characterization of feasible parameter sets in the linear case]. _Mathematics and Computers in Simulation_ 32, 495–504, 1990.]
#ref(3)[Y. C. Eldar, A. Beck and M. Teboulle. #link("https://doi.org/10.1109/TSP.2007.908945")[A minimax Chebyshev estimator for bounded error estimation]. _IEEE Trans. Signal Process._ 56, 1388–1397, 2008.]
#ref(4)[M. Ettehad and S. Foucart. #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery. Dealing with observation errors]. arXiv 2004.00192, 2020.]
]
