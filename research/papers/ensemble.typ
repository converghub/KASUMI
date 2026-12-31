#import "style.typ": *
#show: paper.with(
  id: "WP 35",
  title: "Can one material explain all the heat measurements?",
  short: "Common density and stiffness across experiments",
  date: "30 December 2026",
)
#let tbl(cols,..xs) = tight(table(columns:cols,inset:(x:5pt,y:5pt),..xs))
#let sc(n, title) = linebreak-section(str(n), title)
#set text(size:12pt)
#set par(leading:7.5pt,spacing:10.5pt)
#show math.equation: set text(size:11.6pt)
#show math.equation.where(block:true): set block(above:9pt,below:9pt)

#label[Abstract] \
One experiment may admit many material densities. Can several experiments be reproduced at the same density and stiffness? We answer this question for a family of weak solutions containing a gas shock, shear, a curved interface and a deformable solid. We eliminate the unmeasured velocity profile and three drive amplitudes. With a fixed pressure law each experiment leaves a density interval with an explicit rule for the open endpoint. A single trial with the smallest ceiling can test a finite list. If the pressure offset can be chosen once for the whole family, two uniform bounds give an exact criterion even for infinitely many experiments. We exhibit a sequence whose every finite subset passes and whose full set fails. The criteria and their transfer to physical realizations are verified in Lean.

= 1#h(.65em)The cost of sharing a parameter

Imagine three runs with the same viscosity and specimen law. The gas is sampled at finitely many stations. The total shock heats are $1$, $2/3$ and $4/9$. All four other heat readings stay fixed. The following table anticipates Section 6.

#tbl((1.42fr,1.25fr,1.54fr),[Run],[Thermal test],[After the load test],
 [First],[$rho>4$],[$(4,81/4]$],
 [Second],[$rho>9$],[$(9,81/4]$],
 [Third],[$rho>81/4$],[Empty])
#caption[Table 1.][The same upstream density $rho$ must pass every row. The common load condition is $1<=rho<=81/4$. Closing the thermal endpoint would claim a false success for the third run.]

The first two runs share a material. The third fails even in isolation. However, a third run with the same *surplus* after a complete gas survey could pass exactly at the ceiling. One must record the coverage of the gas profile as well as the heat totals.

The narrower question here is compatibility of prescribed data. Structural identifiability from several experiments has a wider literature for ordinary differential equations #link("https://doi.org/10.1137/21M1389845")[[1]]. A passing interval can have positive length. In that case compatibility alone does not identify a unique density.

#sc(2,"What is held fixed")

We use the dimensionless weak solutions of WP 30 and WP 34. An incident gas with transverse shear crosses a planar shock. A cylindrical sheet has radius $R>0$ and tension $sigma>0$ per stream. The upper liquid and solid layers carry opposed relaxing motions, tangential slip and shear. The solid stores elastic energy along a time-dependent shear deformation. The fields have three space coordinates and prescribed geometry.

#tbl((1.3fr,3.15fr),[Scope],[Data],
 [Common to all runs],[Upper exponent $lambda>1$, heat capacity parameter $c_v>0$, energy origin $q_0$, pressure offset $pi>=0$, density $rho>0$, viscosity parameter $nu>0$, spring constant $k>0$ and exchange fraction $0<xi<1$.],
 [Chosen per run],[Gas exponent $gamma>1$, upstream shock-relative normal Mach number $N>1$, laboratory Mach number $M>=0$, signed vorticity $omega$, radius, tension, duration $T>0$ and band $-R/2<=a<b<=R/2$.],
 [Fitted per run],[Incident profile away from prescribed stations, positive shear amplitude $alpha$, slip speed $V_s$ and opposed speed amplitude $W$.])
#caption[Table 2.][The common density is the upper upstream density. The two upper layers have identical thermal parameters. The pressure inside the constitutive law can vary with the gas loading. The offset is fixed in Sections 3–6 and chosen once in Section 8.]

Set $p_0=1/gamma$, $d=2(N^2-1)/(gamma+1)$, $p_1=p_0+d$. We require $sigma/R<p_0$. Put
$ P=p_0+pi, quad K=lambda P+(lambda+1)d/2, quad
 r=K/(K-d), quad J=(lambda-1)/(lambda+1), $
$ V=1+r, quad B=2(b-a) rho V, quad E=2T(b-a). $
The common upper law gives specific energy $((p+pi)/(lambda-1)+pi)/rho_j+q_0$ at density $rho_j=rho r^j$ for $j=0,1$. The dimensionless stability conditions included in our solution class are
$ T k<=nu, quad 10 T alpha<=J^2, quad 10 T k alpha<=P/rho. $

Under these conditions the WP 34 construction supplies the mass, momentum, total energy, deformation and internal energy balances, including face terms, on moving subbands. It is these explicit solutions that witness a pass. We do not require a general well-posedness theorem to interpret the tests.

#sc(3,"Removing an unobserved gas profile")

Set $I=(-2-R,0]$ and $y_*=-1/2$. Let $A$ be any set of stations containing $y_*$ and $C=overline(A)$. A trial fixes a positive $C^2$ function $f$ and a boost $v$ such that
$ f'(y_*)=-omega/N, quad
 (N f(y_*)+v_1)^2+v_2^2+v_3^2=M^2 f(y_*)^2. $
The fitted profile $g$ must agree with $f$ on a neighbourhood of every point of $A$. We call coverage full if $I without C$ has measure zero and partial otherwise. Dense stations can therefore give full coverage even when the set itself has measure zero.

Define the gas compression and shock heat factor by
$ m=((gamma+1)N^2)/((gamma-1)N^2+2), quad
 c=N (p_1-p_0 m^gamma)/(m(gamma-1)). $
For the total shock heat $H$ let
$ H_A= E c integral_(I ∩ C) f(y) dif y, quad
 s=(H-H_A)/E, quad
 U=2 sqrt(K) (P+d-P r^lambda)/(r(lambda-1)). $
Here $U>0$ is the combined shock heat flux of the two upper layers at unit upstream density. The heat is measured relative to isentropic compression, a convention also used in studies of shock thermalization #link("https://arxiv.org/abs/astro-ph/0305164")[[2]].

#lead[Lemma 1.][The total $H$ can be attained at density $rho$ precisely when $s>0$ and
$ rho in cases({(U/s)^2} & "for full coverage", ((U/s)^2,infinity) & "for partial coverage".) $]

#proof[The upper normal mass flux scales as $sqrt(rho K)$ and specific excess scales as $1/rho$. Hence $H/E=c integral_I g(y) dif y+U/sqrt(rho)$. On $C$ continuity fixes $g$. For full coverage there is no remaining gas mass. For partial coverage the unknown integral is strictly positive. WP 34 realizes every such value by multiplying $f$ by a positive smooth factor equal to one near the prescribed stations. Thus $s=U/sqrt(rho)$ in the full case and $s>U/sqrt(rho)$ in the partial case. Squaring the positive quantities gives the assertion.]

The inequality for partial coverage is strict even for just one station. No lower bound on the radius of the neighbourhood of agreement is specified.

#sc(4,"The drive and the load")

The other four requested heat integrals are drag $D$, liquid shear $F$, solid shear $S$ and slip $L$. Their expressions in the curved family are
$ D=B(1-exp(-2T))W^2, quad F=B nu T alpha^2/3, $
$ S=7 B(nu T-k T^2/2) alpha^2/3, quad L=B nu T alpha V_s . $
Write $ell=300 T F/(2(b-a))$. We call the data aligned at $(nu,k)$ if
$ D,F,L>0, quad 7F<=2S, quad S<7F, quad 2nu(7F-S)=7k T F . $

#lead[Theorem 2.][For the fixed upper law let $cal(H)$ be the thermal density set in Lemma 1, declared empty if $s<=0$. The set of admissible densities for all five readings is empty if alignment fails. Otherwise it is exactly
$ cal(D)=cal(H) ∩ [ell/(V nu J^4), (V nu P^2)/(ell k^2)] . $]

#proof[Subtract the expression for $S$ from $7F$ to get the alignment equation. Under that equation and positivity, $7F<=2S$ is equivalent to $T k<=nu$. Next solve for the positive amplitudes
$ alpha=sqrt((3 F)/(B nu T)), quad
 W=sqrt(D/(B(1-exp(-2T)))), quad V_s=L/(B nu T alpha). $
Substitute $alpha$ into the remaining two stability tests on page 2. Squaring gives
$ 300 T F<=B nu J^4, quad 300 T F k^2<= B nu P^2/rho^2. $
Substitute $B=2(b-a)rho V$ to obtain the interval. Conversely these amplitudes reproduce all four readings, including $S$ by alignment. Lemma 1 supplies the gas profile. The construction with these parameters has the required weak balances and calibration.]

#caption[Why two sides?][As density increases, the shear amplitude needed to reproduce $F$ decreases as $rho^(-1/2)$. This improves the stretch test. The allowable load in the third test decreases even faster, as $rho^(-1)$, giving a finite upper endpoint.]

#sc(5,"One test density for a whole family")

Index the trials by an arbitrary nonempty set. In the fixed-law problem the pressure offset, viscosity and spring constant have already been chosen. For each trial put
$ h_i=(V_i nu P_i^2)/(ell_i k^2), quad
 b_i^*=cases(min(h_i,(U_i/s_i)^2) & "for full coverage", h_i & "for partial coverage".) $
Discard the family as infeasible if any row fails alignment or has $s_i<=0$. Otherwise the $b_i^*$ are positive and $b^*=inf_i b_i^*$ exists.

#lead[Theorem 3.][A common density exists if and only if $b^* in cal(D)_i$ for every $i$. If an index $j$ attains the smallest ceiling, it suffices to test the pairs $(j,i)$ including $(j,j)$. For a finite family, common feasibility is equivalent to feasibility of every pair, including the diagonal.]

#proof[If $rho in cal(D)_i$ and $rho<=z<=b_i^*$, then $z in cal(D)_i$. This follows from the endpoint types in Theorem 2. With full coverage the only possibility is $z=rho$. If $rho$ works for all trials, then $rho<=b^*$, so $b^*$ works for each. Conversely the test supplies a common value. For a pivot $j$ a density for $(j,i)$ lies below $b_j^*$ and can be raised to it inside $cal(D)_i$. In a nonempty finite family a minimum is attained. The empty family admits any positive density.]

This is the one-dimensional finite intersection principle for convex sets #link("https://www.csun.edu/~ctoth/Handbook/chap4.pdf")[[3]]. The density formula adds a direct witness with a strict endpoint test. Once the ceilings are known, searching for a minimum and testing that one value both take linear time in the number of rows, counting exact scalar tests.

== A second pivot rule

If one trial has full coverage, its thermal density is forced. All pairs with this trial must agree on that value. This argument applies to infinite families too. Without an attained ceiling the infimum may equal an excluded lower endpoint, so checking that endpoint is essential.

#sc(6,"Why a closed endpoint changes the answer")

Return to Table 1. Fix
$ gamma=N=lambda=2, quad pi=0, quad T=R=nu=k=1, $
$ sigma=1/4, quad a=-1/2, quad b=1/2, quad xi=1/2. $
Take the constant gas template $f=1$ with zero boost and vorticity and $M=2$. For finite stations including the anchor, $H_A=0$. The upper heat capacity parameter is one and the energy origin is zero. Then $p_0=1/2$, $d=2$, $K=4$, $r=2$, $J=1/3$, $V=3$, $U=1$. Prescribe
$ D=L=1, quad F=1/4050, quad S=7/8100. $
These readings are aligned with $T k=nu$. They give $ell=1/27$. By Theorem 2 the closed load interval is $[1,81/4]$. As $E=2$, the thermal condition is $rho>4/H^2$.

#{
  let draw(y,x1,x2,c)={
    let scale=14pt
    place(top+left,dx:73pt+x1*scale,dy:y,line(length:(x2 - x1)*scale,stroke:2.2pt+c))
    place(top+left,dx:70pt+x1*scale,dy:y - 3pt,circle(radius:3pt,fill:white,stroke:1pt+c))
    place(top+left,dx:70pt+x2*scale,dy:y - 3pt,circle(radius:3pt,fill:c))
  }
  block(height:125pt,width:100%)[
    #for (i,txt) in ("Load","First","Second","Third").enumerate() {
      place(top+left,dy:7pt+25pt*i,text(size:10pt,weight:"bold",txt))
    }
    #place(top+left,dx:87pt,dy:11pt,line(length:269.5pt,stroke:2.2pt+grey))
    #for x in (1,20.25) {place(top+left,dx:70pt+x*14pt,dy:8pt,circle(radius:3pt,fill:grey))}
    #draw(36pt,4,20.25,teal)
    #draw(61pt,9,20.25,teal)
    #place(top+left,dx:353.5pt,dy:83pt,circle(radius:3pt,fill:white,stroke:1pt+rust))
    #place(top+left,dx:225pt,dy:81pt,text(size:10pt,fill:rust,[No admissible density]))
    #for (x,lab) in ((1,"1"),(4,"4"),(9,"9"),(20.25,"20.25")) {
      place(top+left,dx:73pt+14pt*x,dy:96pt,line(end:(0pt,4pt),stroke:.7pt+grey))
      place(top+left,dx:70pt+14pt*x,dy:104pt,text(size:10pt,lab))
    }
  ]
}
#caption[Figure 1.][Feasible densities in the first two trials. The third thermal threshold coincides with the greatest density allowed by the load. The open circle is excluded.]

At $rho=16$ the material contribution is $2/sqrt(16)=1/2$, leaving strictly positive gas contributions $1/2$ and $1/6$. The profiles can differ between the two runs. In a fully surveyed run choose $H=H_A+4/9$. This gives the same surplus as the third run but forces $rho=81/4$, now allowed. The numerical illustration is a substitution in Theorem 2.

#sc(7,"One scale for weak and strong shocks")

Now permit the upper pressure offset to be chosen once above a specified baseline $pi_0>=0$. The exponent, capacity parameter, energy origin, viscosity, stiffness and exchange fraction remain fixed. The family may contain arbitrarily many runs with different gas exponents and normal Mach numbers.

Use the dimensionless growth function
$ chi(d)=d^3/((1+d)sqrt(1+d)), quad d>0. $
This is asymptotic to $d^3$ at zero and to $d^(3/2)$ at infinity. Set $A=lambda(1+pi)$ for a chosen offset $pi$.

#lead[Lemma 4.][At unit upstream density the two upper layers have combined heat flux $U$ satisfying
$ (lambda+1)/(6 A sqrt(A)) chi(d)<U. $
If $pi>=1$, then $U<((lambda+1)/2) chi(d)$. The constants here are independent of the incident gas.]

#proof[The two identical upper layers and the shock estimate of WP 27 give
$ (lambda+1)d^3/(6K sqrt(K)) < U < (lambda+1)d^3/(2K sqrt(K)). $
The lower estimate uses $K<=A(1+d)$, which follows from $p_0<=1$ and $(lambda+1)/2<=lambda$. When $pi>=1$ we have $K>=1+d$, giving the upper estimate. The second constant remains valid when the pressure offset is raised further.]

== Two other uniform controls

As $1<r<(lambda+1)/(lambda-1)$, the factor $V$ is uniformly bounded by $1+1/J$. Consequently the first load test in Section 4 bounds $ell$ across all experiments at fixed density. This gives a necessary condition even if the gas stations cover the whole section.

A coarser check, proved separately in #mono[ImpactRangeLoss], bounds each upper heat by half the pressure rise times the velocity drop. For identical layers this gives $U<d^2/sqrt(K)<d sqrt(d)$. It captures strong-shock growth but loses the weak-shock scale. The cubic estimate is what allows both regimes to enter the same criterion.

#sc(8,"An exact uniform criterion")

Assume every run has partial gas coverage. The gap in each transverse section can be arbitrarily small. Keep the constants from Section 7, including $k$, fixed across the family. The offset and density are chosen together. All estimates concern exact data.

#lead[Theorem 5.][The whole family is realizable with one $pi>=pi_0$ and one $rho>0$ if and only if all three conditions hold.
+ Every row is aligned.
+ $ell_i <= L_0$ for all $i$ and some finite $L_0$.
+ There is $delta>0$ such that $s_i >= delta chi(d_i)$ for all $i$.]

#proof[For necessity take the common material. Alignment follows from Theorem 2 and the load bound follows from $ell_i<=rho V_i nu J^4$. Lemmas 1 and 4 give a positive common margin
$ delta=(lambda+1)/(6 A sqrt(A) sqrt(rho)). $
This necessity also holds under full coverage.

For sufficiency first choose any $rho>0$ with
$ rho nu J^4 >= L_0, quad delta sqrt(rho)>=(lambda+1)/2. $
Next set $pi=pi_0+1+rho k J^2$. For every trial we have $P_i/rho>=k J^2$ and $V_i>=1$. Thus
$ ell_i<=rho V_i nu J^4, quad
 rho ell_i k^2<= V_i nu P_i^2. $
The upper estimate in Lemma 4 gives $U_i<s_i sqrt(rho)$. Partial coverage allows the surplus beyond the upper material contribution to be supplied by the gas. Apply Theorem 2 to each trial with the same two chosen parameters.]

== Why the coverage assumption matters

For a fully surveyed section the surplus fixes a precise material contribution. Increasing the density to pass the load test can destroy this equality. In that case Theorem 3 still applies at any chosen offset. The converse direction of Theorem 5 uses the freedom to fit the missing part of each profile.

The construction gives a sufficient value for the offset. Minimizing it would be a different optimization problem.

#sc(9,"What finite experiments can miss")

For finite families with partial coverage, positive surpluses give a positive minimum of $s_i/chi(d_i)$, and the loads have a common upper bound. Both conditions are vacuous for the empty family. Theorem 5 reduces to alignment and positive surplus in every trial.

#lead[Corollary 6.][If $nu$ is specified and $k>0$ may be chosen once for a finite family with partial coverage, replace alignment by
$ D_i,F_i,L_i>0, quad 7F_i<=2S_i, quad S_i<7F_i $
and require equality across trials of the observable
$ q_i=(7F_i-S_i)/(T_i F_i). $
Together with $s_i>0$ these are necessary and sufficient.]

#proof[The alignment equation is $q_i=7k/(2nu)$. For a nonempty family the common reading $q$ is positive and determines $k=2nu q/7$. For the empty family any positive value works. Apply the finite criterion above.]

== A sequence with no common material

Start from a fixed aligned trial with partial coverage. Retain its four other heat readings, stations, incident gas and geometry. Change only the shock heat, for $n=0,1,2,...$, to
$ H_n=H_A+E/(n+1). $

#lead[Proposition 7.][Every finite selection of this sequence has a common material at the given stiffness. There is no single finite density and offset for the entire sequence, even if the positive stiffness may be chosen.]

#proof[The surpluses $s_n=1/(n+1)$ are positive, so the finite criterion applies. But $d>0$ is constant, and hence $s_n/chi(d)$ tends to zero. This contradicts the last necessary condition of Theorem 5 independently of the stiffness.]

The failure concerns a pressure offset that can change when the selected set changes. It does not contradict the fixed-law pair test of Section 5. At a fixed offset and fixed gas state the thermal thresholds would eventually rise above the mechanical ceiling.

#sc(10,"From prescribed stations to complete runs")

A trial so far has specified a calibrated template and a boost. One can instead give the instrument locations as a finite set, the laboratory Mach number $M>=0$, the signed vorticity $omega$ and the two transverse boost components $v_2,v_3$. At each station require the same profile value as at the anchor. The common value, the longitudinal boost and the rest of the profile are free. Retain the band, pressure and duration assumptions of Section 2.

#lead[Theorem 8.][With a common pressure offset chosen above the baseline, the family is realizable at the given $nu,k,xi$ if and only if each row is aligned and obeys
$ M=0 ==> v_2=v_3=0, $
and there exist $L_0$ finite and $delta>0$ with
$ ell_i<=L_0, quad H_i/E_i>=delta chi(d_i) quad "for all" i. $
For a finite family these last two tests reduce to $H_i>0$ for every row.]

#proof[At zero laboratory Mach number the sum of squares in Section 3 forces both transverse components to vanish. Otherwise choose the anchor speed large enough that its product with $M$ exceeds the transverse boost magnitude. The longitudinal boost supplies the remaining component. At $M=0$ it cancels the incident velocity. A smooth localized modification at the anchor fits the derivative without changing any prescribed value, by the calibration construction of WP 34.

The closure of a finite set with the anchor adjoined has zero transverse measure. Thus coverage is partial and $H_A=0$. The fixed-profile surpluses become $H_i/E_i$. Apply Theorem 5 and, for a finite family, Section 9. The converse follows from the same calibration identity and the necessity in Theorem 5.]

== Domain of the conclusion

The incident normal Mach number $N$ must exceed one. Small laboratory Mach numbers refer to the chosen frame. Neither the positions of the sheet and shock nor the constitutive responses away from this construction are arbitrary. A common fit allows different drive amplitudes. The result does not show that one manufactured specimen or one contact law with every physical coefficient fixed will realize the entire family.

#sc(11,"Proof record and related work")

The declaration index is #mono[records/ensemble/claims.tsv]. The following module names share the prefix #mono[ImpactRange] and use the namespace #mono[Kasumi.Impact.Atlas.Realization].

#tbl((1.15fr,1.65fr,1.8fr), [Result],[Files],[Key statements],
  [Lemma 1],[Trial, Requirements, DensitySet],[#mono[thermal] and #mono[heatDensities_iff]],
  [Theorem 2],[Stiffness, Margins, Densities],[#mono[density_set] and #mono[interval]],
  [Theorem 3],[Ceiling, Pivot],[#mono[common_iff], #mono[test_full] and #mono[finite_pair]],
  [Lemma 4],[Growth, Bounds, Loss],[#mono[comparison_below], #mono[comparison_above]],
  [Theorem 5],[Uniform, Coalition, Campaign],[#mono[uniform_campaign]],
  [Cor. 6 and Prop. 7],[Families, Noncompact],[#mono[choose_spring] and #mono[infinite_failure]],
  [Theorem 8],[Plan, Ensemble],[#mono[all_runs], #mono[finite_runs]])
#caption[Table 3.][The root module imports the solution construction as well as the density tests. Section 6 and the operation count in Section 5 are illustrations outside the Lean statement list.]

From #mono[research] with the pinned Lean 4.19.0 and mathlib project, run
#block(fill:tint,inset:9pt,width:100%)[
#raw("python3 -B verify.py ensemble --list\npython3 -B verify.py ensemble\npython3 -B check_records.py",block:true)]
The recorded closure has 687 modules. The axiom audit includes 5,085 named results. Kernel replay checks 8,528 theorems including generated declarations. The last command checks the saved records without rerunning the proofs.

== Context

Multi-experiment identification #link("https://arxiv.org/abs/2011.10868")[[1]] asks which parameters can be determined. Here one first has to decide whether a given set of heat readings can arise at all. The thermal convention #link("https://arxiv.org/abs/astro-ph/0305164")[[2]] and the finite intersection argument #link("https://www.csun.edu/~ctoth/Handbook/chap4.pdf")[[3]] have precedents. The model-specific step is to calculate the density sets and prove a uniform condition with a single offset. No priority claim is made.

#tight[
#ref(1)[A. Ovchinnikov, A. Pillay, G. Pogudin and T. Scanlon. #link("https://doi.org/10.1137/21M1389845")[Multi-experiment parameter identifiability of ODEs and model theory]. SIAM Journal on Applied Algebra and Geometry, 2022.]
#ref(2)[D. Ryu, H. Kang, E. Hallman and T. W. Jones. #link("https://arxiv.org/abs/astro-ph/0305164")[Cosmological shock waves and their role in the large scale structure of the universe]. 2003, equation (3).]
#ref(3)[A. Holmsen and R. Wenger. #link("https://www.csun.edu/~ctoth/Handbook/chap4.pdf")[Helly-type theorems and geometric transversals]. Handbook of Discrete and Computational Geometry, third edition, 2017, Theorem 4.1.1.]
]
