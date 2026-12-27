#import "style.typ": *
#show: paper.with(
  id:"WP 19",
  title:"A smaller flux error can cost the last bit of a drag contribution",
  short:"One-face rounding in a pressure correction",
  date:"28 December 2026",
)
#set par(leading:6.05pt,spacing:7.6pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4.5pt),..body))
#let dec(x)=text(font:"DejaVu Sans Mono",size:8.4pt,x)
#label[Abstract] \
We exhibit two pairs of nearest binary64 writes on the same graph of 116 tetrahedra. In each pair one shared face changes by $2^(-59)$. The weighted squared error in the full correction decreases. So does every strictly convex symmetric measure of the cell imbalance. Yet in one pair the exactly accumulated streamwise reaction term, rounded once, moves from the correct word to its predecessor. In the other pair the signed error reverses and grows more than tenfold in magnitude, with no change in the final word. A tree routing and two inexact potentials suffice to certify the signs without a reference pressure solve. We give Lean proofs on integer tables and an independent exact reconstruction from the archived quadratic fields.

#mini[Keywords #h(4pt) Pressure projection · Flux reconstruction · Weak drag · Rounding · Lean]

= 1#h(.65em)Which accuracy test should decide a write?

A conservative correction is often computed in two stages. One first stores the corrected face flux. One then subtracts the original flux to obtain the change to apply to a velocity field. At a rounding midpoint both neighboring numbers qualify as nearest. Which should be installed if the output of interest is a force?

#lead[Counterexample.][On a single fixed mesh, choosing the closer correction and making the residuals more equal can invalidate a previously correct final rounding. Even an exact energy norm and every finite $ell_p$ residual norm with $p>1$ can agree on the wrong choice.]

#tbl((1.25fr,1.23fr,1.25fr,1.05fr),
  [Write pair], [Flux loss $times 10^32$], [Signed error $times 10^18$], [Final word],
  [3 → 2 · face 65], [6.5542 → 6.5466], [$-1.058$ → $-1.198$], [correct → low],
  [20 → 28 · face 156], [6.5520 → 6.5511], [$-0.058$ → $+0.597$], [both correct],
)
#caption[Table 1.][Rounded summaries of two exact comparisons. Face numbers are zero-based in the archive. A word is low by one spacing at the target. The two rows change different faces.]

== Scope of the experiment

The observable is the linear contribution of the applied lowest-order Raviart–Thomas correction to a weak convective reaction. The quadratic velocity, geometry, force test and positive face weights stay fixed. No nonlinear iteration follows a changed write. The cells are deliberately coarse. The discrepancies are small in absolute terms and provide no evidence of a material change in the total drag on a real body. They distinguish two numerical decisions that coincide on many ordinary tests.

#v(8pt)
#block(width:100%,height:106pt,fill:rgb("#f4f7f7"),radius:4pt)[
  #let at(x,y,body)=place(top+left,dx:x*1pt,dy:y*1pt,body)
  #let mx(v)=243+625*v
  #let dotAt(v,y,c) = at(mx(v)-3,y - 3,circle(radius:3pt,fill:c))
  #let mark(x,y,txt,c:grey)=at(x,y,text(size:9.3pt,fill:c,txt))
  #at(243,18,line(start:(0pt,0pt),end:(0pt,79pt),stroke:(paint:grey,thickness:.6pt,dash:"dashed")))
  #mark(177,5,[Rounds low],c:rust)
  #mark(254,5,[Rounds correctly],c:teal)
  #for (y,t,i,j) in ((33,[3 → 2],.01810765532,-.00203924007),
                    (56,[20 → 28],.16221347152,.25662198349),
                    (79,[Even → away],-.17052798893,.17092290326)) {
    mark(9,y - 6,t,c:ink)
    at(118,y,line(length:312.5pt,stroke:.5pt+rule))
    at(mx(i),y,line(end:((mx(j)-mx(i))*1pt,0pt),stroke:1.8pt+ink))
    at(mx(i)-2.5,y - 2.5,rect(width:5pt,height:5pt,fill:ink))
    dotAt(j,y,if j < 0 {rust} else {teal})
  }
  #for (x,t) in ((111,[−0.2]),(177,[−0.1]),(241,[0]),(298,[+0.1]),(360,[+0.2]),(423,[+0.3])) { mark(x,89,t) }
]
#caption[Figure 1.][Distance above the rounding midpoint in units of the local binary64 spacing. Squares denote the initial choices, discs the alternatives. Moving the point across zero changes the output word. The ideal contribution lies at $+0.17055$. The third row changes two faces.]

#set par(leading:7.1pt,spacing:9pt)
#set text(size:11.55pt)
#linebreak-section(2)[The two fluxes that enter a correction]

Let $H$ be the incidence matrix from oriented faces to volume elements, with outward flow positive. Interior faces contribute with opposite signs. A boundary face has one entry. The free columns $B$ include interior faces and outlets, and $F$ indexes these columns. One may append the negative row sum to form a graph with a single exterior vertex. A constraint on that row is redundant. We omit it from all cell diagnostics. Each component has an outlet.

For positive diagonal $W$ set $R=W^(-1)$ and $J=W B^top$. Use the inner product $⟨a,b⟩_R = a^top R b$. For a full flux $x$, define
$ d_*(x)=arg min_(B d = -H x) norm(d)_R^2
     = -J(B J)^(-1) H x. $
The outlet condition gives full row rank for the reduced matrix. The rightmost expression meets the constraint and is $R$-orthogonal to $ker B$, proving existence and uniqueness. The archived weights are the stored values obtained from $(D+1) A_f^2 \/ sum_(K in cal(N)(f)) V_K$ over adjacent cells in dimension $D$, with area $A_f$ and cell volume $V_K$. All later comparisons keep those stored coefficients.

== Three comparisons

The stored predictor is $r$ and the stored face result is $v$, with prescribed entries unchanged. On the free faces set $t=v_F-r_F$ in real arithmetic. A binary64 subtraction actually installs $w$, a rounded value of $t$. Let $g$ be the exact integrated face flux of the frozen quadratic data, including prescribed faces. For a fixed linear load $ell$, compare
#tbl((1.05fr,1.62fr,2.05fr),
  [Stage],[Signed error],[Source of the comparison],
  [Face array],[$ell^top (t-d_*(r))$],[Stored predictor and exact difference],
  [Installed],[$ell^top (w-d_*(r))$],[Actual subtraction, same predictor],
  [Reintegrated],[$ell^top (w-d_*(g))$],[Exact face moments, same write],
)
#caption[Table 2.][The first change is $ell^top (w-t)$. The second is $ell^top (d_*(r)-d_*(g))$, independent of the write. Consequently a sign classification can change when the target changes.]

== The output

On a reference simplex let $a_i$ be the vertex opposite local face $i$, $xi$ the reference point, $U$ a pulled-back component of velocity and $chi$ the quadratic nodal test for the stationary body. A unit outward correction has reference field $(D-1)! (xi-a_i)$. The skew convective reaction assigns it the coefficient
$ -((D-1)!)/2 integral_(hat(K)) (chi (xi-a_i) dot nabla U - U (xi-a_i) dot nabla chi) thin dif xi. $
Assembly includes the face sign. Piola transformation cancels the Jacobian factors. The test vanishes on the outlet. This isolates the linear face term with all other terms held fixed. A zero-normal lift of interior divergence, the viscous part, pressure forces and any boundary contribution independent of this correction cancel when the two reactions are subtracted. The dimensionless results use the force scale $rho U_0^2 H_0^(D-1)$, per unit depth in two dimensions.

#linebreak-section(3)[Computing a bound without the exact solve]

Write $u=x_F$ and $b=-H x + B u$. We seek the total free flux $s=u+d_*(x)$ so that $B s=b$. Let $p$ be any trial potential, $q=u-J p$, $r_0=B q-b$, and choose $h$ with $B h=r_0$. Route each leaf imbalance through its parent edge on a tree rooted at the exterior. Summing at the parent and deleting the leaf gives $h$ without solving the weighted system. The same construction applies to the auxiliary loads below.

Let $Q=J (B J)^(-1) B$. This is the $R$-orthogonal projector onto the range of $J$. We have $s=q-Q h$ since this is feasible and its difference from $u$ lies in that range. The inverse is for the argument only.

#lead[Proposition 1.][For any candidate $y$ and load $ell$, let $z$ be an approximate dual potential and select $m$ with $B m=B(W ell-J z)$. Then
$ abs(2(ell^top (y-s)-ell^top (y-q)-z^top r_0)-⟨h,m⟩_R)
  <= norm(h)_R norm(m)_R . $]

#proof[Subtracting the explicit terms leaves $⟨Q h,W ell-J z⟩_R=⟨Q h,m⟩_R$, since the difference of the second arguments lies in $ker B$. The map $2Q-I$ is an isometry. Apply Cauchy–Schwarz to $⟨(2Q-I)h,m⟩_R$.]

== A shared set of responses

Choose trial potentials $z_b,z_v$ and route $B k=b-B J z_b$ and $B j=B y-b-B J z_v$. Put $e=y-q$. Every row of the next table has the form $T=C+⟨Q h,a⟩_R$.

#tbl((1.75fr,2.1fr,.85fr),
  [Quantity $T$], [Explicit part $C$], [Response $a$],
  [$norm(y)_R^2-norm(s)_R^2$],[$norm(y)_R^2-norm(q)_R^2+2z_b^top r_0$],[$h+2k$],
  [$norm(y-s)_R^2$],[$norm(e)_R^2+2z_v^top r_0$],[$2j-h$],
  [$ell^top (y-s)$],[$ell^top e+z^top r_0$],[$m$],
)
#caption[Table 3.][Expand $s=q-Q h$, use $B Q h=r_0$ and $⟨Q h,Q h⟩_R=⟨Q h,h⟩_R$. In the second row $B e=B y-b-r_0$ accounts for the minus sign in the last column.]

For any linear combination within one record, combine both right columns before taking the norm. This requires only the Gram matrix of the routed vectors, including $h$. The implementation pairs exactly equal and opposite responses before accumulating bounds, encloses each scaled inner product with integers, then takes a ceiling integer square root. Subtraction rounding adds the exactly known offset $ell^top (w-t)$ to a linear reading. To include the input quadrature, start a new record with origin $g$ and candidate $g_F+w$.

== Using the interval

For each real dot product the paired endpoints are compared before any decimal conversion. An interval wholly above or below zero gives a strict sign. Subtract the error interval from the exact written dot product, reversing the endpoints, to recover an interval for the ideal contribution. A unique output word follows only if both endpoints round to it. This is independent of whether a pressure iteration was stopped early. A poor candidate can produce an inconclusive interval.

#linebreak-section(4)[How the signs are certified in Lean]

For the reintegrated target we can translate the unknown by $g_F$. Work with corrections alone, with origin zero, right-hand side $-H g$ and candidate $w$. This makes the ideal correction the unique feasible vector of minimum $R$-norm. For a stored predictor the original variables on page 3 give the corresponding comparison.

== An integer check with no inverse

Use integers for $W$, the potentials and load, and the fluxes, in units of $1/L$, $1/P$ and $1/(L P)$ respectively. We have $P=2^192 dot 2 (D+4)!$ and $L=2^51$ for the two planar records or $2^53$ for the cube on page 5. Scaling does not change feasibility or the minimizer when all rows and units are converted consistently. The following quantities are now in lattice units.

Set $A=ell^top (y-q)+z^top B h$. Test positivity of all integer weights and the two integer conservation equations for $h,m$. For $E=ell^top (y-s)$,
$ (E-A)^2=⟨Q h,m⟩_R^2 <= (sum_i h_i^2)(sum_i m_i^2)=:M. $
Indeed $Q$ is a contraction and every integer weight is at least one. Thus $A>0$ and $M<A^2$ certify a positive error. For a different write add the exact dot product of its displacement with $ell$ to $A$ and repeat the sign test. These are strict comparisons of integers. The factor to recover dimensionless errors is $1/(L P^2)$.

#lead[Implementation boundary.][The Lean sign tests intentionally permit a wider interval than the Gram calculation. Each certificate supplies trial potentials and routings. Their construction by a sparse solver, refinement or any other algorithm is irrelevant to the checked implications.]

== The 40-triangle record

For `drag` the proof also binds the graph data to integral definitions. The table has 118 quadratic nodes, 79 faces and 45 free columns. Coordinates are multiplied by $2^107$, velocity by $2^56$. On each oriented edge a quadratic velocity times a linear tangent is cubic, so endpoint and midpoint values with Simpson weights integrate it exactly. The product scale is $2^163$. Signed sums give all 40 demands. The proof checks matching traces, orientation inequalities, stationary body data and the vanishing outlet test.

Inside each reference triangle the integrand on page 2 has degree at most four. Its highest homogeneous terms cancel in the skew difference. Integrating the remaining polynomial proves the stored coefficient identity after division by $480 dot 2^56$. Superposition proves it for every free correction. The resulting force sign theorem refers to those integrals, with the stored weights as coefficients. For the three-dimensional witness we instead start Lean at the graph tables and verify the transfer from geometry independently.

#linebreak-section(5)[All nearest choices on one tetrahedral graph]

The archived `cube-x` channel has unit width, height and length. A stationary cube of side $0.6$ is centered at $(0.5,0.53,0.5)$. The approach speed and density are one, the kinematic viscosity is $0.05$. The tetrahedra give 116 cell rows and one exterior row, 200 free and 70 prescribed faces. We compare only to $d=d_*(g)$ on this page and the next two pages. Write
$ a(w)=ell_x^top (w-d), quad L(w)=norm(w-d)_R^2, quad c(w)=B w+H g. $
Here $L$ denotes the loss in the original stored weights. In `CaseForceParadox` it is $2^53$ times `loss` because that definition retains the integer weights.

== Encoding the alternatives

A faithful write is an exact value if representable, or either adjacent finite binary64 value bracketing the exact difference. A nearest write minimizes distance. Eleven free differences are inexact and seven of them are midpoints. For nearest writes start at ties-to-even and use a set bit to switch the corresponding midpoint to its other neighbor.

#tbl((1.45fr,auto,auto,auto,auto,auto,auto,auto),
  [Bit weight], [1], [2], [4], [8], [16], [32], [64],
  [Free index], [41], [69], [85], [114], [125], [161], [164],
  [Archive face], [65], [99], [118], [156], [170], [220], [223],
)
#caption[Table 4.][Indices start at zero. The remaining four inexact differences have free indices 2, 55, 61 and 173. Nearest rounding fixes all four.]

#lead[Theorem 1.][The 2,048 faithful fields have the same three largest absolute cell imbalances, in the same strict order, on cells 77, 24 and 75. Of the 128 nearest fields, 44 have $a>0$ and 84 have $a<0$. Uniform ties-away has code 6. It uniquely minimizes $abs(a)$ among nearest fields, and
$ a(w_0)<0<a(w_6), quad 908 < abs(a(w_0))/abs(a(w_6)) < 909. $]

#proof[The kernel checks the significands, spacings and representability of each endpoint. Independent binary choices cover the faithful fields bijectively. For each cell an envelope accumulates the possible changes of its incident faces. The three leaders are fixed and every other upper bound lies below the third. A seven-bit enumeration combines exact load differences with the signed enclosure at the base write. Its strict comparisons establish the counts and unique minimum. See `cube_reversal` and `uniform_reversal`.]

The three magnitudes are approximately $(2.53256,1.66994,1.57437) times 10^(-16)$. Ties-away is specific to this objective and record. The independent rational check finds four faithful fields with still smaller absolute error. None is nearest.

== A useful distinction between policies and masks

The uniform change from even to away switches exactly two midpoint indices, 69 and 85, independently of the computed residuals. Codes 3 and 2 below use the other neighbor at indices 41 and 69, or at 69 alone. Codes 20 and 28 use indices 85 and 125, or those two plus 114. These are admissible per-face nearest choices. They do not describe four globally uniform hardware rounding modes.

#linebreak-section(6)[One transfer improves every symmetric convex test]

Let $x=c(w_i)$ and $y=c(w_j)$ for one of the ordered pairs below. Both choices are nearest on every face. In both cases $w_j-w_i$ vanishes except for a single entry of $2^(-59)$.

#tbl((1fr,1.2fr,1.4fr,1fr,1fr),
  [Codes $i$ → $j$],[Free face],[Changed cells],[Both signs],[Mixing $theta$],
  [3 → 2],[41],[57 and 105],[positive],[0.017336],
  [20 → 28],[114],[69 and 111],[negative],[0.106591],
)
#caption[Table 5.][The flux step adds to the first cell and subtracts from the second. Fractions in the last column are rounded for display. Both pairs use face-dependent choices at ties.]

#lead[Theorem 2.][For either row $L(w_j)<L(w_i)$. Every convex function $F$ on $RR^116$ invariant under coordinate permutations satisfies $F(y)<=F(x)$, strictly for strictly convex $F$. We have $norm(y)_1=norm(x)_1$, $norm(y)_infinity=norm(x)_infinity$, and
$ sum_k abs(y_k)^p < sum_k abs(x_k)^p quad "for every real" p>1. $]

#proof[For the listed cells $r,s$, integer incidence calculations give $x_r<y_r<y_s<x_s$ with the same sign and the same sum. Write $tau$ for the swap. Then
$ y=(1-theta)x+theta tau x, quad theta=(y_r-x_r)/(x_s-x_r) in (0,1/2). $
Convexity and symmetry give the inequalities. Strict convexity applies because $x eq.not tau x$. This is the classical two-coordinate majorization argument. The same sign gives equality for the absolute sum. The maximum follows from Theorem 1.

For the weighted loss, a refined integer potential and routing yield a trial correction $q$ for the same minimizer $d=q-Q h$. Bound $10^53 norm(w-q)_R^2$ between a sum of 200 integer floors and that sum plus 200. The routing gives $10^53 norm(Q h)_R^2<=5 dot 10^(-17)$ after conversion to the stored units. Cauchy–Schwarz bounds the cross term. The resulting disjoint intervals imply both strict comparisons.]

#tbl((1fr,1.7fr,1.7fr),
  [Codes],[Before, $10^32 L$],[After, $10^32 L$],
  [3 → 2],[$(6.55422910,6.55422911)$],[$(6.54662178,6.54662179)$],
  [20 → 28],[$(6.55199763,6.55199764)$],[$(6.55114506,6.55114507)$],
)
#caption[Table 6.][Widened from `bit_loss` and `pair_loss`. The convex comparison uses signed net fluxes per cell. Division by unequal volumes changes the comparison and is outside the claim.]

== A countercheck on volume normalization

Divide each residual by its own cell volume before summing absolute values. In the independent rational check this unweighted sum of absolute mean divergences *increases* by about $9.9465 times 10^(-17)$ for 3 → 2 and $8.5508 times 10^(-17)$ for 20 → 28. Only two terms need recomputing. For example both cells in 3 → 2 have positive imbalance. Moving $2^(-59)$ from the larger cell to the smaller one adds $2^(-59)(1/V_57-1/V_105)>0$. Weighting those means by the volumes gives the unchanged absolute flux sum again.

#linebreak-section(7)[The two consequences for the force]

Let $T=ell_x^top d$, $T_i=ell_x^top w_i$, $u=2^(-57)$, and $b=8852406848632217 u$. In binary64 $b$ is `0x1.f7337959eb599p-5`. The gap to its predecessor is $u$. The final rounding in this section is nearest after *one exact dot product*. It makes no assumption about the reduction order of a floating-point implementation.

#lead[Theorem 3.][The ideal $T$ and $T_3,T_20,T_28$ all round strictly to $b$. The result for $T_2$ is $b-u$. Although $abs(a(w_2))>abs(a(w_3))$, both errors are negative. The other pair satisfies $a(w_20)<0<a(w_28)$ and $abs(a(w_28))>10 abs(a(w_20))$.]

#tbl((1.05fr,1.55fr,1.6fr,1.05fr),
  [Field],[Error $times 10^18$],[Offset from midpoint in $u$],[Word],
  [Ideal],[$0$],[$+0.17054729$],[$b$],
  [3],[$-1.05776242$],[$+0.01810766$],[$b$],
  [2],[$-1.19755959$],[$-0.00203924$],[$b-u$],
  [20],[$-0.05782746$],[$+0.16221347$],[$b$],
  [28],[$+0.59726319$],[$+0.25662198$],[$b$],
  [0 · even],[$-2.36668515$],[$-0.17052799$],[$b-u$],
  [6 · away],[$+0.00260637$],[$+0.17092290$],[$b$],
)
#caption[Table 7.][Independent rational evaluation, rounded here. The midpoint is $b-u/2$. A negative force error need not cross that midpoint. The code pairs differ in this respect.]

#proof[Write $T=T_i-a(w_i)$. Enclose $a(w_i)$ by the integer test and subtract its endpoints from the exactly accumulated $T_i$. For $T$ the entire interval lies strictly between $b-u/2$ and $b+u/2$. For the writes compare the integer numerators directly. Finite values are $m 2^e$ with integers $abs(m)<2^53$ and $-1074<=e<=971$. In this binade the magnitude forces an integer multiple of $u$, proving adjacency. The sign and magnitude comparisons use the same signed intervals.]

== Any positive ratio for a direction chosen after the writes

Include the transverse component in two error vectors $v_20,v_28 in RR^2$. The rational intervals prove their determinant excludes zero. Given any $K>0$, take a unit normal to $v_28+K v_20$ oriented so its dot product with $v_20$ is negative. The other reading is positive and has exactly $K$ times the magnitude. The direction depends on $K$. This result makes no claim of unbounded absolute error or arbitrary amplification in a fixed direction.

== An independent count

The exact solve gives the ideal final $x$ word on 70 of 128 nearest fields and 1,505 of 2,048 faithful fields. These are counts of fields, with no probability weights. For 3 → 2 the error magnitude ratio is about 1.13216 and for 20 → 28 about 10.32837. The midpoint figure on page 1 uses these exact dot products. The counts of final words and the decimal ratios are external numerical checks. The strict comparisons and adjacency are kernel results.

#linebreak-section(8)[How many ties must change?]

An exhaustive census is useful on seven ties. On a large mesh one can instead certify the smallest number of changes that can affect the reported word. The same calculation applies to a signed linear combination of the force components. Keep the control volume graph, exact target, and coefficients fixed.

== Sharp bounds at every budget

Suppose the installed $w$ uses a nearest value on each face. For each midpoint $i$ let $w'_i$ be the other choice and $delta_i=ell_i (w'_i-w_i)$. Include any positive unit conversion in $ell$. With original dot product $T_0$, a set $S$ of switches gives exactly
$ T(S)=T_0+sum_(i in S) delta_i. $
Sort the positive changes in decreasing order and the negative changes in increasing order. For each budget $k$ take at most the first $k$ of each list, obtaining the two separate selections $P_k,N_k$.

#lead[Proposition 2.][For every interval $C$, all switches of at most $k$ faces satisfy $T(S) in C$ if and only if both $T(N_k)$ and $T(P_k)$ lie in $C$. Either endpoint outside $C$ supplies an explicit failing set.]

#proof[Discard negative changes to bound a sum from above. If there are fewer than $k$ selected positive changes, complete the selection until the budget or the list runs out. Replacing a selected change by a larger unselected one can only increase the sum. Thus $T(P_k)$ is the maximum. Apply the same argument after negating the changes for the minimum. Both extrema are attainable. Intervals contain everything between any two included points.]

A second certificate uses any threshold $s>=0$. Every selected sum is at most $k s+sum_i max(delta_i-s,0)$. Equality holds for a cutoff separating the last selected value from the first omitted one. Take $s=0$ if positive changes run out and the largest positive change for budget zero, or zero if none exists. This yields a linear-time check of a proposed maximum. The Lean theorem `Budget.optimal` proves both extrema of this primal and dual description are attained.

== Two distinct decisions

Take $C$ to be the rounding cell of the original word. Use the exact midpoints to its two neighbors, with ties assigned by significand parity. At a power of two the two spacings may differ. The implementation also distinguishes signed zeros and can abstain near overflow. Test increasing budgets by binary search. Sorting $t$ ties costs $O(t log t)$ comparisons and storage is linear. All prefix sums are exact.

For a strict sign reversal let the ideal term lie in $[a,b]$ with $T_0<a$. A reversal is impossible at budget $k$ if $T(P_k)<=a$ and certain to be attainable if $T(P_k)>b$. Exchange sides for $T_0>b$. A discrepancy between the two first crossing budgets leaves the minimum unresolved.

#lead[From the archived even write.][For the cube’s $x$ term the first word change needs one face, for instance 223. Reversing the sign of the error before final rounding needs two faces, for instance 223 and 118. The software checks these results against all 128 choices. Different components can require different masks.]

#linebreak-section(9)[The target matters even with a unique nearest write]

#tbl((1.05fr,1fr,1.25fr,1.15fr,1.2fr),
  [Record], [Load], [Face array], [Installed], [Reintegrated],
  [`drag`],[$x$],[$+3.5632$],[$-61.6830$],[$-2668.27$],
  [`cylinder`],[$3x-y$],[$+1.8330$],[$-3.6207$],[$-7818.39$],
  [`cube-x`],[$x$],[$+0.3416$],[$-1.7560$],[$-2.3667$],
  [`cube-z`],[$z$],[$-0.0338$],[$+0.0489$],[$-18.3499$],
)
#caption[Table 8.][Dimensionless signed errors from Table 2 multiplied by $10^18$. Values are approximate. The integer Gram intervals have width below $10^(-42)$ before display scaling. The last row is an additional computational example.]

== A change of reference

Take `drag`, a unit-height channel of length 1.5 with diameter 0.9 and center $(0.74,0.5)$. The approach speed is 0.375 and the kinematic viscosity 0.125. Only free index 9 has an inexact subtraction. Its nearest choices are $5485708952184267 dot 2^(-54)$ and the next larger number. The latter is even and exceeds the true difference by $2^(-55)$.

#lead[Theorem 4.][For `drag`, the unrounded difference has positive signed error against the stored predictor and negative error against the reintegrated predictor. Of the two faithful choices exactly the even one gives a negative error against the first target. Both give negative errors against the second.]

#proof[For the stored predictor the two applied errors are $B$ and $2A-B$, where $A,B$ denote the first two entries of the first row before display rounding. The integer inequalities give $B<0<A$. The reference shift is a constant for every write. Repeating the tests with the exact demands of page 4 bounds even the larger shifted error strictly below zero. See `Snapshot.two_targets`.]

== A reversal without any free tie

For `cylinder`, a diameter 0.85 centered at $(1,0.475)$ in a channel of height 1 and length 2, the height Reynolds number is 80. Of 86 free faces only index 54 rounds inexactly. The displacement is positive, one eighth of the spacing. The installed nearest choice reverses the sign of $3x-y$ relative to the face array. The other faithful choice gives $8A-7B>0$ using row two. Thus midpoints are unnecessary for an array-to-installation reversal.

These highly blocked planar channels magnify the distinction between a correction term and a design load. In `drag` the computed drag coefficient is about 7,817. In `cylinder` the backflow fraction exceeds 10%. Neither value should be read as a converged prediction.

== What the rotated cube adds

The last row uses a cube of side 0.45 at $(0.5,0.47,0.5)$ with a five-degree rotation and height Reynolds number 40. The installed error in the third component is positive relative to the stored predictor, yet negative relative to the integrated predictor. The unrounded difference against the first target also has negative error. In this case either stopping the audit before subtraction or changing the predictor conceals a reversal visible at another stage.

#linebreak-section(10)[Selection, replay and independent checks]

== How the examples were found

A rectangular sweep of planar cylinders crossed five resolution settings (3 through 7), five diameters (0.90, 0.85, 0.70, 0.45 and 0.25), height Reynolds numbers 20 and 80, and three offsets (center heights 0.49, 0.51 and 0.475). Length, height and center abscissa were 2, 1 and 1. Two meshes failed a Bernstein orientation test and one nonlinear solve failed. The 147 remaining runs each supplied 16 primitive integer directions $(i,j)$ with $max(abs(i),abs(j))<=3$, taking just one of each opposite pair.

We compared the first two rows of Table 2 using separated rational intervals. Only one of the 2,352 comparisons reversed the sign, at zero-based case 11 in direction $(3,-1)$. All attempts are retained in `cases.csv` and `contrasts.csv`. The decimal columns are for inspection. The pure-drag example and both cube cases were selected separately. Neither search supports a frequency or risk estimate.

== The boundary of each check

#tbl((1.18fr,2.68fr),
  [Layer],[Inputs and checks],
  [Graph theorems],[Lean checks exact integer identities, inequalities, real-valued projections, binary64 neighbor relations and named finite witnesses. The closed cube comparisons take no empirical hypothesis.],
  [Planar integrals],[The `drag` tables extend the proof to the oriented integrals and action of the reaction test. Mesh generation and the computed velocity stay outside.],
  [Cube reconstruction],[Independent exact cubature reconstructs 117 demands and 400 load coefficients. It also checks 400 incidence endpoints, 200 weights and 810 archived floating-point words.],
  [Reference for testing],[A rational solve on 116 reduced rows checks stationarity and balance. Its largest denominator has 6,409 bits. It verifies the three recovered component words, the loss intervals and the exhaustive census independently.],
)
#caption[Table 9.][The reference solve is used for falsification only. The sign tests, intervals and reconstruction of the ideal rounded word do not consume it.]

== Engineering checks still matter

In `cube-x` the relative gap between weak and surface forces is 7.47% and the inlet normalization changes the profile by 2.36%. Both exceed the 5% and 1% limits, respectively. Resolution 2 is below the application's ordinary minimum of 3. The rotated `cube-z` example has a 19.60% force gap. The archived inputs remain eligible for arithmetic tests. An arithmetic certificate cannot turn them into mesh-converged force predictions.

== Testing the minimum-change calculation

Using 49 primitive directions in three components and all 128 nearest starting fields, we checked 12,544 minimum-change decisions against exhaustive search. The two decisions per direction concerned the final word and strict reversal of the unrounded error. Each reported face set was applied to verify attainment. A separate synthetic test with 65,536 equally weighted ties starts at one and adds $2^(-68)$ per switch. The first 32,768 switches reach the midpoint. The next one leaves the even word.

#linebreak-section(11)[Relation to prior work and reproducibility]

Weighted conservative flux correction \[1\], equilibrated flows on graphs \[2\], product bounds for linear outputs \[3\] and projection inequalities \[4\] precede this study. Our response table specializes these ideas to actual stored arrays. The surface and weak evaluations of drag and lift are also established tools \[5, 6\]. A small algebraic residual alone has never been a general guarantee of accuracy for every functional.

The convexity step in Theorem 2 is elementary majorization \[7\]. The extremal sums in Proposition 2 have a counterpart in optimization with a cardinality budget \[8\]. The decision to return a word only when the whole enclosure rounds to it is a form of Ziv’s test \[9\].

#lead[Claim of contribution.][We provide a reproducible, kernel-checked pair of single-face failures for a specific three-dimensional pressure graph. They separate residual ordering, weighted distance, sign and final rounding. We also check the smallest number of independent tie changes using two attainable endpoints. We found no prior report of this combination in the sources examined. This is a bounded literature observation, not a priority certificate.]

== Verification

#tight[
From the repository root run `make -C kasumi-cae check-records` to regenerate five Lean tables and compare them byte for byte, recompute the cube independently and test the budget algorithm. Use `cd research` and `python3 verify.py force-write` with the pinned Lean 4.19.0 environment. The graph tables, inputs, claim index and audit receipt are in `records/force-write`. The application and the independent numerical checks are separate from the Lean kernel. The roots cover 85 local modules and 712 named theorems, including reused supporting lemmas. The tests include exact feasibility, the calibration of each sign and the minimum number of independent midpoint changes. They do not certify the mesher, sparse factorization, binary execution of the full code, or continuum-model accuracy. AI assistance was used in research, implementation, verification and writing.
]

== References
#tight[
#ref(1)[L. H. Odsæter et al. Postprocessing of non-conservative flux for compatibility with transport in heterogeneous media. #link("https://arxiv.org/abs/1605.04076")[arXiv 1605.04076].]
#ref(2)[X. Hu, K. Wu and L. T. Zikatanov. A posteriori error estimates for solving graph Laplacians. #link("https://arxiv.org/abs/2007.00189")[arXiv 2007.00189], section 3.]
#ref(3)[N. Parés, N.-C. Nguyen, P. Díez and J. Peraire. A posteriori goal-oriented bounds for the Poisson problem using potential and equilibrated flux reconstructions. #link("https://doi.org/10.1016/j.cma.2021.114088")[CMAME 386, 114088].]
#ref(4)[T. Bottazzi and C. Conde. Generalized Buzano inequality. #link("https://arxiv.org/abs/2204.14233")[arXiv 2204.14233].]
#ref(5)[V. John. On the efficiency of linearization schemes and coupled multigrid methods in the simulation of a 3D flow around a cylinder. #link("https://www.wias-berlin.de/people/john/ELECTRONIC_PAPERS/Joh06.IJNMF.pdf#page=4")[IJNMF, p. 848].]
#ref(6)[B. Endtmayer et al. Hierarchical DWR error estimates for the Navier Stokes equation. #link("https://arxiv.org/abs/1912.04819")[arXiv 1912.04819].]
#ref(7)[A. W. Marshall, I. Olkin and B. C. Arnold. #link("https://doi.org/10.1007/978-0-387-68276-1")[Inequalities: Theory of Majorization and Its Applications], 2nd ed.]
#ref(8)[D. Bertsimas and M. Sim. The price of robustness. #link("https://doi.org/10.1287/opre.1030.0065")[Operations Research 52, 35–53].]
#ref(9)[F. de Dinechin, C. Lauter, J.-M. Muller and S. Torres. #link("https://perso.citi-lab.fr/fdedinec/recherche/publis/2013-TOMS-OnZivRoundingTest.pdf")[On Ziv’s rounding test].]
]
