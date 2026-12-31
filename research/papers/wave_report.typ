#import "style.typ": *
#show: paper.with(
  id: "WP 53",
  title: "Heat, bulk fields and the optimal location of a moving shock",
  short: "Observing a moving shock",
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


#let overlay-plot(w,h,fs,ts,labels) = block(width:w+64pt,height:h+38pt,above:9pt,below:6pt,breakable:false,{
  let pos(t,z) = (w*t+36pt,h*(1-z)+9pt)
  for (z,l) in labels {
    place(top+left,line(start:pos(0,z),end:pos(1,z),stroke:0.45pt+rule))
    tag(0pt,h*(1-z)+5pt,l)
  }
  for (t,l) in ts {
    place(top+left,line(start:pos(t,0),end:pos(t,1),stroke:(thickness:0.45pt,paint:rule,dash:"dashed")))
    tag(w*t+29pt,h+17pt,l)
  }
  for (f,color) in fs {
    for i in range(160) {
      place(top+left,line(start:pos(i/160,f(i/160)),end:pos((i+1)/160,f((i+1)/160)),
        stroke:(paint:color,thickness:1.5pt,cap:"round")))
    }
  }
})
#let ticks = ((0,[0]),(0.25,[¼]),(0.5,[½]),(0.75,[¾]),(1,[1]))
#let ticks-y = ((0,[0]),(0.5,[½]),(1,[1]))

#label[Abstract] \
We give finite rational error bounds for a three-dimensional wave with eleven constituents. One scalar observation controls eight entries of a weak heat balance, every forward bulk state in an integral metric and every time slice. The two conclusions have different uniqueness requirements. We compute the least possible volume of wrong side assignments in a bounded observation box, allowing arbitrary measurable predictions. A physical plane attains this value. At zero laboratory Mach number the best relative strength is a harmonic mean.

= 1#h(.65em)Where should the front be placed?

Consider strengths from 2 to 4 with front speed equal to minus the strength. In a unit observation box, placing the front at strength 3 gives a worst misclassified space-time volume of $1/3$. Placing it at $8/3$ reduces this to $1/4$. No binary classification can improve on the latter guarantee.

#lead[Mechanism.][A fast front leaves the observation box early. A useful coordinate for choosing a front is the volume of the box that it traverses. Bisection in strength remains useful for certifying the heat balance and the entire state.]

The geometric loss admits an exact optimum. We also derive computable upper bounds for other errors, including those of the deforming solid and the signed numerical entries of the balance. Their constants can be conservative.

#sc(2,"One observation of a coupled flow")

Write $z=(t,p_1,p_2,p_3)$ in scaled laboratory coordinates. Take $M,b,a>=0$ and $Y,Z in RR$. A strength $x>1$ gives the front
$ p_1 = (M-x)t, quad omega = -Z p_2 + Y p_3, quad f_x = exp(omega / x). $
The relative normal Mach number is $x$. At the specified upstream event the laboratory Mach number $M$ can have any nonnegative value. The gas has a transverse profile controlled by $Y,Z$. Two sliding constituents and eight shear constituents, including a liquid and a deforming solid, complete the system of WP 48–49. Each has a prescribed mechanical background.

Let $cal(C)_delta (x)$ denote the class #mono[Onset.Closed] for those fixed parameters. The feedback parameter $delta$ controls energy exchange between two of the shear constituents. We compare any member $P$ with the canonical field $Q_c$ at trial strength $c>1$ and feedback $1/8$.

#slot[Observation.][Use the downstream gas pressure trace and shock heat density on the moving front at $(t,p_2,p_3)=(1,0,0)$. With known $k>=0$, the signal is
$ s_k (x) = P_g (x) + k H(x), quad P_g (x) = (4x^2-1)/6, $
$ H(x) = (2(x^2-1)^3)/(9 x (x^2+2)). $
All closed solutions at $x$ have this signal. Its lower secant slope on $[1,infinity)$ is at least $4/3$. Thus a reading $d$ with error at most $epsilon$ yields
$ abs(x-c) <= r = 3/4 (epsilon + abs(d-s_k (c))). $]

For exact $d>1/2$ there is a unique strength, with $1<x<=1+d$. This says nothing yet about the uniqueness of the energy partition. An inconsistent noisy reading can have no matching solution. Statements about such readings are conditional on membership in the observation class.
#verified("closed_signal","inverse_error","residual_report")

#sc(3,"What the certificate covers")

Take $R>=0$ and a compact field window $W$ in the forward box
$ B_R = [0,R] times [-R,R]^3. $
Separately take a signed $C^1$ test $phi$ with compact support in $[-R,R]^4$. Assume $abs(phi)<=B$, $norm(D phi)<=D$ in the operator norm for the maximum metric, and $A>=(abs(Y)+abs(Z))R$. The test may cross the initial time.

#lead[Theorem 1.][Supply rational $R,B,D,A,k,d,tau$ with $d>1/2$, $k>=0$, $tau>0$, and $S>=max(R,M,b,a,2+d)$ rational. For any integer $n>=1$ and any refinement index $j>=0$, a finite rational calculation gives $c>1$, $r>0$. The exact observation class contains a solution. Every $P in cal(C)_delta (x)$ matching $d$ satisfies $abs(x-c)<r$ and, at common readouts,
$ abs(x-c) + sum_(i=0)^7 abs(L_i (P)-L_i (Q_c)) < tau. $
If $delta=1/8$, the bulk field difference has $L^n$ norm at most $tau$ on $W$ and on every spatial slice of $W$. Its maximum component is at most $tau$ almost everywhere outside $abs(p_1-(M-c)t)<=abs(t)r$, for each of the same measures.]

Here $L_i$ are tested values. The estimate compares exact integrals at two strengths. A numerical value of an integral needs its own quadrature certificate. A real test function can be supplied through bounds and a verified support condition.

#slot[Proof route.][Sections 4–8 control the ledger. Sections 9–15 control the state. Sections 16–18 solve the location problem. Sections 19–20 give a stopping rule for Theorem 1.]
#verified("prescribed","allocated")

#sc(4,"Eight entries of the thermal balance")

For compactly supported $phi$ use a weak bulk integral with the full space-time measure and a sheet integral using $(t,p_2,p_3)$ as coordinates. Write $G$ for the thermal growth term, $O$ for outward transport and $C$ for reversible work, with the sign convention of WP 48. Let $s,h,m$ be the successive spatial, temporal and stopped readouts. Then
$ L=(H_s,H_d,H_f,H_b,H_l, s-G,h-s,m-h). $

#tbl((.56fr,1.4fr,2.35fr),
[*Index*],[*Entry*],[*Where it is evaluated*],
[0],[Shock heat],[Moving sheet],
[1],[Drag heat],[Coupled bulk],
[2],[Fluid viscosity],[Coupled bulk],
[3],[Solid viscosity],[Coupled bulk],
[4],[Sliding heat],[Moving sheet],
[5],[Spatial difference],[Against the growth integral],
[6],[Time difference],[Against the spatial readout],
[7],[Stopping difference],[Against the time readout])

#slot[Balance.][The five physical terms sum to $G+O-C$. Adding the last three entries gives $m+O-C$. For two sets of readouts, introduce the vector
$ rho(s,h,m)=(0,0,0,0,0,s,h-s,m-h). $
The comparison below separates changes in $rho$ from changes in the physical solution.]

Readouts must be supplied. The identity gives the signed contributions under this convention. A single final number cannot determine all intermediate readouts.
#verified("balanced","ledger_change","total_change","outflow_change")

#sc(5,"Why ambiguous ignition can leave no trace")

The two active species exchange energy with equal and opposite inputs. In a common shear their velocity is $(M+b p_2,0,0)$. The transport equations for the increments imply that their sum remains constant on the closures of the two moving cells.
$ e_l + e_b = 2(1+b^2t)+1. $
They have unit density. The sum of their energy fluxes therefore depends on the prescribed background and their total energy. In the remaining fields, the mechanical rows and face conditions fix the contributions to the aggregate current.

#lead[Theorem 2.][Fix $x>1$. For any two closed solutions at that strength, even with different feedback parameters, the entire tested ledger agrees for common readouts. So do growth, outward transport and reversible work.]

#proof[The cell transport identities yield the displayed sum. Substitute it into the thermal current on each closed cell. The mechanical data fix the viscous and drag densities, and the two sheet heat densities agree. Equality of the bulk and sheet integrals gives all five physical entries. Equality of the time component gives $G$, and the common current fixes $O$. The common face law gives $C$. Substitution finishes the three differences.]

For $b>0$, WP 48 gives two distinct closed solutions at $delta=0$ with the same initial data. WP 51 analyzes delays in a wider distributional class. The aggregate can therefore be unique while individual specific energies and supplies differ. We use forward uniqueness at $delta=1/8$ only when transferring the full field estimate.

#slot[Quantifier.][The invariance holds for solutions that exist. Existence for an arbitrary feedback parameter is a separate question.]
#verified("pair_energy","same_current","same_eight","invariant")

#sc(6,"A fixed test and a moving sheet")

Project the support of $phi$ along the first spatial direction. On this compact projection $Pi$, joining the two front positions gives an interval of length $abs(t) abs(x-c)$. With
$ F=abs(Pi), quad V=abs("supp " phi), quad I=integral_Pi abs(t) dif t dif p_2 dif p_3, $
the volume where the side can differ in the support is at most $I abs(x-c)$. Neither trace of $phi$ need be nonnegative. Outside $Pi$ both traces vanish.

#slot[Two estimates.][Suppose a density has within-side slope $l$ and jump bound $j_0$. Its tested bulk integral changes by at most
$ B(l V+j_0 I)abs(x-c). $
A sheet density of amplitude $m_0$ and strength slope $l$ has a different bound,
$ (B l F+D m_0 I) abs(x-c). $
Here the second term translates the test along the first spatial coordinate. Both inequalities follow by adding and subtracting the intermediate value at fixed side or fixed position, then integrating the absolute bounds.]

For the growth term use the bulk estimate with $D$ in place of $B$, since the test enters through a time derivative. The projection still suffices because derivatives vanish off the closed support.

#slot[Convenient bounds.][In a cube one may take $F=(2R)^3$, $V=(2R)^4$ and $I=R F$ as upper bounds. Projected area includes time. The integration measure on the front follows the flux convention of the weak equations.]
#verified("linear_volume","moving_body","moving_sheet","integrated_sheet_rate")

#sc(7,"Identities before taking absolute values")

On either cell the time component of the aggregate thermal current is
$ 13+2t-exp(-4t)+4(b^2+a^2)t + P_* - arctan abs(p_1-(M-x)t), $
where $P_*=1/2$ upstream and $P_g (x)$ downstream. The inverse tangent is continuous across the sheet. Thus only the pressure contributes to the jump of this component.

On the respective sides let $v$ be $x f_x$ and $(x+2/x) f_x /3$. Summing the complete graph of pairwise reactions gives the drag density
$ 4 exp(-4t) + 44(b^2+a^2)p_2^2 + 2v^2+8(v-x)^2 +16x^2. $
The first two terms drop out of the strength difference. The viscous densities are constant. The sheet densities are direct functions of the transverse coordinates.

#tbl((1.25fr,1.6fr,1.4fr),
[*Quantity*],[*Density*],[*Integration*],
[Fluid viscosity],[$2+2b^2$],[Volume],
[Solid viscosity],[$2b^2+4a^2$],[Volume],
[Shock heat],[$H(x) f_x$],[Sheet],
[Slip heat],[$2$],[Sheet],
[Reversible work],[$x(x^2-1) f_x /(x^2+2)$],[Sheet])

Slip illustrates the role of geometry. Its density is constant while its tested value can change solely through translation of the sheet.
#verified("drag_density","energy_on_cell","visc_eq","shock_law","press_law")

#sc(8,"Explicit bounds for all eight entries")

Let $u>=max(x,c)$, $E>=exp(A)$, $H=H(u)$, $P_g=P_g (u)$, and $T$ bound $abs(t)$ on the support. Set $j_v=4(u-1)E/3$ and $l_v=E+u E A$. For solutions with readouts $d_1,d_2$ the estimates are
$ abs(L_i (P)-L_i (Q)) <= K_i abs(x-c)+abs(rho_i (d_1)-rho_i (d_2)). $

#tbl((.5fr,4fr),
[*$i$*],[*Gain $K_i$*],
[0],[$(2u^2 E/3+H E A) B F + H E D I$],
[1],[$(20u E l_v + 48u E)B V + 20u E j_v B I$],
[2, 3],[$0$],
[4],[$2 D I$],
[5],[$(4u/3+T) D V + (P_g-1/2) D I$],
[6, 7],[$0$])

#proof[The amplitude $f_x$ is bounded by $E$ and has strength slope at most $E A$. The two stream scales have difference at most $4(u-1)/3$. The pressure and shock heat have slopes at most $4u/3$ and $2u^2/3$. Apply §6 to the identities in §7 and use Theorem 2 to remove the dependence on ignition.]

The gain for growth is $K_5$. With $w=u(u^2-1)/(u^2+2)$ the work gain is $((19/16)E+w E A) B F+w E D I$. The sum of this gain and the eight gains bounds the change of outward transport at common readouts. The rates stay bounded as the lower endpoint tends to one for fixed upper bounds.
#verified("eight_rate","report","work_rate","rational_error","with_quadrature")

#sc(9,"A rational budget for the entire bulk state")

For every constituent and on each of the two cell extensions, keep the following twelve blocks, with all components in the maximum norm.
$ (rho,v,e,P,q,F,W(F),tau,sigma,I,s,T). $
These are density, velocity, specific energy, pressure, heat flux, deformation gradient, stored energy, viscous stress, total stress, scalar supply, entropy and the array of pair forces. Scaling the physical units is part of specifying the problem. Sheet measures are handled separately.

#slot[Budget arithmetic.][An expression with budget $(v,k)$ has magnitude at most $v$ and Lipschitz constant at most $k$ in strength on a fixed side. For two expressions the rules are
#tbl((1.05fr,2.5fr),
[*Operation*],[*Output budget*],
[Sum],[$(v_1+v_2,k_1+k_2)$],
[Product],[$(v_1 v_2,k_1 v_2+v_1 k_2)$],
[Tuple],[$(max(v_1,v_2),max(k_1,k_2))$])
Both sides use the same strength interval $(1,S]$. Choose $S>=max(R,M,b,a,c+r)$ for a supplied radius $r$.]

Use $T(y)=sum_(i=0)^11 y^i/i! + 13 y^12/(12! dot 12)$ and $h=floor(A)$. For $0<=y<=1$, bounding the exponential tail by a geometric sum proves
$ E_s = 10^(-6) ceil(10^6 T(1)^h T(A-h)) >= exp(A). $
We allow any rational bound $E>=E_s$ in the state estimates. The solver uses $E_s$. Section 19 uses a separate exponential bound for the ledger.
#verified("expSeries_ge","roundedExp_ge","state_rate","state_spread")

#sc(10,"How the state estimate stays finite")

For the gas, factor the downstream density, speed and energy scales as
$ (3x^2)/(x^2+2), quad (x+2/x)/3, quad (4x^2+7-2/x^2)/18. $
The density scale has slope at most $4/3$. Dividing the energy scale by the density scale and factoring its secant gives a slope bound $4S/27$. Both $f_x$ and $1/f_x$ have budget $(E,A E)$. The other constituents have forward energy at least $1/2$, so their logarithms use slope 2.

#slot[Feedback.][For $delta=1/8$ the response gate has slope at most 4. The varying energy increment has budget $(1,3/4)$ and the supply correction has budget $(3/16,5/4)$. The moving distance, background shear, constitutive matrices and pair reactions are evaluated with the same arithmetic.]

#slot[Network.][For axial velocity $V_i$ the axial load from the reaction graph reduces to
$ v-3x-11(V_i-M). $
Its axial dissipation is the drag density in §7 with the transverse sliding term removed. Taking these moments before bounding the network removes a common translation.]

Let $(v_0,k_0)$ be the resulting budget across all twelve blocks in #mono[Bound.output]. Then $L=max(0,k_0)$ works on either side, and $J_0=2 max(0,v_0)$ bounds the distance between sides. These quantities are rational for rational $S,A$. They involve no unknown derivative norm of the target field and no reciprocal distance from the sonic endpoint.
#verified("ratio_diff","entropy_diff","load_identity","power_identity","rounded_controls")

#sc(11,"A smaller price for switching sides")

A comparison across the front first changes strength on one side, then changes side at strength $c$. For the second step the same-center geometry permits direct cancellation. Put $d=c-1$. The stream gap is bounded by
$ U= E min(4 d/3,2 S/3). $
The unmodulated gas entropy scale has gap
$ (2(c^2-1)^3)/(27c^4) <= min(16d^3/27, 2(S+1)d/27). $
The common shear dissipation cancels in the network difference. The axial load gap is at most $10U$ and the power gap is at most $U max(20 S E_s,16 S)$. Carrying the differences through the twelve blocks gives a direct bound. Let $J$ be its minimum with $J_0$.

#tbl((.5fr,.6fr,1fr,1fr,1fr,1fr,1fr),
[$A$],[$E$],[$L$],[$J_0$],[$d=1$],[$d=.01$],[$d=.001$],
[0],[1],[4384],[30241],[$1603/3$],[$19/3$],[4],
[1],[3],[16064],[36641],[4801],[49],[$29/5$])

#caption[Table 1.][Exact reductions for $S=2$. The last three columns give $J$. In the second row we round $E_s=2.718282$ up to 3. Use #mono[state_controls (2,1,d,exposure=3)] to reproduce it. When $R=2$, $abs(Y),abs(Z)<=1/4$ suffice for the second row.]

The direct bound has value 4 at formal excess zero, reflecting offsets in the sliding constituents and their entropy estimates. No wave of strength one has been introduced. The first row requires zero phase on the window.
#verified("entropy_gap","side_zero","refined_le","zero_phase_values","transverse_values")

#sc(12,"Exact volume swept inside a box")

Define $C_R (y)=max(-R,min(R,y))$. The spatial length between the two front positions at time $t$ inside the box is $abs(C_R (s t)-C_R (u t))$ for speeds $s,u$. This length times $(2R)^2$ is the volume of the spatial mismatch at that instant. Integrating after scaling time to the unit interval gives the area coordinate
$ F(s)=integral_0^1 C_1 (s t) dif t
  = cases(s/2 & abs(s)<=1, "sgn"(s)-1/(2s) & abs(s)>1). $
For $s>1$ split at $t=1/s$. Reflection supplies the negative branch. The map is continuous and strictly increasing onto $(-1,1)$.

#overlay-plot(340pt,115pt,(
  (t=>calc.min(1,2*t),teal),
  (t=>calc.min(1,4*t),rust),
),ticks,ticks-y)
#caption[Figure 1.][Unit box. Scaled displacement for speeds 2 in #text(fill:teal)[teal] and 4 in #text(fill:rust)[rust]. The area between the curves is $1/8$. After multiplying by transverse area 4 the volume is $1/2$.]

#lead[Volume identity.][The space-time symmetric difference of the two upstream predictions restricted to $B_R$ has measure
$ R^2 (2 R)^2 abs(F(s)-F(u)). $
For $R=0$ both measures vanish. Plane boundary conventions have no effect on this calculation.]
#verified("signed_integral","slice_integral","sweep_volume_abs","loss_exact")

#sc(13,"An open sonic endpoint")

For $c>1,r>=0$, admissible strengths are $x>1$ with $abs(x-c)<=r$. Write the ordered extreme speeds and the central speed as
$ s=M-(c+r), quad v=M-c, quad u=M-max(1,c-r). $
For monotone $f$ write $Delta f = max(f(u)-f(v),f(v)-f(s))$.

#lead[Theorem 3.][The least uniform upper bound on the volume of wrong side assignments in $B_R$ at trial strength $c$ is
$ D_4 = R^2 (2R)^2 Delta F. $
At a specified time $t in [0,R]$ the least bound is
$ D_3 (t) = (2R)^2 Delta (y arrow.r.bar C_R (y t)). $
The second bound vanishes outside this interval.]

#proof[For either comparison the error grows towards an endpoint on each side of $v$. Continuity extends any common upper bound to the closure of the strength interval. Evaluating the two endpoint errors gives the lower bound on any such guarantee. The same formula controls all interior values.]

#slot[Strict inequality can persist.][For $M=1,c=2,r=1,R=1$, the exact threshold is 2. Every admissible strength has loss strictly below 2. Strengths approaching one from above force the threshold. Treating the sonic endpoint as a feasible maximizer would give a false witness.]

The result applies to the entire radius interval. A stronger observation constraint can make the realized range narrower. For a proper subset $W$ of the box the estimates remain upper bounds.
#verified("reach_bounds","sharp_reach","total_iff","at_time_iff","sonic_example")

#sc(14,"Every time slice with one number")

The largest spatial mismatch can occur well before the last observation time. For ordered speeds $s<=u$ define
$ N(s,u) = cases(
 (u-s)/max(1,u) & 0<=s,
 (u-s)/max(1,-s) & u<=0,
 C_1 (u)-C_1 (s) & s<0<u
 ). $

#lead[Theorem 4.][With $s,v,u$ from §13, the least bound valid for every time and every strength is
$ D_3^* = R(2R)^2 max(N(s,v), N(v,u)). $]

#proof[On the positive branch both positions increase linearly until the faster front meets the wall. Afterwards the distance is nonincreasing. In scaled time use $1/max(1,u)$. Reflection gives the negative case. If the two velocities have opposite signs the distance is nondecreasing, so the last time suffices. The endpoint argument of §13 commutes with taking the larger of these two suprema.]

#overlay-plot(330pt,105pt,((t=>2*(calc.min(1,4*t)-calc.min(1,2*t)),teal),),ticks,ticks-y)
#caption[Figure 2.][For Figure 1, the gap divided by its maximum peaks at $t=1/4$. Both fronts have left the box by $t=1/2$. Their terminal side labels agree almost everywhere.]

The proof exhibits a maximizing instant for each ordered pair. Attainment in strength can still fail at an open endpoint.
#verified("attained_right","attained","section_iff","instant_iff")

#sc(15,"From a side error to a field error")

Let $U$ and $V$ be the Eulerian bulk fields of the target and trial at feedback $1/8$. Let $g=L r$. Apply the following estimate to $W$ with $V_0=R(2R)^3$, $D_0=D_4$, and separately to any slice $W_t$ with $V_0=(2R)^3$ and $D_0=D_3 (t)$ or $D_3^*$.

#lead[Theorem 5.][For every integer $n>=1$,
$ integral norm(U-V)^n <= g^n V_0 + ((g+J)^n-g^n) D_0. $
The difference belongs to $L^n$. Its norm is bounded by the $n$th root of the right hand side. Outside $abs(p_1-(M-c)t)<=abs(t)r$ the difference is at most $g$ almost everywhere.]

#proof[At a matching side, use the budget of §9 on the same extension. Otherwise, first change strength along the target side, then use §11 at the trial center. The exceptional planes have zero measure separately on every spatial slice. Integrate the common cost $g^n$ and add the excess only on the mismatch. Forward equality with the canonical field transfers the bound to any closed target at feedback $1/8$.]

If $c-r<=1$, only the actual strengths must lie above one. The estimates compare these two directly. The proof of the slice statement works for each $t$ and avoids inferring slice control from a four-dimensional null set.

The geometric factor is optimal for the stated box and interval. The other factors reflect uniform maxima over many entries and are generally loose.
#verified("quality_transfer","score","rated","arbitrary_time","specified_time")

#sc(16,"The best measurable prediction")

Let the feasible set of strengths have closure $[l,u]$, $1<=l<=u$, $u>1$. Estimate the upstream set $A_x= brace.l z mid p_1<=(M-x)t brace.r$ by any measurable $U$. Loss is the measure of $(A_x Delta U) ∩ B_R$, where $Delta$ denotes symmetric difference. Put $h=F(M-l)$ and $j=F(M-u)$.

#lead[Theorem 6.][Some measurable prediction has loss at most $z$ for every feasible strength if and only if
$ z>=z_* = R^2 (2R)^2 (h-j)/2. $
The plane of strength $w=M-F^(-1)((h+j)/2)$ works at equality. When $R>0$ it is the unique optimal strength among planes of this form.]

#proof[For any two feasible strengths, the triangle inequality for symmetric difference bounds their distance by twice the common loss of $U$. Passing to the endpoints gives $2 z>=2 z_*$ by §12. Conversely, $F(M-w)$ is halfway between the two extreme area coordinates, so every distance to this plane is at most $z_*$. Equality forces the same area coordinate for any optimal plane. Strict monotonicity gives uniqueness.]

The inverse on $(-1,1)$ is elementary,
$ F^(-1)(y)=cases(2y & abs(y)<=1/2, "sgn"(y)/(2(1-abs(y))) & abs(y)>1/2). $
For rational $M,R$ and rational endpoints the result uses only rational operations. The proof leaves open the number and shape of other optimal measurable masks.
#verified("inverse_right","aligned_interval","triangle","lower_cost","aligned_unique")

#sc(17,"An optimal plane that fits the data")

Allow a common coefficient $k in [alpha,beta]$ and an interval of readings $[d,e]$. Take $0<=alpha<=beta$, $d<=e$, $e>1/2$. Call a field feasible if it is closed at some strength above one, with some feedback parameter, and for some allowed coefficient its signal lies in the reading interval.

For a reading $y>1/2$ let $X(k,y)$ denote the unique inverse of $s_k$. Extend it by 1 at and below $1/2$. The candidate set has closure
$ [l,u]=[X(beta,d),X(alpha,e)]. $
Monotonicity in both arguments of the signal gives the extreme bounds. For fixed strength the signal fills its interval as the coefficient varies.

#lead[Theorem 7.][With these endpoints the prediction in §16 is the upstream region of a feasible canonical solution. The conditions of Theorem 6 remain necessary and sufficient when quantified over all feasible physical solutions.]

#proof[At a fixed strength the geometry of every solution gives the same upstream mask, including the plane in the complement of the downstream open cell. Each candidate strength has a canonical solution. If $l<u$, the aligned strength lies strictly between them, and if $l=u$ it equals the single admissible value. The possible upstream masks therefore attain precisely the candidate losses of §16.]

#slot[Computational qualification.][A closed interval in strength obtained by enclosing the two inverse readings can be used in the same formulas. This yields a guarantee over the enclosure. Enclosing the true endpoints can change the optimal loss and the returned strength may need a separate data consistency check.]
#verified("data","admissible_alignment","upstream_region","physical_optimum")

#sc(18,"Why the harmonic mean appears")

Set $M=0$ and take $1<l<=u$. The fronts leave through the negative wall, and
$ F(-x)=-1+1/(2x). $
Balancing exposed volumes amounts to averaging the two reciprocals. This gives
$ w=(2l u)/(l+u), quad z_*=(u-l)/(l u) R^4. $

#lead[The cost of an arithmetic midpoint.][For $[l,u]$ the least uniform upper bound at strength $(l+u)/2$ is exactly $2u/(l+u)$ times $z_*$. For fixed $l$ the factor tends to 2 as $u$ grows.]

#proof[The larger deviation at the midpoint occurs towards the lower strength. Inserting its area coordinate and $F(-l)$ in the volume identity gives the displayed factor. Dividing numerator and denominator by $u$ gives the limit.]

#overlay-plot(325pt,105pt,(
  (t=>8*(1/(4+4*t)-1/8),teal),
  (t=>8*(1/4-1/(4+4*t)),rust),
),((0,[2]),(1/3,[$8/3$]),(0.5,[3]),(1,[4])),((0,[0]),(0.5,[¼]),(1,[½])))
#caption[Figure 3.][Volume errors against strength 4 in #text(fill:teal)[teal] and strength 2 in #text(fill:rust)[rust] as the proposed strength varies. The upper curve reaches its minimum at $8/3$ for $R=1$.]

The same prediction need not optimize pressure error or any weighted cost of the bulk fields. Those objectives assign values to the states on both sides.
#verified("harmonic","harmonic_loss","center_ratio","factor_limit","example_cost")

#sc(19,"Finite allocation of a common tolerance")

Use the cube bounds of §6 with $T=R$, $u=1+d$ and
$ N=(floor(A)+1)(j+1), quad E=(1-A/N)^(-N). $
Since $N>A$, the elementary exponential inequality $1-y<=exp(-y)$ gives $exp(A)<=E$. Compute
$ alpha_0=1+sum_(i=0)^7 abs(K_i), quad
 P_n=(L+J_0)^n (R+1)((2R)^3+R(2R)^2), $
$ lambda=min(1,tau/(1+L),tau^n/(1+P_n)), quad
 eta=min(tau,alpha_0 lambda)/alpha_0. $

#slot[Why the strength tolerance works.][Clipping a position can only reduce its distance to the other position. Thus
$ D_4 <= r/2 R^2 (2R)^2, quad D_3^* <= r R (2R)^2. $
For $r<=1$ use $r^n<=r$ and $L r+J<=L+J_0$. Both moment bounds in Theorem 5 are at most $r P_n$. Whenever $r<=eta$, these are at most $tau^n$ and $L r<=tau$.]

#slot[Common readouts.][The heat calculation requires $x,c<=1+d$ and $abs(x-c)<eta$. The sum of the eight absolute differences plus the strength error is at most $alpha_0 abs(x-c)<tau$. With independent quadrature bounds $q_i$ add $q_i$ once per entry by the triangle inequality. With distinct readouts add the terms from §8.]

All quantities used to choose $eta$ are rational. Separate geometric and jump estimates evaluated at the returned center can give much smaller certified values than the planning bound.
#verified("integrated_rate","all_slices_rate","contract_price","control_cost","deliver")

#sc(20,"A terminating scalar solver")

Let $C=4(1+d)/3+2 k (1+d)^2/3$. This bounds the signal slope throughout $[1,1+d]$. The WP 49 lower estimate on the recovered strength is $1+(d-1/2)/C$. Use
$ r=min(eta,(d-1/2)/(4C)), quad m=1+"log"_2^"(nat)" floor(C d/r), $
where the integer logarithm rounds down in base two and has value zero at argument zero. Perform $m$ bisections from $[1,1+d]$. Keep the upper half if the midpoint signal is at most $d$ and the lower half otherwise. Return the midpoint $c$ of the final bracket.

#proof[The signal is strictly increasing and the exact strength remains in every bracket. The chosen count gives $C d/2^m<r$ and $C>=1$. In particular $abs(x-c)<r$ and $c-r>1$. Since $r<=1$ we have $c+r<=2+d<=S$. Section 19 proves the requested inequalities. The existence and forward agreement for matching fields at feedback $1/8$ follow from the closed solution and signal theorems in WP 49. This proves Theorem 1.]

#slot[Noisy case.][Instead, supply any $c>1$ and use the radius of §2 with $S>=max(R,M,b,a,c+r)$. Compute heat gains at $u=c+r$. The same geometry and moment estimates apply, including when $c-r<=1$. Such a radius certifies a trial and need not achieve a given accuracy goal.]

The computation uses only an observation and verified parameter bounds. It requires no independently computed reference field.
#verified("combined","residual","run_strength","finite")

#sc(21,"Two rational checks")

The Python companion uses exact fractions internally. With $d=5/2$, $k=M=Y=Z=b=a=0$, $R=B=D=1$, $A=0$, $n=2$, and $tau=10^(-4)$ the unique strength is 2. The planned joint run uses 79 bisections. Its returned center is
$ 2+3/2417851639229258349412352. $

#tbl((2.5fr,1.4fr),
[*Quantity*],[*Upper bound*],
[Relative strength error],[$3.454 times 10^(-23)$],
[Strength and eight entries],[$9.392 times 10^(-20)$],
[Outside the front band],[$6.165 times 10^(-18)$],
[Space-time squared $L^2$ error],[$5.037 times 10^(-16)$],
[Every slice, squared $L^2$ error],[$2.015 times 10^(-15)$],
[At $t=1/4$, squared $L^2$ error],[$1.008 times 10^(-15)$])

#caption[Table 2.][Upper endpoints rounded up. The heat row uses identical readouts and exact test integrals. The bound on each squared norm is compared with $10^(-8)$.]

#slot[Noisy check.][Keep $d=5/2,k=0,c=2$ and take $epsilon=4/3$. Then $r=1$. The exact feasible strengths obey $sqrt(2)<=x<=sqrt(6)$. The strength interval from the radius $(1,3]$ is wider. The output for this set includes its own optimal side prediction, which illustrates the qualification in §17.]

#slot[Reproduction.][From the research directory run
#block(above:5pt,below:4pt,mono[python3 examples/wave.py 5/2 1/10000 --box 1 1 1 0 --joint --at 1/4])
The Python implementation is tested against the Lean definitions. The proof applies to the rational formulas. Resource limits and displayed decimal formatting remain implementation details.]

#sc(22,"Connections and limitations")

Work on shock shifts in a posteriori estimation #refs(1) treats numerical approximations to scalar conservation laws in one space dimension. Transported spaces #refs(2) address nonlinear approximation of moving profiles. The present estimates use an exact parametrization in three spatial dimensions. They track changes in the fields and in the exposed volume separately. An independently discretized flow still requires a stability estimate linking its residuals to this solution class.

The set of candidates and its worst-case radius are related to deterministic state and parameter recovery #refs(3). The area coordinate here reduces a binary decision to an interval even if all measurable outputs are allowed. Statistical set estimators such as the Vorob’ev expectation #refs(4) use a probability model. Our loss takes a supremum over all feasible strengths.

Neither the forward agreement in Theorem 1 nor the heat invariance in Theorem 2 settles existence or uniqueness for arbitrary three-dimensional initial and boundary data. In particular, changing the mechanics, moving an independent free interface or prescribing a general material law changes the model. Priority for the combination of results remains unestablished.

== References
#tight[
#set text(size:10.9pt)
#set par(leading:5pt,spacing:7pt)
#ref(1)[J. Giesselmann and S. G. Krupa. #link("https://arxiv.org/abs/2306.06538")[Theory of shifts, shocks, and the intimate connections to $L^2$-type a posteriori error analysis of numerical schemes for hyperbolic problems]. arXiv 2306.06538.]
#ref(2)[D. Rim, B. Peherstorfer and K. T. Mandli. #link("https://arxiv.org/abs/1912.13024")[Manifold Approximations via Transported Subspaces]. arXiv 1912.13024.]
#ref(3)[A. Cohen, W. Dahmen, O. Mula and J. Nichols. #link("https://arxiv.org/abs/2009.02687")[Nonlinear reduced models for state and parameter estimation]. arXiv 2009.02687.]
#ref(4)[P. Heinrich, R. S. Stoica and V. C. Tran. #link("https://arxiv.org/abs/1006.5135")[Level sets estimation and Vorob’ev expectation of random compact sets]. arXiv 1006.5135.]
]
