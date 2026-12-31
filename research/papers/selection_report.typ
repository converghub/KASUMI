#import "style.typ": *
#show: paper.with(
  id: "WP 51",
  title: "Which thermal histories survive regularization at a moving shock?",
  short: "Selection by local heat exchange",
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
Consider a liquid and a deforming solid carried by the same shear in an eleven-constituent flow. We classify all continuous distributional thermal solutions with the prescribed mechanics and a square-root exchange law. Every such solution is the uniform limit of solutions obtained with the original law. It is also the uniform limit of solutions to problems with unique thermal histories and uniformly convergent local feedback laws. These two closures coincide even in the presence of a moving shock, strict entropy production and a fixed heat budget. We give quantitative error bounds and check the proofs in Lean 4.

= 1#h(.65em)A question about selection

A regularized computation can give a reproducible answer for each value of its parameter. Does taking that parameter to zero recover a single physical history? In the problem below, the complete set of possible answers has a simple description.

#lead[Main result.][A continuous material delay determines the whole future. Every admissible delay can be selected through a family of Lipschitz temperature responses converging uniformly to the same law. Energy and realized power converge simultaneously. The response can use the material coordinate.]

Strict entropy production and the five physical heat entries do not resolve this ambiguity. In particular, the corner in WP 50 belongs to the weak solution set even though no solution with the original two smooth cell extensions can match it almost everywhere.

#slot[Scope.][We prescribe the mechanical fields and the moving sheet. The two carrier energies start as independent unknowns. All component equations and face conditions are retained. The result determines the thermal freedom left by this choice of mechanics.]

#sc(2,"Mechanics and the two unknown fields")

Use nondimensional space-time $x=(t,x_1,x_2,x_3)$ with $t in RR$. The two open cells of WP 48 are separated by $x_1=(M-Q)t$. The upstream event at $(t,(M-Q)t,0,0)$ has laboratory Mach number $M>=0$ and shock-relative normal Mach number $Q>1$. At this event the curls on the two gas traces are $(0,Y,Z)$ and $(0,Y/R,Z/R)$ with $R$ the density ratio. Both transverse parameters are arbitrary. The front has a strictly positive shock loss.

The gas, two sliding constituents and eight shear constituents retain their mechanical fields and interaction network. The shear parameters $b,a$ are nonnegative. A selected liquid and solid have density one, share the velocity $(M+b x_2,0,0)$ and have equal traces across the sheet. Material points $p$ of the solid follow
$ (p_1+(M+b p_2)t,p_2,p_3). $
Its deformation gradient has determinant one and off-diagonal entry $b t$. Motion and deformation are part of the prescribed solution family.

#slot[Independent energies.][Write $B=1+b^2 t$ and assign the selected phases the specific internal energies
$ T_l=B+w, quad T_s=B+v. $
We use the caloric normalization in WP 48, with entropies $log T_i$ at positive temperatures. We add $J=F(x,T_l,T_s)$ to the liquid supply and subtract $J$ from the solid supply. At $t=0$, $w=0$ and $v=1$. A continuous pair $(w,v)$ is sought on the entire space-time domain. Temperature positivity and all entropy tests concern $t>=0$.]

All other energy fields and their entropies are those of the background. The equality $v=1-w$ will follow from the separate energy equations. This leaves room to detect a discrepancy in either energy before using their sum.

#verified("mechanical_solid","mechanical_event","induced_feedback","opposite_pair")

#sc(3,"A local response on material coordinates")

The material label and a bounded clock are
$ y = (x_1-(M+b x_2)t+Q,x_2,x_3), quad
  c(y) = 1/4 product_(j=1)^3 ((1-y_j^2)/(1+y_j^2))^2, $
$ A = c(y) t^2/(1+t^2), quad V = (2 c(y)t)/(1+t^2)^2. $
The label stays fixed along $D=partial_t+(M+b x_2)partial_1$, and $D A=V$. Both $A$ and $V$ vanish on the initial plane and each moving material plane $abs(y_j)=1$. We impose $w=0$, $v=1$ and $J=0$ there as internal traces in the whole-space problem. The clock takes values in $[0,1/4]$. We have $2 abs(V) <= C=3 sqrt(3)/16$, with equality at label zero and $t=1/sqrt(3)$.

For any pair of real input temperatures $u,r$ put
$ z=(u-r+1)/2, quad a(z)=min(1,max(z,0)), $
$ k(z)=min(1,max(0,2-4z)). $
The singular response in WP 48 is
$ F_0(x,u,r)=2V sqrt(a(z)) k(z). $
The cutoff shuts off exchange when the liquid reaches the solid temperature. Once $v=1-w$ is established, the input variable $z$ equals $w$. On the realized future trajectories $w<=1/16$, the cutoff is one.

#lead[One source of nonuniqueness.][The velocity is smooth. A square root in the source makes growth out of the initial state nonunique. At fixed label, every waiting interval followed by $w=(A-theta)^2$ solves $D w=2V sqrt(w)$ when the clock reaches $theta$.]

The analysis starts with the clipped, two-input response. No solution bound or choice of waiting interval is required in the definition of the energy rows.

#verified("site_label","position_c1","capacity_range","unused","hold_bounds","wait_power")

#sc(4,"Seventeen equations per constituent")

For a space-time current $P_c$ on cell $c$, with bulk source $f_c$, let $cal(T)(P,f)$ mean the following identity for every compactly supported $C^1$ test $phi$,
$ - sum_c integral_(Omega_c) P_c dot nabla_(t,x) phi
  = sum_c integral_(Omega_c) f_c phi + integral_S [P]_n phi. $
The bracket is the plus flux minus the minus flux against the space-time normal $(-s,n)$, using the spatial normal $n$ and sheet speed $s$. The measure on $S$ is spatial area times time. Integrability of each bulk, sheet and current pairing is included.

#tbl((1.2fr,0.5fr,1.5fr),[Current],[Rows],[Bulk source],
  [Mass],[1],[Zero],
  [Momentum],[3],[Interaction force],
  [Total energy],[1],[Constituent supply],
  [Piola columns],[3],[Zero],
  [Deformation transport],[9],[Zero])
#caption[Table 1.][The currents are those of WP 42. The jumps are retained in each row. In addition, every constituent obeys its prescribed transmission law on the moving sheet, almost everywhere for the surface measure.]

#slot[Weak formulation.][The unknowns enter by adding $w$ and $v$ to the two internal energies, updating the logarithmic entropies, and changing the supplies by $+J,-J$. The admissible pairs for the full distributional problem must also satisfy the prescribed initial and wall data, future positivity, the weak mixture and heat equations, compatibility of the deformation jumps, zero total supply and strict entropy tests.]

Requiring the total-energy row for each constituent is essential. An arbitrary redistribution with increments $w,1-w$ can preserve the total current and all eight entries of the heat budget even when it violates the individual energy equations.

#verified("tested_of_volume","background_rows","joint_energy","shifted_rows","shifted_transmission")

#sc(5,"Subtracting the background across a moving sheet")

Let $L=(1,M+b x_2,0,0)$ be the common mass current of the two carriers. All their mechanical coefficients and conduction fields are held fixed. Adding an energy increment $u$ changes the total-energy current by $L u$ exactly. This current is common to both cells because $u$ is continuous through the sheet.

#lead[Theorem 1.][For the stated two-energy variation, the seventeen equations per constituent and all face laws, with continuous increments and the specified initial data, are equivalent to
$ v=1-w, quad D w=F(x,B+w,B+1-w), quad w(0,dot)=0. $
The scalar equation is distributional. For any finite number of cells and constituents, assume a continuous $F$, a whole-space background solution of WP 42 with measurable cells, an almost everywhere unique cover, the integration formulas and $C^1$ extensions. In every cell the pair has unit density, the specified shear and baseline $B$, with equal traces required on all faces.]

#proof[The jump of the new current minus the old one is the jump of $L u$, which is zero. Sum the cell integrals of this increment using the almost everywhere unique cover. Subtraction of the old row leaves the whole-space identity
$ integral (u D phi + j phi) = 0, $
where $j$ is the change in supply. The converse follows by adding the same identity to the background. Compact support gives the required integrability. Apply this argument to the two powers $j=J$ and $j=-J$. Along each characteristic the sum of the increments is constant by Theorem 2. Its initial value is one.

Conversely, when $v=1-w$, both tested equations follow from the scalar equation. The sixteen other rows per component retain their mechanical currents and sources. Through traces receive the same increment from either side. All remaining transmission conditions are unchanged.]

#verified("subtract_background","overlay_iff","energy_iff","pair_iff","individual_iff","rows_iff")

#sc(6,"From distributions to every characteristic")

For each label $y$ set
$ X(t,y)=(t,y_1+(M+b y_2)t-Q,y_2,y_3). $
Every space-time point lies on one such line. The operator $D$ differentiates along it. Neither the solution nor the source needs any transverse derivative.

#lead[Theorem 2.][For continuous scalar fields $u,j$ on all space-time, the distributional equation $D u=j$ is equivalent to
$ d/(d t) u(X(t,y))=j(X(t,y)) $
for every $y$ and every real $t$. For any continuous three-dimensional initial datum $g$ and prescribed continuous $j$, there is exactly one continuous weak solution. Its value is $g$ at the foot of the line plus the oriented integral of $j$ along the line.]

#proof[Translation by elapsed time $h$ along the lines preserves volume. It fixes the last two coordinates and translates the first two on each fibre. The inverse is translation by $-h$. For $h$ in a compact interval the union of the shifted test supports lies in a compact set. Differentiation of the test pairing under the integral is therefore valid. This proves the distributional identity from the line derivatives.

For the reverse implication subtract the integral of $j$ along each trajectory from time zero. The remainder solves the homogeneous equation. Test it against translated tests. The resulting pairing has derivative zero for every translation time. Volume preservation and separation by smooth test functions yield invariance almost everywhere for each shift. Continuity makes it pointwise for that shift. Restoring the integral gives the derivative and the formula.]

The prescribed-source hypothesis in the last assertion matters. In the thermal problem $j$ itself depends on the two temperatures.

#verified("shear_volume","shear_pairing_deriv","homogeneous_shear","transport_iff","transport_existsUnique")

#sc(7,"What a distributional residual certifies")

Suppose that $u$ solves the prescribed-source problem in Theorem 2. A continuous reconstruction $tilde(u)$ has initial discrepancy at most $d$ and satisfies
$ D tilde(u)=j+R $
weakly for a continuous residual $R$. Along the line ending at $(t,y)$, the error is the sum of the initial error there and the oriented integral of $R$. Thus a bound on $R$ is needed only on that segment for a single point estimate.

#lead[Sharp estimate.][If $abs(R)<=eta$ globally and $d,eta>=0$, then
$ abs(tilde(u)(X(t,y))-u(X(t,y))) <= d+eta abs(t). $
At any chosen point equality is attainable. The hypotheses concern the initial datum, source and reconstruction. No reference solution enters the test.]

#proof[Subtract the representation formulas and apply the absolute integral estimate. For sharpness choose a zero initial datum and source. Add the constant $d$ at time zero and a constant residual whose sign agrees with the target time. A separate sign is available for a different target point.]

#slot[Application boundary.][This certificate handles the transport of a prescribed source. Substituting the measured exchange power for $j$ requires its own error control relative to the power in the target solution. Likewise, checking $R$ at finitely many sample points alone does not supply the stated continuous residual bound.]

The distinction is important near ignition. A candidate can satisfy the singular law exactly and still differ from another solution with identical initial values. Sections 8–10 give the full ambiguity in that case.

#verified("weak_representation","transport_residual_identity","transport_residual_bound","transport_certificate","transport_sharp")

#sc(8,"A canonical delay and its inverse")

On a forward line the clipped equation gives $0<=w<=A^2$ by the scalar comparison of WP 48. While $w>0$, the derivative of $sqrt(w)$ is $V$. The zero set on the line is an initial interval. Hence for some delay $theta$ in clock units the solution is $w=max(A-theta,0)^2$. If growth never begins, set $theta=c(y)$. This removes all redundant larger delays, including at $c=0$.

#lead[Theorem 3.][Each continuous weak solution has a unique continuous delay $theta$ with $0<=theta(y)<=c(y)$ such that
$ w(X(t,y))=max(A(t,y)-theta(y),0)^2 quad (t>=0). $
Conversely, every continuous delay with these bounds gives a continuous weak solution by this formula. It has the prescribed wall and initial data.]

#proof[At time $t>=0$ form the observable
$ H_t (y)=c(y)-sqrt(w(X(t,y))). $
A direct evaluation on a line yields
$ 0<=H_t (y)-theta(y)<=c(y)/(1+t^2)<=1/(4(1+t^2)). $
Thus $theta$ is the uniform limit of continuous functions on the entire label space, and no other canonical delay can yield the same future. For the converse the squared positive part has derivative $2 max(A-theta,0)$ in the clock. Composition along lines suffices by Theorem 2. One can use the same delay on the past branch to extend the solution.]

At a positive-capacity label the time of onset can be arbitrarily large even for a bounded clock delay. The estimate concerns the clock, which also describes permanent rest with a finite number.

#verified("classify","observation_bound","readout","read_unique","hold_derivative","singular_classification")

#sc(9,"The entire future in a terminal profile")

Write $w_theta$ for the solution on $t>=0$ with canonical delay $theta$. For two delays $theta,eta$, use supremum norms over all future space-time points on the left, and over all material labels on the right.

#lead[Two exact distances.][
$ norm(sqrt(w_theta)-sqrt(w_eta))_infinity &= norm(theta-eta)_infinity, \
  norm(w_theta-w_eta)_infinity &= norm((c-theta)^2-(c-eta)^2)_infinity. $
Both equalities are verified as equivalences of upper bounds for every real tolerance. No attainment at finite time is required.]

#proof[The positive part is 1-Lipschitz. At fixed label, the absolute difference of two squared positive parts is the absolute difference of the roots times their sum. Bound both factors by their terminal values at $A=c$. Letting $t$ tend to infinity in the two inequalities gives the reverse bounds.]

#overlay-plot(349pt,116pt,(
  (x=>x*x,ink),
  (x=>calc.pow(calc.max(0,x - 0.25),2),teal),
  (x=>calc.pow(calc.max(0,x - 0.5),2),rust)
),ticks,ticks-y)
#caption[Figure 1.][Three admissible histories on one label with $c>0$. The axes are normalized clock $A/c$ and energy $w/c^2$. Delays in units of $c$ are #text(fill:ink)[0], #text(fill:teal)[¼] and #text(fill:rust)[½] from the upper curve to the lower one. The right endpoint represents a limit. The largest energy difference equals the difference there.]

The same material labels are used across histories. Front displacement is outside these distance identities.

#verified("observation_limit","hold_limit","root_metric","translate_squares","field_metric")

#sc(10,"Joining past and future at the initial plane")

Whole-space distributional tests can straddle the initial plane. To identify every solution under those tests, the past extension must be accounted for.

Let $cal(D)$ be the continuous functions on label space between zero and $c$. Reflection along a characteristic maps $X(t,y)$ to $X(-t,y)$. This preserves $A$ and changes the sign of $V$. The common temperature offset $B$ changes, but it cancels from the temperature difference.

#lead[Whole-space classification.][Each pair $(theta_+,theta_-)$ in $cal(D) times cal(D)$ gives exactly one solution. Use $theta_+$ on $t>=0$ and $theta_-$ on $t<0$. Every continuous weak solution with the prescribed trace arises this way, with both canonical delays unique.]

#proof[Reflection preserves the scalar equation after the change of sign in the derivative. Apply Theorem 3 to the solution and its reflection. The two line functions agree at zero and both derivatives there vanish. Combining the one-sided derivative statements gives the line equation at the join. Continuity follows from agreement at the common trace. Theorem 2 gives the distributional equation on the whole domain.]

#slot[Regularity at the join.][For the classical approximations below, each branch of the energy increment is nonnegative everywhere and vanishes at the initial plane. Its full gradient there is zero by the local minimum condition. The two gradients therefore agree. Gluing the two differentiable functions and their continuous gradients gives a $C^1$ approximation across time zero.]

The independent past is a feature of the whole-space formulation. It adds no parameter to a forward prediction. We make no assertion of thermodynamic admissibility at negative times.

#verified("reverse_weak","splice_grad","splice_solution","both_complete","trajectory_smooth")

#sc(11,"Strict entropy with a nonsmooth temperature field")

At a future point put $H=T_l T_s$ and $g=T_s-T_l=1-2w$. The exchange contributions to the two entropy rates add to
$ J/T_l-J/T_s=J g/H. $
Let $m_c$ denote the remaining volume production, the sliding contributions and the shear dissipation divided by the corresponding temperatures. For the prescribed background and positive carrier temperatures this mechanical term is strictly positive in each future cell. The gas shock and the two sliding constituents contribute positive entropy production on the sheet.

#lead[Weak entropy identity.][Let $w,J$ be continuous with $D w=J$ weakly. For each compact $C^1$ test supported in $t>=0$ with positive carrier temperatures on its support, the identity of §4 holds for that test with the total entropy current, bulk density $m_c+J g/H$ and its physical sheet jump.]

#proof[Apply the chain rule along every characteristic. To use whole-space tests with a positive temperature known only on a compact support, take a lower bound $d>0$ there. Replace the argument $u$ of the logarithm by
$ u+ max(d-u,0)^2 / d. $
This expression is positive everywhere and agrees with the identity in value and first derivative for $u>=d$. Theorem 2 and restriction to the test support give the weak logarithmic balance.

The eight shear currents are common to the cells. Add their whole-space equations to the regular gas and slider equations. As in Theorem 1 the jumps of the common currents cancel. The remaining jump is precisely the entropy jump of the front.]

The singular and regularized laws considered here give $g>=0$ and $J>=0$ in forward time. The identity gives a strictly positive action on every nonzero nonnegative future test.

#verified("renorm_log","ambient_overlay","weak_entropy_balance","weak_entropy_test")

#sc(12,"When is the entropy test decisive?")

For a general continuous transfer, suppose that the carrier temperatures are positive on the whole future and that $D w=J$. Write
$ N_c=m_c H + J g. $
The following criteria use only points in the open cell with strictly positive time. The transmission and shock entropy properties of the prescribed mechanics are essential here.

#lead[Theorem 4.][The entropy action is nonnegative on every nonnegative future test if and only if $N_c>=0$ in every open future cell. It is strictly positive on every nonzero such test if and only if this condition holds and the set where $N_c>0$ is dense in each open future cell.]

#proof[If a point has $N_c<0$, continuity gives a ball of negative density away from the sheet. A nonnegative plateau test supported there contradicts the first condition. If some open ball has no positive point, a nonzero test in that ball rules out strict positivity. Conversely a nonzero test is positive on an open set. That set meets a forward cell and, under the density condition, a ball of strict production. Integrating on this ball gives a strictly positive contribution. The rest of the volume and the sheet contribute nonnegatively.]

#slot[An interval check.][Suppose the actual continuous distributional rate is $R$ and $abs(R-J)<=r$ at the point. The least value of $R g$ over the allowed interval is $J g-r abs(g)$. Thus $m_c H+J g>r abs(g)$ is an exact pointwise test for strict positivity under every rate in that interval. Applied throughout the cell interiors on a test support, it gives a sufficient sign certificate. A nonzero rate discrepancy leaves the nominal energy balance to be examined separately.]

#verified("entropy_nonnegative_iff","entropy_positive_iff","worst_rate_iff","weak_entropy_checked")

#sc(13,"Five heat entries and three errors")

Let $G$ be the tested growth of internal energy, $O$ the outflow and $P$ the reversible pressure term, including compression on the sheet. Adopt the sign convention of WP 42. The first five entries are tested contributions from the shock, drag, fluid viscosity, solid viscosity and interfacial slip. Their sum is $G+O-P$.

For three successive readouts $D_s,D_t,D_f$ of the same quantity on the same test, the other entries are
$ e_s=D_s-G, quad e_t=D_t-D_s, quad e_f=D_f-D_t. $
We assign these differences to spatial discretization, time stepping and stopping. Their interpretation depends on how the three readouts were produced. No sign assumption is made on the differences.

#lead[Invariant ledger.][For every compact test and all three readouts,
$ H_"shock"+H_"drag"+H_"fluid"+H_"solid"+H_"slip"
  +e_s+e_t+e_f = D_f+O-P. $
Every entry is unchanged when the pair of thermal histories is varied with the readouts held fixed. When $b>0$, a single nonnegative test around the time-one shock event makes all five physical entries strictly positive at once.]

#proof[The two increments add to one, so the sum of the thermal currents changes from the background by the same mass current $L$ for every history. This current has zero divergence and no sheet jump. The two added supplies cancel. The mechanics, dissipation and sheet losses are fixed. The sum of the three differences is $D_f-G$. The test for strict physical production is the common witness in WP 48.]

This identity specifies what the five entries measure. The internal transfer $J$ is a signed contribution to the individual energy rows and cannot be recovered from those entries alone.

#verified("invariants","joint_window","induced_heat","induced_system")


#sc(14,"A local law that selects a delay")

Fix a positive seed $delta <= 1/8$ and a continuous delay profile in $[0,1/4]$. At a given material label write $theta$ for its value. The material clock can be inverted using
$ A = p + (theta p)/(p+delta), quad
  p=(A-theta-delta+sqrt((delta+theta-A)^2+4 delta A))/2. $
The expression on the right gives the unique nonnegative root. At zero clock it is zero even when the delay vanishes. Define
$ S=p^2+2 delta p, quad H(w)=(sqrt(delta^2+w))^3/(delta^2+w+theta delta). $

#lead[Local feedback.][With the two independent temperature inputs and the functions of §3, set
$ F_(delta,theta)(x,u,r)=2 V H(a(z)) k(z). $
The liquid increment $S$ solves its characteristic equation, starting from zero. It satisfies $0<=S<=1/8$. At every site with $V>0$ the response is strictly positive exactly when $u<r$.]

#proof[Implicit differentiation gives $d A/d p=1+theta delta/(p+delta)^2$ and $d S/d p=2(p+delta)$. Thus $d S/d A=2H(S)$. Since $0<=p<=A<=1/4$, the cutoff stays at one. The sign for any temperature inputs follows from the strict positivity of the denominator, numerator and the active part of the cutoff.]

A delay is supplied to the material law. Its argument $w$ during a computation comes from the current temperatures. No measured future state is used to evaluate the formula. The clock inversion is used here to prove what the formula does.

#verified("root_unique","state_deriv","law_positive","entropy_production","selected_path")

#sc(15,"Where the largest error occurs")

Put $h=max(A-theta,0)$. Along the trajectory the two errors obey
$ 0<=S-h^2<=2 delta A, quad 0<=H(S)-h<=delta+sqrt(theta delta)/2. $
The first error increases weakly with the clock. The second increases up to ignition and decreases weakly afterwards. Its maximum on $[0,T]$ occurs at $min(T,theta)$. The factor $2 V$ relating this second error to physical power varies with time.

#let errfig(d,t) = z => {
  let a=z/4
  let p=(a - t - d+calc.sqrt((d+t - a)*(d+t - a)+4*d*a))/2
  let u=p+d
  (u*u*u/(u*u+t*d)-calc.max(a - t,0))*64
}
#overlay-plot(385pt,122pt,
  ((errfig(1/256,1/8),ink),(errfig(1/1024,1/8),teal),(errfig(1/4096,1/8),rust)),
  ticks,((0,[0]),(0.5,[½]),(1,[1])))
#caption[Figure 2.][Scaled velocity error $64(H(S)-h)$ against $4A$ at $theta=1/8$. Top to bottom at ignition, the seeds are $1/256$, $1/1024$ and $1/4096$.]

#proof[The slack in the first upper bound is $(p-h)^2+2p(h-(A-theta))$. For the second bound, compare $H(S)$ directly with $A-theta$ on the upper branch. At ignition it reduces to $(delta+p)^2/(delta+2p)$. Dividing this value by $sqrt(delta)$ gives limit $sqrt(theta)/2$.]

As $delta$ decreases to zero, $(S-h^2)/delta$ tends to $0$ before ignition, $theta$ at ignition and $2 A$ afterwards. This pointwise limit can jump.

#verified("energy_radius","velocity_radius","peak_limit","threshold_limit","late_limit")

#sc(16,"The exact temperature sensitivity")

Measure changes in a pair of input temperatures by the larger absolute change. The scalar argument $z$ is 1-Lipschitz in this metric. Opposing the changes in the two temperatures realizes the full variation of $z$.

#lead[Sharp uniform gain.][For $0<delta<=1/8$ the smallest Lipschitz constant valid at all sites and for all delay profiles taking values in $[0,1/4]$ is
$ K_delta=C 9/(16 delta). $
This measures dependence on the temperatures with the space-time point held fixed.]

#proof[Write $s=theta delta$ and let $u,r>=delta$ be square roots of the shifted active inputs. For the factor $r^3/(r^2+s)$ the divided difference has numerator and denominator
$ N=u^2 r^2+s(u^2+u r+r^2), quad D=(u^2+s)(r^2+s). $
The identity $9D-8N=(u r-3s)^2+s(u-r)^2$ bounds this quotient by $9/8$. The square root contributes at most $1/(2 delta)$. The cutoff can only reduce positive increments. A decrease from this cutoff has slope magnitude at most four, bounded by $9/(16 delta)$. Multiply by $2 abs(V)<=C$.

For sharpness, take the constant delay $delta/3$, label zero and $t=1/sqrt(3)$. At the start of the active branch, let one root decrease to the other at $delta$. The two squares in the identity vanish in the limit, while the cutoff stays at one. Both the square root bound and the speed bound are sharp here.]

This divergent gain still gives uniqueness for each positive seed. Indeed a pair $(B+w,B+1-w)$ preserves distances in $w$. The one-variable right side inherits the gain and the characteristic uniqueness theorem applies on both halves of time.

#verified("chord_bound","kernel_sharp","law_sharp","temp_isometry","path_only")

#sc(17,"A sharp radius for changing the law")

How far does the feedback move even at temperatures the selected trajectories never visit? Measure the absolute difference from $F_0$ uniformly over all points, inputs and delay profiles in $[0,1/4]$. Write $d=delta^2$ and $s=delta/4$.

#lead[Exact radius.][For $1/16<=delta<=1/8$ the answer is $C delta$. For $0<delta<=1/16$, put
$ f(t)=sqrt(t-d)-t^(3/2)/(t+s). $
There is a unique zero $t_*$ in $[s,2s]$ of
$ (d-2s)t^3+(6d s-3s^2)t^2+(9d s^2+4s^3)t+s^4. $
The answer is $C max(delta,f(t_*))$. Both formulas agree at $1/16$. The radius divided by $sqrt(delta)$ tends to $C/4$.]

#proof[The regular response exceeds the singular kernel by at most $delta$, attained at zero delay and zero split $z$. The opposite discrepancy is greatest at delay $1/4$. With $t=d+a(z)$ it is $f(t)$ before applying the cutoff. Its derivative for $t>d$ has the sign of the cubic, obtained by comparing the two positive derivative terms after squaring. Dividing by $t^2$ gives a strictly decreasing expression for small seeds. The interval above brackets its root, and the cutoff equals one there. For larger seeds the bound $max(delta,sqrt(delta)/4)$ is already $delta$. In both cases the speed peak realizes the factor $C$.]

Testing $t=s$ at small seeds gives a lower bound $sqrt(1/4-delta)-1/4$ for the kernel radius divided by $sqrt(delta)$. The upper bound tends to $1/4$. A positive, strictly ordered input pair can realize the worst discrepancy.

#verified("index_critical","defect_max","high_seed","radius_optimal","radius_asymptotic")


#sc(18,"One regular problem for each positive seed")

The desired delay can be continuous with no transverse derivative. For each $delta$ choose a continuously differentiable function $eta$ such that
$ theta <= eta <= min(theta+delta,1/4). $
Apply the smooth lower approximation from WP 50 to $1/4-theta$. Do this separately on the two sides of time zero.

#lead[Uniform recovery.][Use §14 with the rounded delays on the corresponding half-lines. The resulting continuous response has a unique distributional pair. It has $C^1$ cell extensions. The bulk and face laws hold almost everywhere with respect to their own measures. For every constituent, on both future cell closures, the errors satisfy
$ abs(Delta e)<=delta/2, quad abs(Delta "entropy")<=delta/2, $
$ abs(Delta "input")<=C(delta+sqrt(delta)/4). $
The mechanical fields coincide. The two energy increments and exchange power converge uniformly on all of space-time.]

#proof[Increasing the delay decreases the state and the velocity. The seed error has the opposite sign. Hence the energy error is at most $2A max(delta,eta-theta)$, and the velocity error at most $max(delta+sqrt(theta delta)/2,eta-theta)$. The two paths have value and gradient zero at time zero. The laws meet there since $V=0$. The log estimate uses temperatures at least one for the two changing components. Finally apply §16 to each half-line and §5 to the pair.]

#slot[Scale.][For $delta=1/4096$ the energy tolerance is $1/8192$, the uniform input tolerance is $17C/4096$, and the all-input law tolerance is at most $C/256$. The last two bounds compare different quantities.]

#verified("round_exists","velocity_round_up","trajectory_smooth","unique_pair","comparison")

#sc(19,"The converse for general local limits")

For a family indexed by $delta$ tending to zero from above, allow any continuous two-temperature response. Suppose its distributional solutions have the same mechanics. Let the responses converge locally uniformly in the joint variables $(x,u,r)$ to $F_0$ and the two increments converge locally uniformly in $x$.

#lead[Closure under varying laws.][The following three conditions on $(w,v)$ are equivalent.

+ It is a distributional solution for the singular law.
+ It is obtained by the regular construction in §18 with uniform convergence of the laws, both states and the realized power.
+ It is a locally uniform limit as described above.

In particular, no bound on the gains of an entire approximating family is needed for the last implication.]

#proof[Section 18 gives the first implication. Uniform convergence implies local uniform convergence. To prove the converse, the two energy equations give the sum of the increments identically one for each member, and hence in the limit. The arguments of the response converge locally uniformly. Continuity of the limiting law then gives locally uniform convergence after composition, including along each fixed characteristic.

The derivatives on that line equal the applied responses. Passing to the limit in the derivative identity gives the characteristic equation everywhere, with its initial value preserved. Sections 6 and 8 give the singular weak equation and the delay representation. The construction in §§11–13 gives back all the tested conditions, including strict entropy.]

The last step is important. Positivity of a sequence of numbers alone gives only nonnegativity in the limit. Here the structure of the limiting solution gives strictness.

#verified("compose_local","characteristic_closed","mixed_closed","recover_all","coupled_closure")

#sc(20,"Keeping the singular response unchanged")

There is a second approximation in which the response is identical at every step. Keep $F_0$ and round only the delays in the solution formula $max(A-theta,0)^2$. Write $epsilon$ for the upper error of the rounded delays. Each approximate pair now belongs to the original class with continuously differentiable cell extensions.

#lead[Closure at a fixed law.][For any choice of a covering by physical cell closures, project a zero-seed WP 48 solution to the two increments by reading the extensions only where they represent the physical state. The locally uniform closure of the resulting pairs is exactly the set of distributional solutions for $F_0$. Every such pair can be approximated with global energy error at most $epsilon/2$ and power error at most $C epsilon$.]

#proof[Each positive-part square is continuously differentiable. Both gradients vanish at the initial plane, so the two halves give one continuously differentiable history. The root error is bounded by the delay error $epsilon$. The sum of the two roots is at most $1/2$ and the speed multiplier is bounded by $C$. These give the asserted uniform errors and the same log estimate as in §18.

Conversely, start from any solution in the earlier class. Transmission makes the two readings agree on the common boundary. The joined increments are continuous. Add the two cell identities, cancelling the boundary fluxes. This gives the weak transport equations on all of space-time. The local limit argument from §19 applies with a constant family of responses.]

The two closures coincide. The regular construction supplies uniqueness before taking the limit. The fixed-law construction has the smaller power tolerance at the same rounding scale and permits multiple solutions at every step.

#verified("projection","smooth_history","unchanged_law","exact_parts","fixed_closure")

#sc(21,"A strict enlargement at the shock")

Take $theta(y)=min(c(y),(1+abs(y_3))^2/16)$ for both halves of time. The cap at $c$ leaves the positive-part formula unchanged. At $t=1$ along $(x_1,x_2,x_3)=(M-Q,0,s)$, the clock is even in $s$ and equals $1/8$ at zero. The two one-sided derivatives of the liquid increment there are $+1/64$ and $-1/64$.

#lead[The corner.][This history satisfies the distributional system and admits both recoveries. It has no classical extension of the required kind. Even on just one chosen side of the moving shock, no WP 48 solution agrees with its liquid energy almost everywhere in that cell intersected with $0<=t<=1$, $abs(y_j)<=1$ for every $j$.]

#proof[Section 8 supplies the distributional pair. If there were almost-everywhere agreement in this intersection, continuity would give equality along the section. Every neighborhood of each such point with $abs(s)<=1$ intersects the region in positive volume. The extension on that side would then have to realize both derivatives on the transverse section, which is impossible.]

For a second comparison, evaluate three limits at the same shock event, now at $s=0$. All three admit approximations by uniquely solvable thermal problems with laws tending uniformly to $F_0$.

#tbl((1.4fr,.75fr,.75fr,.75fr),
 [*Delay profile*],[*$theta(0)$*],[*$w$*],[*$J$*],
 [Immediate],[0],[$1/64$],[$1/32$],
 [Corner],[$1/16$],[$1/256$],[$1/64$],
 [Waiting throughout],[$1/4$],[0],[0])

#caption[Table 2.][The three limits have identical mechanical fields and tested heat entries. The liquid energy and exchange power distinguish them. The table evaluates the formulas with $A=V=1/8$.]

#verified("corner_system","strict_gap","arbitrary_delay","fixed_is_dense")

#sc(22,"Proof map and verification")

#tbl((1.65fr,.38fr,1.77fr),
 [*Module group*],[*New*],[*Role*],
 [#mono[seed_curve]],[55],[Inverse clock and two errors],
 [#mono[law, curve]],[82],[Response gain and uniform radius],
 [#mono[weak]],[31],[Tested shear transport, converse and residual certificate],
 [#mono[classify]],[53],[Canonical delay, metric identities and local limits],
 [#mono[paste, uniform]],[56],[Joining across time zero and uniform recovery],
 [#mono[entropy, weak_entropy, weak_sign]],[66],[Thermal entropy, tested balance and strict sign],
 [#mono[rows, mixed]],[50],[Component equations, two independent fields and closure],
 [#mono[report]],[19],[Strict enlargement and closure at a fixed law])

#caption[Table 3.][Names omit #mono("selection_") except for #mono[seed_curve]. The index in #mono[records/selection_report/claims.tsv] lists all 412 new named results with their Lean declarations.]

#slot[Replay.][From #mono[research/] run #mono[python3 -B verify_example.py selection_report] with the pinned Lean toolchain and Mathlib. The replay builds the dependency graph in isolation, checks the axiom lists and rechecks the proof terms. Diagrams illustrate formulas in the text.]

#slot[Limits of the result.][The flow, the plane shock and the constitutive family are specified. The approach does not determine a moving boundary from arbitrary initial data. These equations have no transverse diffusion. Changing these equations raises a separate selection question.]

#sc(23,"Relation to prior results")

For rough transport velocities, regularizing the velocity can give multiple limiting solutions. Ciampa, Crippa and Spirito studied this failure of selection #refs(1). De Lellis and Giri gave examples with bounded velocities, including a three-dimensional autonomous one #refs(2). Pitcho proved a density result for vector fields with this behavior #refs(3). Here the velocity for each changing energy is a fixed smooth shear. It is the local heat transfer that varies under regularization.

Bressan, Mazzola and Nguyen approximate deterministic semigroups of scalar ordinary differential equations with possibly discontinuous right sides by smooth flows, with pointwise convergence #refs(4). In our setting the initial pair is fixed. Waiting times may depend on the material label and on the sign of time. We impose no autonomous semigroup requirement. We give simultaneous uniform estimates for states and power and recover the tested mixture balances.

The Isabelle/HOL development by Immler and Hölzl includes formal ordinary differential equation theory #refs(5). Our Lean proof uses characteristic differentiation in a transport argument and checks both directions of two closure equalities. We make no claim of priority.

== References
#tight[
#set text(size:10.7pt)
#set par(leading:5.1pt,spacing:7pt)
#ref(1)[G. Ciampa, G. Crippa and S. Spirito. #link("https://arxiv.org/abs/1902.08084")[Smooth approximation is not a selection principle for the transport equation with rough vector field]. arXiv 1902.08084.]
#ref(2)[C. De Lellis and V. Giri. #link("https://arxiv.org/abs/2011.12093")[Smoothing does not give a selection principle for transport equations with bounded autonomous fields]. arXiv 2011.12093.]
#ref(3)[J. Pitcho. #link("https://arxiv.org/abs/2404.19687")[On the lack of selection for the transport equation over a dense set of vector fields]. arXiv 2404.19687.]
#ref(4)[A. Bressan, M. Mazzola and K. T. Nguyen. #link("https://arxiv.org/abs/2107.01961")[Diffusion Approximations of Markovian Solutions to Discontinuous ODEs]. arXiv 2107.01961.]
#ref(5)[F. Immler and J. Hölzl. #link("https://isa-afp.org/entries/Ordinary_Differential_Equations.html")[Ordinary Differential Equations]. Archive of Formal Proofs, 2012, with subsequent updates.]
]
