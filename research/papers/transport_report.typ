#import "style.typ": *
#show: paper.with(
  id: "WP 50",
  title: "Sharp residual tolerances for heat transfer across a moving shock",
  short: "Two thermal fields on independently cut cells",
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
#set text(size:13pt)
#set par(leading:12pt,spacing:12pt)
#show math.equation: set text(size:12.25pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)

#let chart(w,h,f,color) = {
  let pp(t) = (w * t, h * (1.0 - f(t)))
  place(top+left,line(start:(0pt,h),end:(w,h),stroke:0.6pt+rule))
  place(top+left,line(start:(0pt,0pt),end:(0pt,h),stroke:0.6pt+rule))
  for i in range(96) {
    place(top+left,line(start:pp(i/96),end:pp((i+1)/96),stroke:(paint:color,thickness:1.4pt,cap:"round")))
  }
}
#let mini-pair(lf,rf,ltitle,rtitle,lx,rx) = block(above:12pt,width:100%,height:99pt,breakable:false,{
  let show-data(f,title,xt) = block(width:190pt,height:95pt,{
    tag(0pt,0pt,title,ink:ink)
    place(top+left,dy:20pt,chart(190pt,56pt,f,teal))
    tag(0pt,80pt,xt)
  })
  grid(columns:(1fr,1fr),column-gutter:8pt,show-data(lf,ltitle,lx),show-data(rf,rtitle,rx))
})

#label[Abstract] \
A small residual can certify one physical history even when the initial data allow several. We derive an exact test for simultaneous errors in liquid and solid energy and in exchange power. It applies to a specified eleven-constituent flow on a material tube. The numerical partition can cut the moving shock, and the two energies can have independent errors. When all three error budgets vanish the infimum of each error is zero, yet exact agreement may be impossible. For a regularized exchange law we compute the least energy tolerance by certified rational enclosures. All theorems are checked in Lean 4.

= 1#h(.65em)What can a residual certify?

Let $m$ bound the sum of initial error, equation residual and a measured discrepancy in flux divergence and supply. Take $0 <= m <= 1/16$. At singular exchange, every accepted trial has one physical solution within the requested uniform energy and power tolerances $R$ and $P$ precisely when

#lead[Joint test.][Both tolerances must be positive and
$ R >= m + sqrt(m)/4, quad P >= (3 sqrt(3))/16 sqrt(m). $
The same physical solution must work on the whole tube for both phases and all three quantities. Its two applied powers have an additional allowance for the supplied discrepancy.]

At $m=1/256$ the energy tolerance $5/256$ works with power tolerance $1/48$. Tightening power to $1/50$ breaks the guarantee. A single trial witnesses both sharp bounds at different times. At $m=0$ the strict inequalities matter because the numerical partition may support a corner in a direction tangent to the physical shock.

#slot[Scope.][Sections 2–9 give the singular result. Sections 10–18 treat the regularized problem and its computation. The mechanical background, constitutive law and regularity class are part of the claim.]

#sc(2,"A material tube in three dimensions")

Use nondimensional variables $(t,x_1,x_2,x_3)$. In WP 48 the laboratory Mach number $M>=0$ is prescribed at the designated upstream event. The normal Mach number relative to the wave is $Q>1$. The front is $x_1=(M-Q)t$. The two transverse parameters $Y,Z$ are arbitrary, and the two shear rates $b,a$ are nonnegative. A moving gas shock, two sliding constituents and eight shearing constituents form the mechanical background $g$.

Select a unit-density liquid and solid with common material derivative and base energy
$ D = partial_t + (M+b x_2) partial_(x_1), quad e_"b" = 1+b^2 t. $
Use material labels and a gate
$ y=(x_1-(M+b x_2)t + Q,x_2,x_3), quad
  alpha(y)=product_(j=1)^3 ((1-y_j^2)/(1+y_j^2))^2 . $
The tube $W$ has $0<=t<=1$ and $abs(y_j)<=1$. The wall has at least one equality in a label coordinate. The gate vanishes there. Define
$ C(t)= t^2/(4(1+t^2)), quad A=alpha C(t), quad V=D A=alpha t/(2(1+t^2)^2). $
Here $0<=A<=1/8$. The centre path meets the shock at $t=1$.

#slot[Physical class.][The two specific internal energies are $e_"b"+w$ and $e_"b"+1-w$. Exchange adds $J$ to the liquid supply and subtracts $J$ from the solid supply. On a smooth history $D w=J$, with $w=0$ initially and at the wall. The larger class #mono[Onset.Closed] permits separate cell extensions. It imposes local balances, transmission, initial and lateral data, positive forward energies, caloric logarithms, the weak system and a strict total entropy test. We use its full restriction in the upper bound and its necessary equations in the lower bound.]

The regularized law with $0<delta<=1/4$ gives $w=A^2+2 delta A$ on the forward tube. At $delta=0$ every nonnegative smooth material delay $theta(y)$ yields a solution $w=(A-theta(y))_+^2$. Here $s_+=max(s,0)$.

#verified("physical_class","envelopes","computed_shock")

#sc(3,"Two measurements of the transfer")

Write $f_0=e_l^h-e_"b"$ and $f_1=1-(e_s^h-e_"b")$ for the measured liquid gain and solid loss. They need not agree. Each numerical cell admits $C^1$ extensions of the two quantities. They agree component by component where physical supports of the cells restricted to $W$ overlap. Put $u=(f_0+f_1)/2$ and
$ H_delta (u)=sqrt(delta^2+ min(1,max(0,u))) min(1,max(0,2-4u)), $
$ J_delta (u)=2 V H_delta (u), quad 0<=delta<=1/4. $
This is the same feedback evaluated on the measured pair. The numerical cells are measurable, form a finite partition almost everywhere, and their domain includes $W$. Their surface labels can differ from those of $g$.

#slot[Three budgets.][All are nonnegative. The initial bound $eta$ applies to $abs(f_i)$ on each physical support at $t=0$. The tolerance $epsilon$ applies to every original bulk row of every constituent in each numerical cell almost everywhere on $W$. To define $xi$, replace only the specific energy of the background constituent by the measured energy. Denote its resulting total flux by $F^*$, the numerical total flux by $F^h$ and the two supplies by $S^h,S^g$. Require on each cell intersection]
$ abs("div" F^h - "div" F^*) + abs(S^h-S^g - sigma_i J_delta (u)) <= xi, $
where the divergence difference denotes the difference of the two evaluated divergences, and $sigma_0=1$, $sigma_1=-1$.

#proof[In the hybrid field the increment of the energy divergence is $sigma_i D f_i$. Subtract the background energy equation and use the triangle inequality. The continuous quantity $abs(D f_i-J_delta (u))$ is at most $r=epsilon+xi$ almost everywhere. The bound extends to the support because a strict violation would hold on a relatively open set of positive restricted measure.]

The trial is an input to a bulk audit. Its numerical faces need not satisfy a new weak formulation. Each physical solution returned in the shock application does satisfy the specified transmission and weak laws.

#verified("energy_split","energy_defect","defect_bound","cut_upgrade")

#sc(4,"Comparison on a closed cover")

The intersection of a material path with a cell need not be one interval. The cover by physical supports can have infinitely many switches. We first prove a comparison principle which has no switching times in its hypotheses.

#lead[Maximum principle.][On a finite closed cover of a compact time interval let finitely many continuous coordinates have matching values across overlaps. All start nonpositive. At any positive coordinate maximum at a time $s$, suppose that in every active cell its extension has derivative at most $K$ times its value. Then all coordinates remain nonpositive.]

#proof[Multiply by $exp(-(K+1)t)$ and choose a positive global maximum over cells, coordinates and time. Its time is after the left endpoint. One cell meeting this time occurs arbitrarily close on the left, since a finite union of the other closed sets can be excluded locally. In that cell the same coordinate attains the same maximum by matching. Its weighted derivative is strictly negative, forcing larger values immediately to the left, a contradiction.]

#slot[Application.][The supports cover each path because the tube is the closure of its interior and the numerical cells cover almost everywhere. Pull their closed sets back by the continuous path. The rates of the extensions may disagree at a common instant. From §3, for each active extension,]
$ abs(f'_i - 2 V H_delta (u))<=r, quad abs(f_i-u)<=eta+r t . $
The second bound in the singular case follows by applying the principle to the two half-differences after subtracting the common forcing. At $delta=0$, $H_0>=0$ also gives $f_i>=-eta-r t$. The comparison will be used again on subintervals with an arbitrary left endpoint.

In the regularized comparison the active coordinate need only sample a mixture between the smallest and largest coordinates. In the singular proof the arithmetic mean is essential to the cancellation. No ordering between the two observed energies is assumed at the input.

#verified("closed_comparison","cut_fill","segment","spread","offset_bound","bottom")

#sc(5,"Reconstructing a single history")

Take $delta=0$, $0<m<=1/16$ and $eta+r<=m$. Along any material path abbreviate $A(t)=alpha C(t)$. Comparison from zero gives
$ f_i (t)<= (A(t)+sqrt(m))^2, quad u(t)<=1/4. $
Indeed compare with $A(t)^2+2 A(t) sqrt(m)+eta+r t$ at the largest component. The positive square-root offset bounds the derivative of the comparison at a crossing. Throughout this band $H_0(u)=sqrt(u_+)$.

#slot[Use the last observation.][Let $d=(A(1)-sqrt(u(1)_+))_+$ and $w_d (t)=(A(t)-d)_+^2$. Two reverse inequalities hold at every time $s$,]
$ w_d (s) <= (u(s)+r(1-s))_+, $
$ u(s)-w_d (s)<=r(1-s) quad "if" quad sqrt(u(1)_+) <= A(1). $

#proof[Fix $v>0$ and write $q(t)=A(t)-A(s)+v$. If $u(s)+r(1-s)<=v^2$, then $u(t)<=q(t)^2-r(1-t)$ to time one. If $v^2<=u(s)-r(1-s)$ the reverse comparison gives $q(t)^2+r(1-t)<=u(t)$. At a positive violation the root difference is bounded by the violation divided by $v$. Apply §4 on $[s,1]$. Evaluate at one and then choose $v$ at the proposed square-root threshold or use an intermediate positive $v$ to exclude a strict violation.]

When $sqrt(u(1)_+)>A(1)$ the selected delay is zero. The forward estimate at the top of this page controls the excess over the earliest possible history. This alternative is needed because no physical solution can start before the initial data.

#verified("peak","active_band","toward_final","forward_gain","reverse_low","reverse_high")

#sc(6,"A smooth delay with a power guarantee")

The terminal average is a continuous function of $y$ on the closed label cube. Indeed its restrictions to the finitely many closed endpoint sets are continuous and agree. Thus the inferred delay $d(y)$ is continuous. It can have corners.

#lead[One-sided smoothing.][For any positive continuous tolerance $e(y)$ on a closed subset of a finite dimensional label space, there is a globally smooth, nonnegative $theta$ with $theta<=d<theta+e$ on that subset. In particular all zeros of $d$ are preserved.]

#proof[Near any point with $d<e$ take the constant zero. Otherwise take a constant strictly between $d-e$ and $d$. The admissible value sets are convex. Smooth local selection by a partition of unity works also off the closed set, where the only constraint is nonnegativity.]

Choose $e=2m<=sqrt(m)$ and $w=(A-theta)_+^2$. Moving the delay by $e$ costs at most $2 A e$ in $w$. Combine §5 with $abs(f_i-u)<=eta+r s$ to get $abs(f_i-w)<=m+sqrt(m)/4$. For excess above the earliest history, expand the forward square.

#slot[Why power is sharper.][Taking a square root of this energy error would lose an exponent. For excess of $sqrt(u_+)$ use the second reverse inequality, or the forward square when $d=0$. For the other direction, if $A(s)<=sqrt(m)$ we are done. Otherwise $s/4>=A(s)>sqrt(m)$, hence]
$ sqrt(r(1-s)) + 2m <= sqrt(m). $
The first reverse inequality and subadditivity now give $abs(sqrt(u_+)-sqrt(w))<=sqrt(m)$. Multiply by $2 V$. All the comparisons use this same $theta$ and preserve the original time variable.

#verified("glue_on","selectOn","root_room","power","select_one","recover")

#sc(7,"Simultaneous sharpness")

#lead[Theorem 1.][For $0<m<=1/16$, on any finite numerical partition, each accepted trial has a solution in §2 satisfying both bounds in §1. No smaller common bounds work over all trials. Both conclusions hold with or without a zero numerical wall condition.]

#proof[The history from §6 meets the physical equations and all additional conditions in §2. The global maximum of $2 V$ on the tube is $3 sqrt(3)/16$. The two applied supplies differ from the exact ones by at most $xi+P$ almost everywhere on cell intersections. Because the exact energies are at least one and the energy radius is at most $1/8$, the measured energies are at least $7/8$, with log errors at most $8 R/7$.

For necessity use a single perturbed history
$ f_0=f_1=(A+alpha sqrt(m))^2 . $
It starts with error at most $m$, satisfies the wall condition and solves every bulk equation with zero residual and zero discrepancy. On each path every admissible physical solution has transfer between zero and $A^2$. Its exchange is at most $2 V A$. These bounds follow from the equations along paths and the matching of physical traces. They apply also to solutions given by separate cell extensions.

On the central path $alpha=1$, the excess energy at time one is at least $m+sqrt(m)/4$. At $t=1/sqrt(3)$ the excess power is at least $(3 sqrt(3)/16)sqrt(m)$. Both lower bounds apply to every choice of the physical solution.]

The log and applied-supply bounds are consequences. We do not assert independent optimal constants for them. A bound for each *fixed split* of $m$ is a different question. For example, the pulse used here spends its entire budget on the initial condition.

#mini-pair(s=>(1+8*s*s/(1+s*s))/5,
 s=>16*s/(3*calc.sqrt(3)*calc.pow(1+s*s,2)),
 [Energy excess at $m=1/256$],[Exchange excess at $m=1/256$],
 [$0$ #h(65pt) $t$ #h(89pt) $1$],[$0$ #h(65pt) $t$ #h(89pt) $1$])
#caption[Figure 1.][Central pulse versus the earliest physical history. Each curve is divided by its own sharp maximum. The power peak comes first.]

#verified("pulse_terminal","pulse_peak","compare","lower_energy","lower_power","budget_iff")

#sc(8,"An exact residual and a missing limit")

#lead[Theorem 2.][At $m=0$ any pair $R>0$, $P>0$ works uniformly. Neither tolerance may be zero, even if the other is arbitrarily large.]

#proof[Apply Theorem 1 with a sufficiently small positive budget. For failure at zero split both shock cells by the transverse plane $x_3=0$. Use the two smooth delays $(1+y_3)^2/16$ and $(1-y_3)^2/16$ on the respective sides. The measured history is continuous and has the value
$ w_c (t,y)=(A(t,y)-(1+abs(y_3))^2/16)_+^2 . $
The two numerical extensions obey all the bulk tests exactly, use exact supplies and agree at their common face. They satisfy both initial and wall data. On the terminal cross section $(t,x_1,x_2,x_3)=(1,M-Q,0,s)$ the centre has $A=1/8$ and delay $1/16$. The magnitude of the jump in transverse derivative is $1/32$. The entire cross section for $abs(s)<=1$ lies in the support of each physical shock cell restricted to the tube. Each physical extension is differentiable there. Matching either energy on even one physical side would force the corner to be differentiable. The contradiction persists for almost-everywhere agreement by continuity on the supports.

To exclude $P=0$, observe that both gains of an exact trial coincide and lie between zero and $A^2$. This follows from §4 and the forward square bound as $m$ decreases to zero. In that interval $2 V sqrt(u)$ determines $u$ whenever $V>0$. At $V=0$ one has $A=0$ and the interval is a singleton. Thus matching power would imply matching energy.]

This nonattainment concerns the specified physical partition. Allowing the physical class itself to carry the extra face changes the problem.

#mini-pair(s=>{
    let u = calc.abs(s - 0.5)
    let g = (1-u*u)/(1+u*u)
    calc.pow(calc.max(2*g*g - (1+u)*(1+u),0),2)
  },s=>{
    let u = calc.abs(s - 0.5)
    let g = (1-u*u)/(1+u*u)
    let h = calc.sqrt(u*u+0.0025)
    calc.pow(calc.max(2*g*g - (1+h)*(1+h),0),2)
  },[Measured corner],[Smooth delay, rounding scale $1/20$],
  [$-0.5$ #h(62pt) $s$ #h(63pt) $0.5$],[$-0.5$ #h(62pt) $s$ #h(63pt) $0.5$])
#caption[Figure 2.][Terminal liquid gain times 256. Replacing $abs(s)$ in the delay by $sqrt(s^2+1/400)$ illustrates a smooth physical approximation on the section.]

#verified("front_failure","positive_tolerance","exchange_injective","exact_intersection")

#sc(9,"Exact initial values change the exponent")

Let $eta=0$ and $r=epsilon+xi$ with $0<r<=1/64$. Fix the split between the last two budgets. One physical solution suffices with
$ R=3/4 r^(2/3), quad P=(3 sqrt(3))/16 sqrt(r). $
Any uniform energy radius is at least $r^(2/3)/4$, even if no effective restriction is placed on power.

#slot[Upper bound.][Write $r=tau^3$. Up to time $4 tau$, comparison with the forward square uses the smaller running budget $r s<=4 tau^4$. For later times track the largest excess $f_i-A^2$, multiplied by $1+s^(-2)$. Its barrier is]
$ 3 tau^2/2 + tau^3(s-s^(-1)). $
At a positive violation, use $u<=max(f_0,f_1)$ and the derivative of the weight. The latter cancels the term linear in the excess because $(1+s^(-2))A=alpha/4$. The barrier dominates the weighted excess at $4 tau$ and stays at most $3 tau^2/2$ while the weight is at least two. Combine this with §5. The choice $e=2r<=tau^2$ in §6 still works.

#slot[Lower bound.][Use the common numerical history]
$ (A+alpha (tau^2 t^2)/(tau^2+t^2))^2 . $
Its row error is at most $tau^3$. At the terminal centre its excess over the earliest physical history is at least $tau^2/4$. For a prescribed split, add the part of the signed defect clamped to $[-xi,xi]$ to the nominal liquid supply and subtract it from the solid supply. The remaining row error is at most $epsilon$. The construction also satisfies the wall condition.

#verified("precise","optimal_exponent","kick_error","kick_terminal","fresh_upper","fresh_lower")

#sc(10,"Regularization and a sharp linear estimate")

We turn to $0<delta<=1/4$. First consider a single $C^1$ numerical history $w$ on space-time. Add $w$ to one energy, add $1-w$ to the other and apply the signed feedback to the background supplies. The original bulk tests are equivalent on the tube to
$ abs(D w-J_delta (w))<=epsilon . $
Call this the signed class. The forward class also requires the wall condition, $0<=w<=1/4$ on the tube and $D w>=0$ there. From §11 on both scalar classes have exact initial transfer zero. In the present section we include initial error.

#slot[An invertible variable.][On an isolated material path put]
$ L(z)=2 delta z + (z_+)^2, quad F(u)=u/(delta+sqrt(delta^2+u_+)). $
These are inverses. The physical value is $L(A)$. For a residual $rho=D w-J_delta (w)$ let $m_s=abs(w(0))+integral_0^s abs(rho(t)) dif t$. Comparison in the transformed coordinate gives
$ L(A-m_s/(2 delta))<= w(s) <=L(A+F(m_s)), $
hence $abs(w(s)-L(A))<=(1+A/delta)m_s$. The lower barrier uses the smallest slope of $L$. At positive values the derivative of $F$ decreases, which permits the smaller upper shift. The cutoff only decreases the increasing part of the drift at a large positive overshoot.

#lead[Sharp linear factor.][For the signed scalar class with initial error at most $eta$, the least multiplier of $eta+epsilon$ is $1+1/(8 delta)$. Small initial offsets, transported with exact equations, force this factor at the centre. A residual with exact initial data behaves differently.]

#verified("phase_lift","bracket","integrated","tube_rows","offset_solution","optimal_rows")

#sc(11,"How error grows near singular exchange")

Let $R_s$ and $R_f$ be the least uniform energy radii in the two scalar classes with exact initial data. At fixed $delta$ the signed radius satisfies
$ lim_(epsilon arrow.r 0^+) R_s/epsilon = K_delta
 = (delta+1/8) integral_0^1 (dif s)/(delta+C(s)) . $
For $k=delta+1/4$, the integral equals
$ 1/k + (arctan sqrt(k/delta))/(4 k sqrt(delta k)). $
The upper estimate uses the phase variable with a time-dependent denominator. For necessity perturb the phase by a small multiple of $alpha integral_0^t (delta+C(s))^(-1) dif s$, then calibrate the defect. This perturbation vanishes initially and at the wall.

#slot[Two small parameters.][As $delta arrow.r 0^+$ with $0<epsilon=o(delta sqrt(delta))$, both $sqrt(delta) R_s/epsilon$ and $sqrt(delta) R_f/epsilon$ tend to $pi/8$. Without a relation on the parameters set]
$ S=cases(epsilon/sqrt(delta)+(epsilon/delta)^2 & "if " epsilon<=delta, 1+epsilon & "otherwise"). $
Then $S/128<=R_s<=2 S$. For $R_f$ replace $S$ by $min(S,1)$. The estimates include large residuals.

#slot[Physical limits.][The construction for a large signed defect can make liquid energy nonpositive when $epsilon>=2(1+b^2)$. The positivity and logarithm bounds in §7 use the small singular budget. For positive regularization we will use the forward constraints for analogous guarantees.]

#verified("closed_form","asymptotic","all_tolerances","physical_price","joint_limit")

#sc(12,"Which centre values can be reached?")

Fix $alpha=1$. For signed forcing $sigma$ let $Y(sigma)$ be the value at time one of
$ z'= 2 C'(t) H_delta (z) + sigma, quad z(0)=0. $
For $Y_+(sigma)$ take the positive part of the entire right-hand side. The proofs establish existence, comparison, uniqueness on the interval and continuity with respect to the forcing, using the globally Lipschitz truncated feedback.

#lead[Terminal reach.][The signed attainable interval is $[Y(-epsilon),Y(epsilon)]$, unchanged if a zero wall value is imposed. The forward interval is
$ [Y_+(-epsilon), min(1/4,Y(epsilon))]. $
Every point in each claimed interval is attained by a space-time field.]

#proof[Constant extremal forcings provide barriers. Intermediate terminal values follow from continuity. To realize a centre trajectory in the tube, apply $L(alpha F(z))$ to the centre profile $z$ and bound its defect after the change of amplitude. The scaled field respects the wall. The one-sided dynamics realizes a stopped transfer without ever decreasing it.]

The centre can stay at zero in the forward class exactly when $epsilon>=(3 sqrt(3)/16)delta$. The signed lower endpoint reaches $delta/4-epsilon$ exactly when $epsilon>=delta/4$. Thus the two changes in behaviour occur at different residuals. The upper endpoint $Y(epsilon)$ first hits $1/4$ at a unique threshold in $[7/64,1/4]$.

A centre interval alone is generally insufficient for a bound on all material paths. Section 16 gives an explicit range of failures.

#verified("raw_interval","forward_interval","stopped_iff","signed_floor_iff","threshold_unique")

#sc(13,"A maximum over one material parameter")

For $q=s,f$ let $Z_q (alpha,sigma,t)$ solve the auxiliary problem of §12 with $C'$ replaced by $alpha C'$. Use ordinary dynamics for $s$ and the positive part for $f$. Define the terminal quantities
$ X(alpha) = delta alpha/4 + alpha^2/64, quad L_q (alpha) = Z_q (alpha,-epsilon,1), $
$ U_s (alpha) = Z_s (alpha,epsilon,1), quad U_f (alpha)= min(1/4,U_s (alpha)). $

#lead[Theorem 3.][For both scalar classes and every $epsilon>=0$, the least sufficient radius over the whole tube is
$ R_q = max_(0<=alpha<=1) max(U_q (alpha)-X(alpha),X(alpha)-L_q (alpha)). $
This maximum exists even when no extremal numerical field attains the radius.]

#slot[Reduction of the time interval.][Comparison traps the trial between profiles. The deficit from the physical solution is bounded by its terminal counterpart on the same path. For an upper excess a cap can become active early, so the terminal comparison uses a different label. For $0<=s,t<=1$ put]
$ beta=(2 alpha t^2)/(1+t^2), quad h(s)=(s sqrt(1+t^2))/sqrt(2+(t^2-1)s^2). $
Then $beta C(h(s))=alpha C(t s)$, $h(1)=1$ and $h'(s)>=t$. In the transformed equation the drift follows the same clock and the positive forcing supplies at least as much as along the old path. Comparison transfers its upper bound to the new terminal value and preserves the exact target. Intersecting with the cap completes the upper estimate.

Continuity in the label yields the maximum. Necessity requires constructing smooth numerical fields across neighbouring labels, which is the subject of §14.

#verified("profile_law","low_mono","time_upper","radius_max","upper_rows","least_radius")

#sc(14,"Realizing the envelope with smooth fields")

A maximizer of a scalar auxiliary problem lives on a single material path. Simply assigning an independent extremizer to each label would not give the required spatial regularity. At $epsilon=0$ uniqueness gives radius zero. For positive tolerance the proof uses interpolation with slack.

#slot[Step 1.][Choose a label $beta$ and a residual allowance $0<=lambda<epsilon$. Construct a continuous family of forcing values of magnitude at most $lambda$. Negative extrema use the corresponding lower profiles. For a forward upper extremum select the centre forcing so its terminal value meets the capped target. Localize it as]
$ sigma(alpha) = max(sigma(beta)-L abs(alpha-beta),0). $
Choose $L$ large enough to keep the forward cap everywhere and reach zero forcing at the wall. Upper values at the vanishing label are taken by a limit if necessary.

#slot[Step 2.][Choose a finite net in $[0,1]$. Interpolate the sampled trajectories using nonnegative $C^1$ weights in the material label, supported near the sample points. Multiplying the bumps by squared distances, except at the relevant anchor, forces interpolation at the two special labels $0$ and $beta$ where required. Normalize by the positive sum. Each sample has a time derivative and the weights are constant along the material path.]

#slot[Step 3.][Local sensitivity of the profiles and the drift controls the difference between the weighted vector fields and the vector field at the interpolant. A sufficiently fine net absorbs this difference in $epsilon-lambda$. Convex interpolation preserves the forward restrictions. The resulting field obeys all the original bulk tests.]

Let the slack decrease to zero. Continuity in the tolerance forces the bound of §13 for every label. The lower-bound argument needs arbitrarily close examples. Attainment by a single worst field is a separate issue.

#verified("exists_mesh","interpolate","realize","taper_family","lower_rows","prices")

#sc(15,"Separate energy fields at positive regularization")

Use the numerical audit in §3 with exact initial values. In addition require $f_i<=1/4$ and $D f_i>=0$ almost everywhere in the numerical cells on the tube. These conditions extend to the physical supports. The lower bound $f_i>=0$ follows along the paths.

#lead[Theorem 4.][For every fixed $epsilon,xi>=0$ the exact energy radius is $R_f (delta,epsilon+xi)$, with or without zero numerical wall transfer. It holds against every physical solution. It also bounds the errors in the two logarithms. A pointwise multiplier for exchange power is]
$ 2 abs(V) max(1/(2 delta), 4 sqrt(delta^2+1/2)). $
The same power allowance plus $xi$ applies to the two supplied powers almost everywhere on cell intersections.

#proof[At a positive maximum of excess, the measured mean is no larger than the active coordinate. The drift is monotone below the cap. Comparison with the upper profile in §4 applies. For deficit use a smallest coordinate and the positive-part dynamics. The bounds in §13 now give the radius on every numerical support. The logarithm is nonexpansive above one. The power factor follows from the local law. Sharpness follows from the diagonal scalar trials of §14 with the clamped split of §9.]

#slot[An unattained maximum.][$R_f=1/4$ exactly when $epsilon+xi>=1/4$. If zero transfer is prescribed on the wall, each individual trial has a strictly smaller maximum by compactness. Without this prescription $f_i=t/4$ attains $1/4$ at the wall for those same budgets. Hence dropping a boundary constraint can change attainment without changing the radius.]

#verified("nonnegative","guarantee_iff","attainable_iff","forward_cap_iff","computed_shock")

#sc(16,"When checking the centre misses the error")

Let $0<delta<=10^(-5)$ and choose $epsilon=delta/5$. Consider scalar forward trials with exact initial values and exact wall values. For every such trial the error at every time on the centre path is strictly below $1/200$. However one admissible field has terminal error at label $alpha=3/5$ exactly
$ 9/1600 + 3 delta/20 > 1/200 . $

#slot[Mechanism.][On the centre path $epsilon$ is too small to keep the lower dynamics stopped. At $alpha=3/5$ the maximal forcing at zero is at most $(9 sqrt(3)/80)delta<epsilon$, so a stopped transfer is possible. The deficit equals the full target there. The trial is constructed over the tube, so the discrepancy persists under the spatial regularity requirement.]

#block(inset:(x:9pt,y:9pt),fill:tint,[
  #tight[
  #set text(size:11.5pt)
  #grid(columns:(114pt,1fr,77pt),row-gutter:10pt,align:horizon,
    [*Centre* $alpha=1$],[#rect(width:88.8%,height:8pt,fill:grey,stroke:none)],[$<0.005$],
    [*Side* $alpha=3/5$],[#rect(width:100%,height:8pt,fill:teal,stroke:none)],[$>0.005625$])
  ]
])
#caption[Figure 3.][The bars compare the two thresholds. The relative lengths are rounded. Neither is a sample from a finite resolution experiment.]

#slot[All maximizers.][For this entire parameter interval, every label attaining the maximum of the forward envelope lies strictly between zero and one. In every case the active error is a deficit. The exact label and the radius can still depend on $delta$. The theorem prevents a centre-only diagnostic even when the centre gate is the largest possible.]

#verified("interior_floor","centre_control","interior_maximizer","missed_by_centre")

#sc(17,"A rational enclosure for the optimum")

Take positive integers $N,H,D$ for the time grid, label grid and rounding denominator respectively. At every label $j/H$ enclose both extremal terminal profiles from §13. The outward interval update is a first-order integration with a bound on the whole step.

+ Widen the current state interval over the entire step using the signed forcing and $0<=H_delta<=9/16$. In forward mode take the positive part of the lower dynamics.
+ Enclose the square root on that interval using the integer square root of a scaled rational. Multiply the increasing factor and decreasing cutoff by interval arithmetic. Enclose the time-dependent speed using separate bounds for numerator and denominator.
+ Advance the original endpoints by these derivative bounds times $1/N$. Round the lower endpoint down to a multiple of $1/D$ and the upper endpoint to the next larger multiple. Intersect the forward upper prediction with the cap in §13 at the end of the time integration.

The profiles are ordered in the label. Between neighbouring labels the target varies by at most $3/(32 H)$, which suffices as a safety margin beyond the largest sampled upper endpoint. The largest sampled lower endpoint is itself a lower bound on the optimum.

#lead[Width estimate.][With $K=1/(2 delta)+8$, the computed enclosure has width at most
$ exp(K)((K(1+2 abs(epsilon))+9)/N + (4 N)/D)+3/(32 H). $
The estimate proves convergence. Execution compares the actual rational width with the requested one and never evaluates the exponential.]

Thus a lower endpoint is evidence against any smaller proposed *uniform* guarantee. It need not be a lower bound on the error of a particular simulation.

#verified("step_encloses","evolve_encloses","between_nodes","certified","certified_width")

#sc(18,"Uncertain coefficients and finite stopping")

For real input intervals use rational outer boxes $[d_0,d_1]$ and $[r_0,r_1]$ with $0<d_0<=d_1<=1/4$ and $0<=r_0<=r_1$. The lower extremal profile uses negative forcing, so its lower evaluation pairs $d_0$ with $-r_1$. Its upper evaluation uses $d_1$ with $-r_0$. The positive profile uses both low or both high endpoints. Enclose the physical target separately.

#slot[Resolution.][For any admissible real input pair and positive width there are sufficiently narrow rational boxes for which $D=N^2$, $H=N$ work for both classes at every sufficiently large $N$. The theorem requires the boxes as inputs. A fixed uncertain instrument reading can leave a nonvanishing contribution to the width.]

For exact rational data the Lean algorithm doubles $N=H$ starting at eight with $D=65536 N^2$. For any positive requested width it terminates. It first tries exact shortcuts. With $r$ the appropriate tolerance, both radii vanish at zero. Put $p=3 sqrt(3) delta/16$.

#tbl((.72fr,2.3fr,.94fr),
 [*Class*],[*Sufficient condition*],[*Radius*],
 [Signed],[$delta/4<=r<=delta/8+1/256$],[$1/64+r$],
 [Signed],[$r>=1/2$, $9<=(1+8 delta)(1+4r^2)$],[$1/64+r$],
 [Forward],[$p<=r<=delta/10+1/400$],[$1/64+delta/4$],
 [Forward],[$r>=1/4$],[$1/4$])

For $delta<=1/100$ the two small-tolerance rows apply simultaneously on a nondegenerate interval. The forward radius there stays fixed as the residual budget increases. Outside the shortcuts the scan costs $O(N H)$ arithmetic operations per grid. The bit cost depends on precision and data.

#verified("real_precision","raw_plateau","forward_plateau","both_nonempty","compute_correct")

#sc(19,"Decisions that can be reproduced")

For the singular law and rational inputs $0<=m<=1/16$ compare $R,P$ with zero and check
$ m<=R, quad m<=16(R-m)^2, quad 27m<=256 P^2 . $
All three inequalities and both strict positivity tests are necessary and sufficient. Keeping the sign constraint before squaring avoids spurious certificates. The result quantifies over the numerical partition, with or without the wall condition.

#tbl((1.35fr,1fr,1fr,1fr),
 [*Singular budget*],[*Energy*],[*Power*],[*Works*],
 [$0$],[$0$],[$1$],[No],
 [$0$],[$10^(-9)$],[$10^(-9)$],[Yes],
 [$1/256$],[$5/256$],[$1/48$],[Yes],
 [$1/256$],[$5/256$],[$1/50$],[No],
 [$3/256$],[$1/20$],[$9/256$],[Yes])

#slot[Positive regularization.][At $delta=1/100$, $epsilon=1/300$, the forward radius is $29/1600$ and the signed radius is $91/4800$. The same forward result holds for independent errors $epsilon=1/500$, $xi=1/750$. At $delta=1/16$, $epsilon=1/128$, a requested width of $1/100$ leads to 64 subdivisions per axis and the certified interval]
$ [3084545/268435456, 5292905/268435456]. $

#slot[Commands from the research directory.][The Python implementation uses integers and rational numbers. Exit status 1 rejects a singular joint guarantee. For a regularized input, status 3 means that the requested width was missed within the specified grid budget.]

#tight[
#mono[python3 -B examples/transport.py singular 1/256 5/256 1/48] \
#mono[python3 -B examples/transport.py 1/100 1/500 1/100 --extra 1/750] \
#mono[python3 -B examples/transport.py 1/16 1/128 1/100 --json]
]
#verified("uniform_iff","decide_shock","compute_guarantee")

#sc(20,"Verification and application")

#tbl((1.75fr,.41fr,1.75fr),
 [*Module group*],[*New*],[*Role*],
 [#mono[bound, limit, onset]],[175],[Scalar comparison, singular histories and exact-data exponent],
 [#mono[scale, transition]],[130],[Sharp small defect limit and crossover bounds],
 [#mono[plateau, envelope, grid]],[390],[Reach, localization, sharp radii and executable brackets],
 [#mono[components, pair]],[53],[Two measurements, original residuals and physical fields],
 [#mono[smooth_wait, selector]],[8],[Smooth approximation on label sets],
 [#mono[shadow, signed]],[63],[One exact solution and the two simultaneous sharp bounds],
 [#mono[crease, report]],[46],[A zero-defect obstruction and rational decisions])

#caption[Table 1.][Names omit the prefix #mono("transport_") except for #mono[smooth_wait]. The 865 new named results have a declaration index in #mono[records/transport_report/claims.tsv].]

#slot[Replay.][From #mono[research/] use #mono[python3 -B verify_example.py transport_report] with the pinned Lean environment. This builds the imported example sources, audits the axiom lists and rechecks the proof terms. The Python arithmetic is a separate implementation. Run #mono[python3 -B -W error -m unittest examples.test_transport] for comparisons with Lean evaluations, an independent fractional calculation and input boundary cases.]

#slot[What must be supplied?][The certificate requires the bounds in §3. A finite list of sampled residuals by itself cannot establish almost-everywhere bounds on entire cells. The singular selection theorem proves existence of a smooth delay. The rational decision tests the tolerances without computing that delay. No reference trajectory is used in the test. Mechanical errors enter only through the audited discrepancies. No estimate of shock location or of arbitrary constitutive or geometry errors follows here.]

#sc(21,"Relation to existing theory")

In the language of shadowing #refs(1), the singular calculation asks for a nearby exact trajectory. Conditional shadowing theory #refs(2) studies the role of restricting approximate trajectories to a prescribed set. Here the missing Lipschitz derivative at onset and the need for one spatially regular choice across a continuum of material paths lead to square-root and two-thirds powers of the tolerance. Time and the exact initial values of the physical solutions remain fixed.

Maximum-based arguments for monotone systems #refs(3,4) inform the comparison method. The version used here is local to the largest violating coordinate on a finite closed cover. We need agreement of values between cell extensions, with no common derivative at a switch.

Mechanically verified ordinary differential equation enclosures, including Euler integration, are already available in Isabelle/HOL #refs(5). Here we enclose the extremal profiles and prove that optimizing them gives the least tolerance for a specified continuum class. The scalar time integration, the spatial realization of its extremizers, and the loss of exact attainment at a new numerical face are distinct parts of that argument.

== References
#tight[
#set text(size:10.8pt)
#set par(leading:5.2pt,spacing:7pt)
#ref(1)[W. Hayes and K. R. Jackson. #link("https://www.sciencedirect.com/science/article/pii/S0168927404001266")[A survey of shadowing methods for numerical solutions of ordinary differential equations]. Applied Numerical Mathematics.]
#ref(2)[L. Backes, D. Dragičević, M. Onitsuka and M. Pituk. #link("https://arxiv.org/abs/2210.15967")[Conditional Lipschitz shadowing for ordinary differential equations]. arXiv 2210.15967.]
#ref(3)[S. Coogan. #link("https://arxiv.org/abs/1704.04218")[A Contractive Approach to Separable Lyapunov Functions for Monotone Systems]. arXiv 1704.04218.]
#ref(4)[H. R. Feyzmahdavian, B. Besselink and M. Johansson. #link("https://arxiv.org/abs/1607.07966")[Stability Analysis of Monotone Systems via Max-separable Lyapunov Functions]. arXiv 1607.07966.]
#ref(5)[F. Immler and J. Hölzl. #link("https://isa-afp.org/entries/Ordinary_Differential_Equations.html")[Ordinary Differential Equations]. Archive of Formal Proofs, 2012, with subsequent updates.]
]
