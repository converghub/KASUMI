#import "style.typ": *
#show: paper.with(
  id: "WP 52",
  title: "The cost of returning a physical history from one entropy field",
  short: "Recovery from a terminal field",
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
A terminal entropy field is observed up to a uniform error almost everywhere. For a family of three-dimensional flows with a moving shock, we compute the smallest possible errors in the two carrier energies and the exchange power throughout the preceding time interval. Requiring a data-consistent solution doubles both minimax tolerances exactly. Even without consistency, returning one physical solution forces the same factor for the relative power guarantee. We determine when the last instant controls the entire interval and give a rational decision algorithm with a proof of termination in Lean 4.

= 1#h(.65em)An estimator and a solution

A reconstruction of temperature and power can be used in two ways. An analyst can quote intervals for each quantity. A simulator asked to return one history must also make the quantities follow the same evolution. These requirements have different prices.

#lead[Main result.][Let $W$ and $F(t)$ be the optimal energy and power tolerances of §4. For every energy tolerance $e$ and power tolerance function $p$,
#tbl((1.8fr,.85fr,1fr),
 [*Required output*],[*Energy*],[*Power at every $t$*],
 [Estimates for all fields],[$e>=W$],[$p(t)>=F(t)$],
 [One solution fitting the data],[$e>=2 W$],[$p(t)>=2 F(t)$])
Each row gives necessary and sufficient conditions. Power means heat transferred per unit time and volume. Both estimates use the entire terminal observation.]

The change in price arises from a spatial transition and from the initial period of zero power. A calculation at a single spatial point with no regularity requirement would miss these restrictions.

#slot[Setting.][We hold the mechanics and shock location fixed. Our data are functions of three spatial coordinates. A finite sensor array and a numerical integration residual are different sources of information.]

#sc(2,"A heat exchange across a moving shock")

We use the eleven-constituent family of WP 48 and WP 51. A gas shock travels on $x_1=(M-Q)t$ with relative normal Mach number $Q>1$. At the specified upstream event the laboratory Mach number $M>=0$ is arbitrary, as are the two transverse vorticity parameters. The background contains two sliding constituents and eight in shear, including a liquid and a deforming solid with continuous traces on the sheet. The two changing components have unit density and share the velocity $(M+b x_2,0,0)$ with $b>=0$. The second background shear parameter satisfies $a>=0$.

Put $B_t=1+b^2 t$. Their specific energies are $B_t+w$ and $B_t+1-w$, with $w=0$ initially. Their supplies are the known background supplies plus $J$ and $-J$. In the active range the exchange and evolution are
$ J=2 k v(t) sqrt(w), quad (partial_t+(M+b x_2) partial_1) w=J, $
$ R(t)=t^2/(4(1+t^2)), quad v(t)=R'(t)=t/(2(1+t^2)^2), $
$ y=(x_1-(M+b x_2)t+Q,x_2,x_3), quad
 k=product_(j=1)^3 ((1-y_j^2)/(1+y_j^2))^2. $

#slot[Solution class.][A model output can be a WP 48 solution at zero seed or a WP 51 distributional solution with continuous thermal increments. Both include the other component equations and transmission conditions. The second class admits transverse corners. Both give the displayed evolution on every material line. The response for arbitrary input temperatures includes the WP 51 cutoff.]

At label $y$ the clock is $k R(t)$, with $0<=k<=1$. At fixed time $t$, the central point $x_c (t)=(t,M t-Q,0,0)$ has $y=0$, so $k=1$. It lies on the shock at time one.

#verified("center_weight","along_amp","local_speed","weak_track","represents")

#sc(3,"The measurement and the noise")

At time $T>=0$, set $B=B_T$, $R=R(T)$ and $A=B(B+1)$. Write $z$ for the terminal energy increment on a line. Its range is $[0,(k R)^2]$. The entropy observation is the time component of the total entropy current relative to the zero-transfer baseline, evaluated on the occupied side. The two changing log terms give
$ L(z)=log((B+z)(B+1-z)/A)=log(1+z(1-z)/A). $
For the root variable $r$ define $g(r)=r^2(1-r^2)$ and $S(r)=L(r^2)$. The increase of $L$ on $[0,1/2]$ makes the inverse unambiguous. All possible increments lie in $[0,1/16]$.

#lead[Observation model.][For a record $D$ and a known $eta>=0$, require
$ abs(L(w(T,xi))-D(xi))<=eta $
for almost every spatial point $xi$. The condition includes each occupied side separately. The observation can have jumps. There is no statistical assumption.]

#proof[In each physical cell closure the two changing energies, input and entropy have the same point values as in the one-increment representation. The mechanical entries coincide, so all other terms in the difference of currents cancel. The shock section has zero three-dimensional volume. The two sides cover almost every point. This gives the stated equivalence between the mixture measurement and the scalar record.]

The known baseline includes the extra unit initially stored in the solid. Subtracting only the mechanical dissipation would leave an additional offset.

#verified("projected_total","observation","reliable","recover_congr","estimate_congr")

#sc(4,"The two radii")

The reading corresponding to the largest increment is $L(R^2)$. Define
$ l=L^(-1)(max(0,L(R^2)-2 eta)), quad W=(R^2-l)/2. $
The energy radius $W$ is uniform over all times and labels. For the power calculation let $d=R-R(t)$ be the distance in clock from the observation. For $0<=d<=R$, define $G(d)$ by
$ S(d+G(d))=min(S(R),S(d)+2 eta), quad 0<=G(d)<=R-d. $
Equivalently, $G(d)$ is the largest $z$ such that $d+z<=R$, $z>=0$ and $S(d+z)-S(d)<=2 eta$.

#lead[Power radius.][At time $t$ the smallest absolute error bound on the liquid supply, valid on both physical cell closures for every record and every compatible model output, is
$ F(t)=v(t) G(R-R(t)). $
Allowing the estimator to depend on the entire observation or on which side of the sheet is read cannot lower this number.]

#slot[At the endpoints.][We have $F(0)=0$ and $F(T)=v(T)m$, where $m=G(0)$. For $eta=0$, both radii vanish. If $2 eta>=S(R)$ then $W=R^2/2$ and $G(d)=R-d$. In this regime $F(t)=v(t)R(t)$, the full possible power range divided by two.]

All radii refer to worst-case error. The feasible values for a given record may occupy a much smaller set. The estimator below returns one collection of estimates for all sites at once.

#verified("high_reading","gap_le_iff","ceiling","zero_error","time_iff","endpoint")


#sc(5,"Which two values are hardest to distinguish?")

Fix $B>=1$, $0<=d<=R<=1/4$ and $eta>=0$. At spatial weight $k$, two terminal increments $u,z in [0,(k R)^2]$ can share one reading if $abs(L(z)-L(u))<=2 eta$. Write $[r]_+=max(r,0)$.

#lead[Sharp scalar diameter.][Over all such pairs and $0<=k<=1$ the largest possible value of
$ k abs([sqrt(z)-k d]_+-[sqrt(u)-k d]_+) $
is $G(d)$. It is attained by $k=1$, $u=d^2$ and $z=(d+G(d))^2$.]

#proof[The derivative $S'(r)=2r(1-2r^2)/(A+g(r))$ is strictly increasing on $[0,1/4]$. This follows by bounding the numerator increase from below and the denominator increase from above using $A>=2$. Thus for a given length the signal increment is smallest as far left as possible.

Order the roots. Write $a$ for their difference after applying the positive part. We can move the two roots to $k d,k d+a$ without increasing the signal difference. Indeed, an inactive smaller root can be raised to threshold, and if both are active we use convexity. If both are inactive the assertion follows at once.

Now move to weight one. The squared increment from $d$ to $d+k a$ is $2k d a + k^2 a^2$, at most $2k d a+a^2$. It starts at a larger energy. Concavity and monotonicity of $L$ show $S(d+k a)-S(d)<=2 eta$. Also $d+k a<=R$, giving $k a<=G(d)$. The claimed endpoints give equality.]

This argument uses convexity in the root and concavity in the energy. A bound on the square root in isolation does not give the exact diameter.

#verified("convex_signal","move_left","rescale","clip","sharp","attained","diameter")

#sc(6,"How to use an almost-everywhere record")

For each terminal spatial point $xi$, let $D_*(xi)$ be the supremum of all real $a$ such that $D>=a$ almost everywhere on some open neighborhood of $xi$. This lower essential limit is unchanged if the record changes on a null set. For compatible records the suprema are finite.

#lead[Pointwise enclosure.][On the terminal section, $abs(L(w)-D_*)<=eta$ at every point, including the moving front. On a material line set $y_0=D_*(xi)$ at its terminal point. The terminal increment belongs to $[u,z]$, where
$ u=L^(-1)(max(0,y_0-eta)), $
$ z=L^(-1)(min(L((k R)^2),y_0+eta)). $]

#proof[Continuity of the true reading supplies every lower level strictly below $L(w)-eta$ on a neighborhood, up to a null set. An essential lower bound above $L(w)+eta$ contradicts the observation on an open set of positive volume. Invert the increasing function after intersecting with the attainable range.]

At a site with coordinates $(t,x_1,x_2,x_3)$, use
$ xi=(x_1+(M+b x_2)(T-t),x_2,x_3). $
Along the line, a terminal value $z$ gives the previous increment $E_t (z)$ and transfer $J_t (z)$ exactly,
$ E_t (z)=[sqrt(z)-k d]_+^2, quad J_t (z)=2 k v(t)[sqrt(z)-k d]_+. $
The inverse is single-valued even if the terminal increment is zero. A delay beyond the terminal clock has no effect on earlier observations.

#verified("track_range","local_terminal","data_bound","source_exact","transfer_mono")

#sc(7,"Simultaneous reconstruction of all fields")

Use the following estimates on each material line,
$ hat(w)=E_t ((u+z)/2), quad hat(J)=(J_t (u)+J_t (z))/2. $
Add the corresponding increments and supplies to the known background, and compute the two carrier entropies from the estimated energies. Keep all mechanical quantities and other thermal fields fixed.

#lead[Uniform upper bound.][On both closed sides of the front and throughout $0<=t<=T$ the absolute errors of all component energies and entropies are at most $W$. The errors of all component inputs are at most $F(t)$. This uses one rule for all records, with no spatial or temporal mesh.]

#proof[By concavity of $L$ the largest terminal energy interval occurs against the global upper endpoint $R^2$. Its length is $2W$. The backward map $E_t$ is nondecreasing and 1-Lipschitz. The log is 1-Lipschitz on the realized temperature range, which starts at one. For power the midpoint of the transformed interval has error at most half its length, and §5 gives the asserted bound. The component supplies change by opposite amounts. All other input errors vanish.]

The two midpoints need not agree with the constitutive relation for the same state. At the terminal time, for example, a root interval $[0,m]$ of positive length gives energy estimate $m^2/2$ and power estimate $k v(T)m$. The power from that energy at $k=1$ is $sqrt(2)v(T)m$.

#slot[Interpretation.][A field of estimates can be used to report uncertainty. The admissible outputs change when the user requires a trajectory obeying the evolution and the measured bounds.]

#verified("transfer_error","exchange_bound","increment_bound_all","joint_recovery")

#sc(8,"A lower bound for the whole spatial record")

A pair of scalar readings would not prove sharpness for an estimator that sees the entire terminal field. We need two spatially extended solutions giving the same admissible data in that stronger experiment.

#lead[Spatial realization.][Take $0<=l<=n<=R^2$ with $L(n)-L(l)<=2 eta$. There are two solutions with differentiable cell extensions whose terminal increments at the central point are $l,n$. One record fits both on all of space.]

#proof[Choose $i,j in [0,1]$ with $i R^2=l$, $j R^2=n$. At $R=0$ both may be zero. Choose the delays $(1-sqrt(i)) k R$ and $(1-sqrt(j)) k R$. Their terminal increments are $k^2 l$ and $k^2 n$. For $0<=s<=1$, $L(z)-L(s z)$ is nondecreasing on $[0,1/16]$. This follows by clearing the positive factors in the two logarithms and using $A>=2$. Thus $L(k^2 n)-L(k^2 l)<=2 eta$. Take the spatial record $L(k^2 n)-eta$.]

For energy use $l$ from §4 and $n=R^2$. At least one of the two errors at the central point is $>=W$. For power at any chosen $t$, take $l=d^2$ and $n=(d+G(d))^2$. The two input increments at $x_c (t)$ are zero and $2F(t)$. The error of any estimator of the liquid input is at least $F(t)$ on one member.

The witness pair may depend on $t$. The upper estimate in §7 is simultaneous. This proves the first row of the result in §1, including equality of the bounds.

#verified("rescaled_reading","indistinguishable","extreme_pair","time_lower","energy_lower","joint_iff")


#sc(9,"A single solution fitting the data")

Suppose an estimator is required to return a model solution that matches the same terminal data within $eta$, whenever any such solution exists. A value can be assigned arbitrarily to records that do not arise in this experiment.

#lead[Upper bound for any consistent choice.][Every rule with this property has energy and entropy errors at most $2W$ and input errors at most $2F(t)$. At least one such rule exists.]

#proof[The true solution and the selected solution both obey §7 relative to exactly the same estimates. Use the triangle inequality and the common cell geometry. Existence of a rule follows by choosing a member of every nonempty feasible set.]

The choice in this argument is nonconstructive. It does not assert the existence of an efficient algorithm for producing the trajectory. The decision algorithms in §§20–24 compute guarantees and witness times.

== Why can the full diameter be necessary?

A solution fitting the record must be continuous across the transverse directions. Suppose the measurement on the left of a plane forces the output below a level $l$. On the right, another level $n>l$ is allowed. A competitor can rise to $n$ arbitrarily close to the plane. The output, fixed once the record is specified, has to approach its left value there. The error can therefore approach the whole difference $n-l$.

The next two sections realize this argument using histories of the mixture. In particular, continuity is enforced by the solution class. No assumptions about continuity of the reconstruction map with respect to its input data are made.

#verified("model_geo","choose_consistent","same_data","consistent_bound")

#sc(10,"A fixed record with a transverse jump")

Take $l,n$ and $0<=i<=j<=1$ as in §8. Write $s=x_3$, a transverse coordinate unchanged by the flow. For all the competitors below, use the same measured field
$ D(xi)=cases(L(k^2 l)-eta & "if " s<=0,
               L(k^2 n)-eta & "if " s>0). $
Here $k$ is evaluated at the terminal point. The observation model permits this discontinuity. For $r>0$ put
$ h_r (s)=1-[1-[s/r]_+^2]_+^2, $
$ p_r (s)=sqrt(i)+(sqrt(j)-sqrt(i))h_r (s). $
Use the delay $(1-p_r (s)) k R$. It is nonnegative and continuously differentiable. The terminal increment is $p_r (s)^2(k R)^2$. For $s<=0$ it equals $k^2 l$, and at $s=r$ it equals $k^2 n$. In between it remains in the allowed range by §8. These competitors match the record.

#overlay-plot(385pt,120pt,
  (((x) => {let z=calc.max((2*x - 1),0); 1-calc.pow(calc.max(1-z*z,0),2)},ink),
   ((x) => {let z=calc.max(3*(2*x - 1),0); 1-calc.pow(calc.max(1-z*z,0),2)},teal),
   ((x) => {let z=calc.max(9*(2*x - 1),0); 1-calc.pow(calc.max(1-z*z,0),2)},rust)),
  ((0,[−1]),(.5,[0]),(1,[1])),ticks-y)
#caption[Figure 1.][The three curves are $h_r$ for $r=1,1/3,1/9$. A change confined to a narrower transition preserves continuous differentiability for each member. No common derivative bound is imposed.]

#verified("mask_smooth","blend_history","blend_terminal","adjacent_gap","blend_matches")

#sc(11,"The sharp price of consistency")

At every negative $s$ the terminal increment of the output is at most $k^2 l$. Indeed a violation at a single point would, by continuity and monotonicity of $L$, violate the measurement on an open set of positive spatial volume. Continuity now forces the terminal increment at $x_c (T)$ to be at most $l$. This reasoning uses no data on the plane itself.

#lead[Full-diameter lower bound.][Any consistent estimator with uniform energy tolerance $e$ and time-dependent power tolerance $p(t)$ must satisfy
$ e>= n-l, quad
 p(t)>=2v(t)([sqrt(n)-d]_+-[sqrt(l)-d]_+) $
for every pair from §8 and every $t in [0,T]$.]

#proof[Fix the record from §10, its chosen output and a time $t$. At $x_c (t)$ translated by $r$ in the third spatial direction, compare this output with the competitor of transition width $r$. At that site the competitor agrees in energy and input with the upper profile of §8, since its transverse coordinate equals $r$ for the entire line. Thus the bound against the upper profile holds at every such point, with that profile independent of $r$. Send $r$ to zero from above. Both projected quantities are continuous. Evaluate the terminal energy and use the monotonicity of the earlier exchange as a function of the terminal increment.]

Insert the two extremal pairs from §8. This proves the second row of §1. The result concerns the worst record in the class at each requested tolerance. The exact diameter need not be attained by errors at a single point for one preassigned true solution.

#verified("extend_left","extend_right","pinned","right_edge","forced_band","consistent_iff")

#sc(12,"What if the output can disregard the record?")

A third experiment requires the output to be one physical history whenever the input record is feasible. The history may fail to match the record. Impose a bound only on the liquid input for all times and all physical points.

#lead[Sharp relative factor.][For $T>0$ and $eta>0$, some rule attains tolerances $K F(t)$ throughout the interval if and only if $K>=2$. Indeed any attainable envelope $p(t)$ obeys $p(t)>=2F(t)>0$ for all sufficiently small positive times.]

#proof[Use the record shared by the top profile and the lower profile with terminal increment $l$ from §4 at the central point. Since $eta>0$ and $R>0$, $l<R^2$. The upper profile starts immediately. The lower profile waits a positive time. If the output has central terminal increment strictly below $R^2$, it also waits. Compare it to the upper profile. If its increment equals $R^2$, compare it to the lower one. Either way the early power difference is $2v(t)R(t)$. For all sufficiently small positive $t$, $S(R)-S(R-R(t))<2 eta$, so $F(t)=v(t)R(t)$. The sufficient direction follows from §9.]

The early envelope obeys
$ lim_(t arrow.r 0^+) F(t)/t^3=1/8. $
A small absolute error near time zero can therefore coexist with a full loss in the relative guarantee. This result concerns ratios to the pointwise minimax radius. It does not establish a factor of two for an optimal single absolute tolerance in this third experiment.

#verified("starts_capped","initial_power_limit","waits_near_zero","early_loss","physical_factor")


#sc(13,"Small errors and the terminal layer")

Fix $0<R<=1/4$ and $B>=1$. We now write $G_eta$ when the noise is varied. For a positive lag tending to a value $d in (0,R)$, the power radius has first-order dependence on the noise. At the terminal instant its dependence is of square-root order.

#lead[Transition law.][For $eta arrow.r 0^+$ and $D in [0,R]$ varying with the noise,
$ G_eta (D)/eta arrow.r 1/(d L'(d^2)) quad "if " D arrow.r d in (0,R), $
$ G_eta (D)/sqrt(eta) arrow.r sqrt(z^2+2A)-z quad "if " D/sqrt(eta) arrow.r z. $
Consequently $F(T)/sqrt(eta) arrow.r v(T) sqrt(2A)$ for $T>0$.]

#proof[The upper energy $(D+G_eta (D))^2$ tends to $d^2$ when $D$ tends to $d<R$. The upper cap is eventually inactive. Using
$ L'(w)=(1-2w)/(A+w(1-w)) $
to bound the two secant slopes gives the limit $2/L'(d^2)$ for the energy increment divided by $eta$. For positive $d$ divide by the sum of roots, which tends to $2d$. For $D/sqrt(eta) arrow.r z$, the upper energy divided by $eta$ tends to $z^2+2A$. Take the square root and subtract the scaled lag.]

For $T>0$ fixed, the lag is asymptotic to $v(T)(T-t)$ as $t$ approaches $T$ from below. Hence an increasingly short interval next to the measurement can have a different noise dependence from the rest of the trajectory. For larger noise the maximum can instead occur much earlier.

#verified("high_limit","energy_rate","positive_rate","transition","zero_rate","peak_rate")

#sc(14,"When does the terminal tolerance suffice?")

Take $T>0$. A terminal maximum means $F(t)<=F(T)$ on $[0,T]$. By §8 it is exactly the condition for using the terminal power tolerance everywhere while retaining the optimal uniform energy tolerance.

#lead[Terminal criterion.][Let $U=sqrt(1+2sqrt(3)/3)$. For $T<=1$ every noise level gives a terminal maximum. For $T>1$ there is a greatest admissible noise $eta_*(B,T)>0$. For $1<T<=U$ it is exactly
$ eta_0=S(m_0)/2, quad m_0=(2R)/(3T^2-1). $
For $T>=8$ it is strictly below $S(63m_0/64)/2$.]

#proof[Put $D(t)=(3t^2-1)/(t(1+t^2))$. The lower bound $G(d)>=m-d$ gives a necessary condition by differentiating the touching lower estimate $v(t)(m-d)$ at $T$. It is $D(T)m<=v(T)$, or $m<=m_0$ for $T>1$. Up to $U$, $D$ is increasing. Integrating $-v'=D v$ gives
$ v(t)<=v(T)+max(D(T),0)d. $
By the reciprocal estimate in §15 this also proves sufficiency there. For $T<=1$ the necessary condition always holds since $m<=R$. Above one, $m<=m_0$ is equivalent to $eta<=eta_0$. The long-window upper bound follows from testing $t=1$ with $m=63m_0/64$. Existence of the sharp threshold follows in §16.]

For positive noise and $T<=U$, a terminal maximum is unique, including at the boundary of the admissible range. When the noise vanishes, every time is a maximizer.

#verified("necessary","threshold_iff","all_noise","short_unique","long_noise","final_iff")

#sc(15,"A reciprocal inequality for the gap")

To compare gains at neighboring times the estimate $G(d)<=m$ is too coarse. The dependence on the lag matters even if the interval is very short.

#lead[Uniform comparison.][For every admissible $d$,
$ m-d <= G(d), quad (d+m)G(d)<=m^2. $
The least constant $K$ for which $v(t)<=v(T)+K d$ for all $0<=t<=T$ and all $T>0$ is $sqrt(6sqrt(3)-9)$. A terminal maximum is guaranteed if
$ min((1+T^2)^2/(2T),sqrt(6sqrt(3)-9)) m<=v(T). $]

#proof[The lower bound follows by monotonicity of the upper root with respect to $d$. Write $z=G(d)$. Comparing the signal increments, including the cap, and bounding the ratio of extreme energy slopes on $[0,1/16]$ by $5/4$ gives
$ (d+z)^2-m^2<=5d^2/4, quad (d+z)^2-d^2<=5m^2/4. $
If $(d+m)z>m^2$, square $(d+m)(d+z)>m^2+d(d+m)$. For $d<=m$ the first inequality and $(d+m)^2<=4m^2$ contradict this. For $m<=d$ use the second with $(d+m)^2<=4d^2$.

The global slope follows by maximizing $D$ at $U$. A left difference quotient there forces equality of the best constant. A separate rational estimate for fixed $T$ gives the other coefficient in the minimum. In either case multiply the bound on $v(t)$ by $z$ and apply the reciprocal estimate.]

At any fixed $T>0$, $m$ tends to zero with the noise. Thus the last instant is optimal for sufficiently small positive noise.

#verified("increment_pair","reciprocal","gap_tight","best_uniform","peak","peak_eventually")


#sc(16,"One scalar threshold for every window")

For $T>1$ the local restriction is $m<=m_0$. If $T<=U$ no further condition is needed. Otherwise put $tau=1/sqrt(3)$, and for $tau<=t<=T$ write $a=v(T)/v(t)$, $d=R-R(t)$. Define
$ H= A (2d a (1-2d^2)-6d^2 a^2 m-4d a^3 m^2) $
$ quad - A(1-a^2)m(1-(1+a^2)m^2)-g(d)m(1-m^2). $

#lead[Threshold.][For $T>U$ the admissible amplitudes are exactly $m in [0,m_0]$ with $H>=0$ on $[tau,T]$. They form a closed interval $[0,m_*]$. For $1<T<=U$ set $m_*=m_0$. In both cases the sharp noise threshold is $eta_*=S(m_*)/2$.]

#proof[Before $tau$ both $v(t)$ and $G(R-R(t))$ increase weakly. For $T>U$ we have $m_0<R(tau)$ and $0<a<=1$ on the comparison interval, so $d+a m<R$. The endpoint comparison is now $S(m)<=S(d+a m)-S(d)$. Exponentiate and clear the positive denominators. The result is $m H>=0$.

For $m=0$ the margin $H$ is nonnegative. As $m$ increases to $1/4$ it is nonincreasing, strictly decreasing when $d>0$. Closedness follows by intersecting closed constraints. Positivity of the endpoint follows from §15. Finally $S(m)=min(S(R),2 eta)$ and $m_*<=m_0<R$, which gives the noise criterion.]

For $0<eta<eta_*$ the terminal point is the unique maximizer. At equality, earlier maximizers can coexist with it. Deciding equality requires testing for contacts away from $T$.

#verified("room","margin_strict","amplitude_rule","noise_iff","limit_unique","noise_test")

#sc(17,"At most twenty-four test points")

Let $T>U$, $0<=m<=m_0$. Introduce polynomials in $t$,
$ w=t(1+t^2), quad D=R w-t^3/4, quad V=2v(T)(1+t^2)^3, $
$ J(X)=(B w^2+X^2)((B+1)w^2-X^2), $
$ P(t)=A J(D+m V)-(A+g(m)) J(D). $
Here $J$ denotes a polynomial only. It has no role in the supply balance. For $t>0$ the identity $P(t)=w^4 m H$ holds.

#lead[Finite criterion.][Check $P>=0$ at $tau$ and at every real root of $P'$ strictly between $tau$ and $T$. This is equivalent to the full interval condition. With $m>0$ and the test passed, the input is exactly at the threshold if and only if $m=m_0$ or at least one of the checked points has $P=0$.]

#proof[The degree of $P$ is at most 24, and $P(T)=0$. A negative minimum must occur at the left endpoint or at an interior stationary point. An identically zero derivative needs no interior samples. For the sharpness test the zero at $T$ is always present. Divide the margin by $T-t$ and extend it to $T$ using
$ 2A(1-2m^2)(v(T)-D(T)m), $
where $D(T)$ in this line is the decline rate from §14. If $m<m_0$ this value is positive. Without an earlier contact, compactness would permit an increase of $m$. Conversely an earlier contact forbids an increase by strict decrease of the margin.]

For $T>=8$, §14 gives $m_*<m_0$ and therefore an earlier time with $F(t)=F(T)$ at the threshold.

#verified("test_eval","sample_count","finite_iff","divided_right","cutoff_certificate","earlier_long")

#sc(18,"How the threshold decays over long times")

Write $D_t=1/4-R(t)$, $s_t=2t/(1+t^2)$, $W_t=s_t (1+g(D_t)/A)$ and $G_t=2(1-2D_t^2)$. Define $Lambda$ to be the largest nonnegative $c$ for which $c W_t<=G_t$ for every $t>=tau$. It satisfies $3/2<=Lambda<31/16$ and depends on $B$ alone.

#lead[Certified finite-time bounds.][For $T>=32$ and all $B>=1$,
$ Lambda-48/T^2 <= m_* /v(T) <= Lambda+16/T^2, $
$ abs(T^3 m_*-Lambda/2)<=26/T^2, quad
  abs(A T^6 eta_*-Lambda^2/8)<=27/T^2. $
In contrast the necessary local test has $1/72-1/(40T^2)<=A T^4 eta_0<=1/72$.]

#proof[Write $m=c v(T)$, $d=D_t-D_T$ and divide the margin in §16 by $A a$. Its sign compares $2d(1-2d^2)$ with
$ 6d^2a m+4d a^2 m^2 + c v(t) ((1-a^2)(1-(1+a^2)m^2)
       +g(d)/A (1-m^2)). $
On $[tau,4]$ use $D_t>=1/68$ and bound the change from the limiting inequality after division by $d$. On $[4,T]$ use a difference quotient for $v(t)-v(T)$ and the strict slack from $W_t<=9/16$. This avoids a divergent bound as $t$ tends to $T$. Then $m^2-2m^4<=A S(m)<=m^2$ gives the noise bounds.]

The $T^(-6)$ law is for fixed $B$. For fixed shear one must substitute $B=1+b^2 T$ in the uniform inequalities, including the dependence of $Lambda$ on $B$.

#verified("normalized","scaled_lower","scaled_upper","cubic_error","sixth_error","local_fourth")

#sc(19,"The limiting time of an earlier maximum")

The constant in §18 can be computed from one isolated algebraic root. Put $u=1/(1+t^2)$, $p=256 A+16u^2-u^4$, $q=u(1-u)$ and $r=8-u^2$. Let $u_*$ be the unique root in $[0,1]$ of
$ C(u)=A(-2048+4096u-768u^2+512u^3) $
$ quad -640u^2+768u^3+88u^4-112u^5-5u^6+6u^7. $

#lead[Location.][We have $17/32<u_*<35/64$, and
$ Lambda=(32A r(u_*))/(sqrt(q(u_*))p(u_*)), quad t_*=sqrt((1-u_*)/u_*). $
For $T>=32$, every earlier maximizer at the sharp threshold satisfies
$ tau<=t<2, quad abs(1/(1+t^2)-u_*)<=16/T, quad abs(t-t_*)<=64/T. $]

#proof[The square of $G_t/W_t$ equals $(32 A)^2 r^2/(q p^2)$. Its derivative in $u$ has the sign of $C$. The polynomial $C(u)-1000 A u$ is strictly increasing on $[0,1]$. The signs at the two bracketing points are opposite. Applying the derivative comparison after subtracting $(u-u_*)^2$ gives the stronger growth estimate
$ (G_t/W_t)^2>=Lambda^2+(u-u_*)^2. $
The finite-time contact equation places every earlier maximizer below two with $G_t/W_t<=Lambda+64/T^2$. Substitute and translate back to time.]

For example, at $B=1$ the expressions give $u_* approx 0.543015$, $t_* approx 0.917371$ and $Lambda approx 1.916121$. These decimals are numerical illustrations. Uniqueness for finite $T$ of the earlier maximizer is not asserted.

#verified("station_root","unique_price","septic_formula","price_growth","tied_time","tied_limit")


#sc(20,"A signed sum at distinct real roots")

For real polynomials $p,r$ and $a<b$ let $Q(p,r)$ sum the signs of $r$ over the distinct roots of $p$ in $(a,b)$. Take an empty list if $p$ is identically zero. We give the details of the implementation in Lean so that equality cases in §17 are reproducible.

#lead[Sturm–Tarski formula.][Start with $p,p' r$. From a pair $p_i,p_(i+1)$ form the next entry $c_i (k_i p_(i+1)-p_i)$ with $c_i>0$ constant and $k_i$ polynomial. End at a zero entry. Let $f$ sum the products of the signs of adjacent entries. Then
$ f(b^-)-f(a^+)=2Q(p,r). $]

#proof[At an interior zero of one entry with its neighbors nonzero, those neighbors have opposite signs. The two adjacent contributions cancel. The chain recurrence also works with common zeros. On a punctured neighborhood, successively remove the contributions of pairs where the intermediate ratio has a pole, pairing it with the next ratio of opposite sign.

For a root $x$ of $p$ of order $n>0$ write $(t-x)p'=p u$ locally with $u(x)=n$. If $r(x)!=0$, the leading pair contributes a jump of $2 op("sgn")(r(x))$ and the tail is locally constant away from $x$. If $r(x)=0$, the ratio $p' r/p$ extends continuously. The recurrence gives zero jump for the whole chain. Individual pairs can still jump, as in $p(t)=t$, $r(t)=t^2$ at zero. Subtracting the accumulated jumps leaves the same constant on either side of every point. Connectedness gives the difference formula.]

The implementation stores rational coefficients in descending order. Each new nonzero entry is the negative remainder divided by the absolute value of its leading coefficient. Descent in list length proves termination. This normalization leaves all signs unchanged.

#verified("next_chain","log_factor","root_regular","chain_root","query_sum","next_formula","signed_chain","endpoint_score")

#sc(21,"Detecting a contact without rounding roots")

Each endpoint may be a different real number of the form $h+k sqrt(d)$ for rational $h,k,d$ with $d>=0$. Horner evaluation in that quadratic extension gives the sign by rational comparisons and squaring. At a zero, differentiate to the first nonzero value, reversing the sign on the left for odd order. The zero polynomial has inward sign zero.

#lead[Two queries.][Let $p=P'$. At its interior roots we have
$ P>=0 quad <==> quad Q(p,P^2)=Q(p,P), $
$ P!=0 quad <==> quad Q(p,P^2)=Q(p,1), $
where the conditions on the left are universal. A negative value contributes two to the first difference. A zero contributes one to the second difference taken in reverse order.]

Together with the two endpoint signs this decides interval nonnegativity. To test contact, include the left endpoint and exclude $T$. A shortcut when the left sign is positive counts interior roots of $P$. No roots means success. With a root and a chain reaching a nonzero constant, a simple zero forces a sign change. Other cases use the general test.

#slot[Inputs.][The functions #mono("terminal") and #mono("boundary") accept rational $B>=1$, $T>0$, $0<=m<=R$. Each returns no answer exactly outside this domain. For $T<=1$ the first returns true and the second false, since no greatest noise level exists. For $T>1$ they decide $m<=m_*$ and $m=m_*$ respectively. The long test starts when $4<3(T^2-1)^2$.]

The terminal test applies at every noise level giving that $m$. The equality test uses $eta=S(m)/2$. At the clipped endpoint $m=R$ every larger noise level gives the same decision.

#verified("query_correct","tests_iff","touches_iff","rapid_iff","record_real","pass_cutoff","contact_cutoff","measured","boundary_exact","decision_correct")

#sc(22,"A rational enclosure for the noise threshold")

For rational $B>=1$, $T>1$ and $e>0$ put
$ n=floor(log_2 (floor(1/e)+1)), quad D=16 dot 2^n. $
If $m_0$ passes, take $l=h=m_0$. Otherwise bisect $[0,m_0]$ exactly $n$ times. The left endpoint $l$ passes and the right endpoint $h$ fails for a nondegenerate bracket. In either case
$ l<=m_*<=h, quad h-l<=m_0 2^(-n)< e. $

#lead[Logarithm with directed rounding.][Take $u=g(l)/A<=1/32$ and
$ L=-sum_(i=1)^n ((-u)^i)/(2i), quad j=floor(D L). $
Then
$ max(0,(j-1)/D)<=eta_*<(j+2)/D. $
The width is at most $3/D<e$.]

#proof[The series error for $log(1+u)/2$ is at most $2^(-n)/32$. An increase in the amplitude changes $S$ by at most one quarter as much. Since $m_0<=1/4$, the total error in $L$ is at most $1/D$. The strict upper inequality follows from the floor operation.]

Any nonnegative noise at or below the lower bound passes. Any noise at or above the upper bound fails. In particular the test resolves every case at distance at least $e$ from the threshold. There is no conversion from arbitrary real noise to exact rational $m$ implicit in this procedure. For a rational amplitude the test of §21 includes equality without any tolerance.

#verified("bracket_outcomes","series_error","center_error","round_box","verify","solve_cut","solve_resolves")


#sc(23,"Finding a rational counterexample")

A negative decision can identify a rational time where the terminal power budget is impossible. We first solve an auxiliary problem. Given rational polynomials $p,q$ on a rational interval $[a,b]$, determine if both are strictly positive somewhere and return such a rational point.

#lead[Four queries.][Check the endpoints. If neither qualifies but a common positive point exists, the product of the two positive parts has a positive interior maximum. There $(p q)'=0$. For signs $u,v$ the quantity
$ u v (1+u)(1+v) $
is four when both are positive and zero otherwise. Sum the signs of $p q,p^2 q,p q^2,(p q)^2$ over the roots of $(p q)'$ in the open interval. A positive sum detects a common positive point.]

If just one polynomial is known to be positive throughout the interval, test the other alone. If one is nonpositive throughout there is no qualifying point. The test works in the presence of common roots.

#proof[Bisect and keep a half with a common positive point until an endpoint or midpoint qualifies. To prove termination take the natural number
$ sum_(s,t in Z, s!=t) floor((b-a)/abs(t-s)), $
where $Z$ is the set of distinct real roots of $p q$. If the endpoints fail, continuity of the minimum of the two polynomials gives two roots enclosing a strictly positive point. Their distance is at most $b-a$, so at least one positive summand decreases strictly after halving. None increase.]

The measure uses real roots only in the proof. Running the search requires rational arithmetic and sign tests. No minimum root separation needs to be supplied by the user.

#verified("stationary_pair","joint_count","reachable_iff","separation_drop","witness_iff","witness_sound")

#sc(24,"An upper bound and a time to inspect")

Use $w,D,J$ from §17. For a trial cost $c>=0$, set
$ Q_c (t)=t^3-8c(1+t^2)^3, quad V_c=2c(1+t^2)^3, $
$ E_c (t)=(A+g(m))J(D)-A J(D+V_c). $

#lead[Value test.][For $t in [0,T]$ we have $F(t)>c$ exactly when $Q_c (t)>0$ and $E_c (t)>0$. The first test places $d+c/v(t)$ inside the amplitude cap and excludes zero time. The second compares its signal increase with $S(m)$. Apply §23 to the pair.]

The absolute ceiling is $v(t) R(t)=[t/(1+t^2)]^3/8<=1/64$. The maximum equals $1/64$ exactly when $T>=1$ and
$ (A+g(R)) A <= (A+g(m))(A+g(R-R(1))). $
Equality of the cost to the ceiling $1/64$ requires $t=1$.

#slot[Algorithm.][Use the terminal value when optimal and the absolute ceiling when attained. Otherwise start at $[v(T)m,m/4]$ and bisect the trial cost $floor(log_2 (floor(m/(2e))+1))$ times. Return a rational point beating the lower endpoint. The output $t,l,h$ satisfies
$ 0<t<=T, quad F(T)<=l<=F(t)<=max_(s in [0,T]) F(s)<=h, quad h-l<e. $]

The upper value suffices for the simultaneous field estimate in §7. At the selected time no estimator can guarantee a power error smaller than $l$. For a consistent history double both budgets. The accuracy is in the maximum value. There is no bound on distance to a maximizing time.

#verified("price_test","beats_bound","counter_iff","full_peak_exact","max_error","impossible_at_counter","guaranteed_window")

#sc(25,"A case with a missed early peak")

Take $B=1$, $T=8$, $m=1/500$. The terminal budget is $1/528125$. It fails at $t=23/16$. The peak is more than 13 percent higher than the terminal value, even though the terminal point is locally optimal from the left.

#let rt(t)=t*t/(4*(1+t*t))
#let vt(t)=t/(2*(1+t*t)*(1+t*t))
#let gg(x)=x*x*(1-x*x)
#let ratio(s)={
  let t=8*s
  let d=rt(8)-rt(t)
  let m=1/500
  let a=gg(d)+gg(m)*(1+gg(d)/2)
  let z=2*a/(1+calc.sqrt(1-4*a))
  vt(t)*(calc.min(rt(8),calc.sqrt(z))-d)/(vt(8)*m)
}
#align(center)[
#overlay-plot(355pt,130pt,((s=>ratio(s)/1.2,teal), (s=>1/1.2,grey)),
  ((0,[0]),(.125,[1]),(.25,[2]),(.5,[4]),(.75,[6]),(1,[8])),
  ((0,[0]),(.5,[0.6]),(1/1.2,[1]),(1,[1.2])))
#text(size:10.3pt,fill:grey)[Illustration of $F(t)/F(T)$ against time. The horizontal line marks one.]
]

Using $e=10^(-10)$ gives the rational time $977/1024$ and bounds
$ 30390049/14176747520000 <= max F <= 75977227/35441868800000. $
The maximum divided by the terminal value lies between $1.13211$ and $1.13215$. The sharp threshold satisfies
$ 13403/17179869184 <= eta_* < 107227/137438953472. $

#slot[Reproduction.][Run #mono("python3 examples/power.py") with each argument list from the research directory. The first case returns status 1 to indicate a counterexample.
#tight[
#mono("terminal 1 8 1/500") #linebreak()
#mono("peak 1 8 1/500 1e-10") #linebreak()
#mono("cutoff 1 8 1e-10")
]]


#sc(26,"What the proof certifies")

The new development contains 541 named theorems. The table groups the files under #mono("research/examples") by proof dependency. The section map is in #mono("records/power_report/claims.tsv").

#tbl((1.3fr,2.1fr,0.53fr),
  [*File group*],[*Result*],[*Count*],
  [#mono("power_gap") and #mono("power_late")],[Signal diameters, time scales, local and late tests],[88],
  [#mono("power_threshold") and two extensions],[Exact threshold, finite tests and long-time asymptotics],[198],
  [#mono("power_decide") and six extensions],[Signs, decision, brackets, search and optimization],[178],
  [#mono("power_fields")],[Measurement and simultaneous recovery],[33],
  [#mono("power_consistency")],[One output and forced loss],[38],
  [#mono("power_report")],[From exact decisions to field guarantees],[6])

#slot[Executable boundary.][The Lean programs decide value and threshold questions. Choosing a compatible solution uses classical choice. There is no effective representation of every noisy function, oracle for exact real comparisons, or algorithm here for reconstructing the compatible set of a given spatial record.]

#mono("python3 -B verify_example.py power_report") rebuilds and rechecks the Lean declarations. The Python CLI uses rational arithmetic and primitive integer polynomial remainders. Its optimizations and runtime are outside the kernel proof. Run #mono("python3 -B -m unittest examples.test_power") separately. The plot in §25 uses approximate arithmetic only for rendering.

A direct consequence for a simulator is that a requested power budget may force separate reports for different observables. Storing a single data-consistent history can lose a factor of two even with an observation covering the entire terminal plane in space-time.

#sc(27,"Prior work and limits")

The elementary upper bound of twice the radius for a compatible reconstruction follows from the diameter of the feasible set. It belongs to the theory of interpolation and information-based complexity #refs(1). Optimal recovery under inaccurate measurements and approximation priors has an extensive literature #refs(2,3). The problem here has a nonlinear signal, a time-dependent target and a requirement of joint physical realizability. The lower bounds in §§10–12 explain when the diameter is unavoidable.

The signed root formula and its mechanization have precedents in Isabelle/HOL #refs(4,5). Current Lean documentation includes a Sturm–Tarski identity and sign queries #refs(6,7). We give a development for the pinned Lean 4.19.0 project, connecting rational root tests to the two field tolerances. We claim no priority for the techniques or their combination.

These results require a known moving shock, fixed velocities, and the particular singular thermal feedback. No result on the unique evolution of arbitrary three-dimensional initial data or unknown interfaces follows.

== References
#tight[
#set text(size:10.1pt)
#set par(leading:4.5pt,spacing:6pt)
#ref(1)[#link("https://iiif.library.cmu.edu/file/Traub_box00014_fld00002_bdl0001_doc0001/Traub_box00014_fld00002_bdl0001_doc0001.pdf#page=117")[Interpolatory Algorithms], p. 104. Traub collection, Carnegie Mellon University Libraries.]
#ref(2)[S. Foucart and C. Liao. #link("https://arxiv.org/abs/2111.02601")[Optimal Recovery from Inaccurate Data in Hilbert Spaces]. arXiv 2111.02601.]
#ref(3)[S. Foucart. #link("https://arxiv.org/abs/2209.04985")[Full Recovery from Point Values]. arXiv 2209.04985.]
#ref(4)[W. Li. #link("https://isa-afp.org/entries/Sturm_Tarski.html")[The Sturm–Tarski Theorem]. Archive of Formal Proofs.]
#ref(5)[W. Li, G. O. Passmore and L. C. Paulson. #link("https://arxiv.org/abs/1506.08238")[Deciding Univariate Polynomial Problems Using Untrusted Certificates in Isabelle/HOL]. arXiv 1506.08238.]
#ref(6)[Lean community. #link("https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Polynomial/Sturm.html")[Mathlib.Analysis.Polynomial.Sturm]. Mathlib documentation.]
#ref(7)[#link("https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Data/Polynomial/SignQueries.html")[CslibFrontier.Foundations.Data.Polynomial.SignQueries]. CslibFrontier documentation.]
]
