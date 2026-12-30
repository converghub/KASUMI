#import "style.typ": *
#show: paper.with(
  id: "WP 33",
  title: "Four records preserve the full range of shock heating",
  short: "A calibrated shock and a finite thermal archive",
  date: "30 December 2026",
)
#set text(size:11.7pt)
#set par(leading:6.95pt,spacing:8.9pt)
#let sec(n,title)=linebreak-section(n,title)
#let tag(n,ref)=link(ref,[\[#n\]])
#let tab(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let graph-text(body,color:ink)=text(size:9.7pt,fill:color,body)
#label[Abstract] \
A measured jump fixes the increase in internal energy. The split between compression and heating can still depend on an unmeasured material state. We identify that state for a travelling shock crossing a capillary contact and two sheared layers. An observer may alternate exact inspections of the caloric law with noisy readings of shock heating. After any terminating run, four records in addition to the two fixed end states preserve the exact attainable heating interval. We construct examples that require all four, even with noise strictly below its bound. A single interval then gives sharp conditional errors for every moving volume. We verify the results in Lean.

= 1#h(.65em)What can be discarded after a run?

Fix the mechanical fields, geometry, end calibrations and noise limit. A material inspection gives the local energy law near a chosen positive specific volume and entropy. A scalar reading gives the difference of two weighted shock heat integrals. The observer can change the next question or stop after any reply.

#{
  let cell(title,value,col)=box(width:100%,height:73pt,inset:8pt,fill:if col==teal {tint} else {rgb("#f8f3ee")})[
    #set align(top+left)
    #set text(hyphenate:false)
    #text(size:10.1pt,fill:col,weight:"bold",title)
    #v(2pt)
    #set par(justify:false,leading:4pt)
    #graph-text(value)
  ]
  grid(columns:(1fr,16pt,1fr,16pt,1fr),align:horizon,
    cell([Adaptive history],[Material germs and scalar readings with error at most $epsilon$],teal),
    align(center)[$arrow.r$],
    cell([Retained constraints],[Three for the lower limit and one for the upper limit suffice],rust),
    align(center)[$arrow.r$],
    cell([Any target volume],[Attainable heat and work, three signed errors, sharp radii],teal))
}
#caption[Figure 1.][The same retained constraints serve every target. A direct inspection at the missing state supersedes both endpoint tests. The compression preserves a set of rates. The retained data need not reproduce the protocol or the entire material law.]

#lead[Main theorem.][For the family and measurements of Sections 2-5, the feasible solid shock heating rates of any realized run form a bounded interval, possibly a singleton. At most four additional records determine the same set, including membership of each endpoint. Four is the best uniform bound for subsets of realized records. Sections 6-11 give the proof.]

One exact reading that isolates a nonzero contribution from the solid front would already determine its rate. An experimenter who can choose that reading in advance faces a different problem from someone auditing existing records. Section 13 computes the errors in both heat and work for a noisy run.

#tab((1.1fr,1.25fr,1.32fr),
  [Example], [Compatible rates], [Best worst error],
  [Four inspections], [$q_0-h < q < q_0+h$], [$h$],
  [Three and one scalar], [$q_0-h < q <= q_0+h/2$], [$(3h)/4$],
  [One exact moving box], [$q=q_0$], [$0$],
)
#caption[Table 1.][Here $q_0$ is the common true rate and $h>0$ is the half-width from Section 10. The first two runs use the same material and different final queries. In each of those runs deleting any one of the four records enlarges the interval.]

#mini[All claims concern an explicit three-dimensional family with one uncertain thermal rate. The results assume a calibrated instrument and supplied numerical error bounds.]
#sec(2)[The calibrated flow]

Use dimensionless coordinates $(t,x,y,z)$. A plane shock moves at speed $D_f$ along $x$. Each stream $i=plus.minus 1$ has 18 weak equations for mass, momentum, total energy, thermal energy and deformation, including three column constraints for the solid. We specialize the fields of WP 29. The observation domain is $0<t<nu/k$, $y<2$, $abs(z)<R/2$.

#tab((.85fr,1fr,1.67fr),
  [Location], [Material], [Thermal role],
  [$1<y<2$], [Viscoelastic solid], [Unknown part of shock heating],
  [$0<y<1$], [Viscous liquid], [Shear and interstream resistance],
  [$f(z)<y<0$], [Gas], [Axial flow with a transverse gradient],
  [$y<f(z)$], [Lower liquid], [Pressure offset at a curved contact],
)
#caption[Table 2.][The contact $f(z)=-1-sqrt(R^2-z^2)$ has constant tension $sigma_c>0$ per stream. It carries a force and no intrinsic heat. A second contact at $y=0$ carries no shear. The plane $y=1$ permits slip. The front cuts all four regions.]

#slot[Gas trace.][Choose $gamma>1$, $M>=0$, $N>1$, any signed curl $omega$ and $R>0$. Put
$ D_f=M-N, quad p_0=1/gamma, quad d=(2(N^2-1))/(gamma+1), quad
 m_g=((gamma+1)N^2)/((gamma-1)N^2+2). $
The gas has pressures $p_0,p_1=p_0+d$, densities $1/a(y)^2,m_g/a(y)^2$ and axial speeds $D_f+N a(y),D_f+N a(y)/m_g$. Take $a>0$ of class $C^2$ with $a(-1/2)=1$ and $a'(-1/2)=-omega/N$. In the lower liquid shift pressure by $-sigma_c/R$ and specific energy by $sigma_c/(R rho)$. The effective pressure is positive. Requiring positive physical pressure there adds $sigma_c/R<p_0$.]

#slot[Sliding layers.][Use the same initial density $rho_0>0$ and stiffened gas parameters in the two upper materials. With exponent $g>1$, pressure offset $pi_0>=0$ and front side $j=0,1$, put
$ K=g(p_0+pi_0)+(g+1)d/2, quad Z=sqrt(rho_0 K), quad
 J_0=1, quad J_1=1-d/K, quad rho_j=rho_0/J_j. $
Let $b=0$ in the upper liquid and $b=1$ in the solid. For $alpha,nu,k,V,A_0>0$, set
$ u_(b i j)=(D_f+Z/rho_j, 0, alpha(y^2/2+nu t)+b V+i A_0 exp(-t)), quad
 F_j=mat(J_j,0,0;0,1,0;0,alpha t y,1). $
The dynamic viscosity $rho_j (nu-b k t)$ falls in the solid. Elastic shear adds the complementary stress. Their sum gives common traction $rho_j nu alpha$ at $y=1$ and frictional power $rho_j nu alpha V$ per stream. Put $A=A_0 exp(-t)$, $eta_b=nu-b k t$, $0<xi<1$. The heat flux has only a $y$ component
$ rho_j (eta_b alpha^2 y^3/3+(1-i xi) A^2 y+b nu alpha V+b k t alpha^2/3). $
The two streams exchange momentum and heat with coefficients $rho_j/2$ and $rho_j xi A^2/(2 Theta_j)$ (Section 3).]

#lead[Proposition 1.][For every choice above, a profile realizes laboratory Mach number $M$, upstream relative normal Mach number $N$, and curls $omega,omega/m_g$ at $y=-1/2$. It can equal one at any prescribed finite set and stay uniformly within any positive tolerance of one.]

#proof[Localize the prescribed derivative in a short interval around the station avoiding all other chosen sites. The axial normal velocity relative to the front is $N a$ upstream and the local sound speed is $a$. Differentiating the velocities gives the two curls.]
#sec(3)[One missing constitutive value]

Write $tau=1/rho$ for specific volume. For the two solid traces let $P_j=p_j+pi_0$, $Theta_j=P_j/((g-1)rho_j c_v)$ and $s_j=c_v ln(P_j/rho_j^g)$ with $c_v>0$. The local energy chart with reference energy $e_r$ is
$ U_*(tau,s)=tau (exp(s/c_v) tau^(-g)/(g-1)+pi_0)+e_r. $
In stream $i$ put $h_i=4-y+i$. The reference heat capacity is $c_v/h_i$, the temperature $h_i Theta_j$ and entropy $s_j/h_i$. We express all laws in the common coordinates $(tau,s)$ by multiplying that entropy by $h_i$. The factor stays positive on the domain.

Keep the complete germs of $U_*$ at $X_0=(tau_0,s_0)$ and $X_1=(tau_1,s_1)$, where $tau_1<tau_0$ and $s_1>s_0$. Equality of germs means equality on some neighborhood, of unspecified size. The candidate law $U$ must be smooth on $tau>0$ with positive definite Hessian and gradient $(-p,Theta)$ satisfying $p,Theta>0$ throughout this domain. Write $e_j=U_*(X_j)$. Adiabatic compression reaches $X_*= (tau_1,s_0)$. Both traces skip this state.

#lead[Proposition 2.][The shock heat flux per solid stream and the corresponding work are
$ q=Z(e_1-U(X_*)), quad c=Z(U(X_*)-e_0). $
The exact range of $q$ over the allowed laws is
$ 0<q<q_"max", quad q_"max"=min(d^2/(2Z),Z Theta_1 (s_1-s_0)). $]

#proof[The two measured tangents bound $U(X_*)$ strictly from below by $e_0+p_0 (tau_0-tau_1)$ and $e_1-Theta_1 (s_1-s_0)$. It is strictly below $e_1$. The jump gives $e_1-e_0=(p_0+p_1)(tau_0-tau_1)/2$ and $tau_0-tau_1=d/Z^2$. Conversely, at any intermediate value $u$, choose a positive pressure larger than $(u-e_0)/(tau_0-tau_1)$ and temperature between zero and $(e_1-u)/(s_1-s_0)$. The two-way support test of Section 6 gives an extension.]

The adiabatic subtraction has a gas counterpart in Ryu et al. #tag(1,<r1>). Only the end germs are calibrated. For $pi_0>0$ the reference chart itself loses positive pressure far from the measured points. The extension maintains positive pressure everywhere on $tau>0$.

== Elastic and entropy conditions

With $B=F^top F$, $J=det F$, $G=B_(y z)$, take the solid energy
$ W_w (F)=k/2 G^2 + (w k)/2 norm(B-mat(J^2,0,0;0,1+G^2,G;0,G,1))^2 . $
Use the Frobenius norm. The second term and its first derivative vanish along the observed matrices. At or above the sufficient weight in Section 13 below, the model has a uniform positive second variation for rank-one and entropy increments throughout $0<t<nu/k$. Caloric replacements preserve the germs at reached states. Matching both upper materials ensures the stream and mixture entropy inequalities on the same interval.

#slot[Allowed elastic laws.][The more general hypothesis #mono[MaterialConditions] permits any smooth, objective, nonnegative elastic energy that agrees with the base energy and first Piola stress on both solid continuations and has the germ of $W_w$ at all reached solid deformations. We fix it before comparing caloric laws. The positive second variation is a local material test. Stability under motion of the free surface is a separate question.]
#sec(4)[How a window sees the solid front]

A sensor is a nonnegative, measurable spacetime weight $phi$, bounded on compact sets, of compact support and zero outside the domain. This admits indicators of the open cells below. Its reading is the shock heat integrated with this weight. A signed gauge $s$ subtracts two sensor readings. Either weight can be zero.

For one weight write
$ B(phi)=2 integral_(1<y<2) phi(t,D_f t,y,z) thin d t thin d y thin d z . $
For $s=(phi_+,phi_-)$ set $beta_s=B(phi_+)-B(phi_-)$. The intercept $b_s$ is the remaining signed shock heating, calculated with the solid heat contribution set to zero. The zero is an algebraic substitution, outside the range of Proposition 2.

#lead[Theorem 3.][Every allowed law $U$ gives finite readings for every sensor. Its signed display equals $b_s+beta_s q$. As $q$ ranges over the open interval in Proposition 2, all these display functions occur. The weak right-hand sides coincide. Shock heat and reversible work change by opposite amounts.]

#proof[Only the two solid crossings are marked. Each has mass flux $Z$ and, after the entropy scaling of Section 3, reaches the same missing state $X_*$. Pushing the two weighted mass fluxes into thermodynamic state space gives the point measure $Z B(phi) delta_(X_*)$. The remaining faces contribute zero to this measure. Replacing $U$ by $U'$ therefore changes the integrated shock heat by $-Z B(phi)(U'(X_*)-U(X_*))$. The pressure work gains this amount with its sign reversed. Subtract the readings and use Proposition 2. The additional integrability requirement on the difference of two laws holds automatically because this measure is supported at one point with finite mass. By Proposition 2 each rate is attained by a single law valid for all the sensors at once.]

== A gauge calibrated by its duration

Take $0<T<=nu/k$ and $L>0$. Follow the shock in a box
$ 0<t<T, quad abs(x-D_f t)<L, quad -2-R<y<2, quad abs(z)<R/2. $
The solid part at the shock has transverse area $R$, independent of $L$. Thus
$ beta=2T R, quad q=("display"-b)/(2T R). $
One exact box reading determines every other gauge, including windows that were never measured. Two such boxes subtracted have zero sensitivity precisely when their durations coincide. Increasing the axial width cannot change this condition.

#slot[Nearly equal durations.][For the difference of tracking boxes with durations $T,T'$, a display error bounded by $epsilon$ causes an absolute error at most $epsilon/(2 R abs(T-T'))$ in direct inversion for $T!=T'$. This error amplification diverges as the durations coalesce. The physically allowed interval may still bound the result of a constrained inversion.]

#slot[An interior test.][For each allowed duration, a nonnegative $C^1$ test can equal one at both the arc and the sliding joint on the shock at $t=T/2,z=0$. It has positive exposure, positive transverse surface force pairing, and strictly positive values of all five heat integrals for every allowed law.]

#mini[The calibrated reading isolates the shock contribution. A thermometer, or the total change of internal energy alone, does not supply it. In particular the latter cannot distinguish the two terms that cancel in Theorem 3.]
#sec(5)[Adaptive measurement and replay]

An observer uses a terminating decision tree. Each node stops, measures a signed gauge, or inspects the exact germ of $U$ at a chosen thermodynamic point. The entire answer can select the next node. No common depth bound or continuity of this choice is required. Only observations on the realized branch enter the following criteria.

#lead[Theorem 4. Exact observations.][A target signed display is fixed by an exact history if and only if at least one of the following holds.

+ Its own signed exposure is zero.
+ The observer inspected the germ at $X_*$.
+ Some recorded signed exposure was nonzero.]

#proof[Zero exposure leaves the intercept. A germ at $X_*$ gives its energy directly, and a nonzero signed exposure gives $q$ by division. For the converse, a finite set of inspections missing $X_*$ leaves a neighborhood free of their sites and the two end states. A smooth bump in that neighborhood changes the energy at $X_*$ by any sufficiently small amount of either sign. Strict gradient signs and positive curvature persist on the compact support. A zero-exposure reading is unchanged, hence so is the entire history. Section 6 gives the full remaining interval when inspection volumes are positive.]

== Bounded scalar errors

Every scalar display has an additive error of absolute value at most $epsilon>=0$. The errors may vary separately at repeated visits. Inspections remain exact. Write $A$ for all visited material points and $Y$ for the pairs $(s,r_s)$ of gauges and recorded values. A repeated gauge may occur with several values. Let $I(A)$ be the attainable rates matching all germs at $A$ and both end states. Let $W$ denote the rates for which a candidate law and an allowed error stream reproduce the same answer sequence.

#lead[Theorem 5. Replay.][For any realized history,
$ W=I(A) inter inter.big_((s,r_s) in Y) {q : abs(b_s + beta_s q-r_s)<=epsilon}. $
There is no further constraint from stopping or choosing future instruments.]

#proof[Induct on the tree along the observed answers. Matching an inspection is equality of germs. At a scalar node use error $r_s-b_s-beta_s q$ and pass the rest of the stream to the continuation at $r_s$. The stated inequalities are necessary and ensure this construction is feasible at every visit, including repeated gauges. Conversely equality of replies forces the same choices up to the same terminal node.]

The realized law witnesses $W!=emptyset$. Hence readings with $beta_s=0$ impose no restriction. For $beta_s!=0$ the scalar constraint becomes a closed interval
$ [m_s-rho_s,m_s+rho_s], quad m_s=(r_s-b_s)/beta_s, quad rho_s=epsilon/abs(beta_s). $
This set description would change with a shared unknown instrument bias. Adaptive set membership estimation with quantized replies addresses related design questions #tag(2,<r2>).
#sec(6)[From inspected germs to strict endpoints]

Let $A$ be any compact set of inspected points in $tau>0$ and write $S=A union {X_0,X_1}$. Inspections come from an allowed law $U$. If $X_* in S$, the only possible rate is $Z(e_1-U(X_*))$. Otherwise put $T_x=U(x)+nabla U(x) dot (X_*-x)$ and $lambda(u)=Z(e_1-u)$.

Call an average of up to three points $x_i=(v_i,z_i) in S$ admissible if
$ w_i>=0, quad sum_i w_i=1, quad sum_i w_i v_i <= tau_1, quad sum_i w_i z_i >= s_0. $
The one-point average at $X_1$ qualifies. Define
$ L=max_(x in S) T_x, quad H=min_"admissible" sum_i w_i U(x_i). $

#lead[Theorem 6.][If $X_* in.not S$, the exact rate interval is $I(A)=(lambda(H),lambda(L))$. At most three inspected states enforce its strict lower bound. At most one enforces its strict upper bound. The two end states remain fixed.]

#proof[The extrema exist by compactness, using zero weights to pad an average. Let $u$ be a candidate energy at $X_*$. The measured supporting planes require $L<u$. At $X_*$ a derivative $(-P,Theta)$ with $P,Theta>0$ must satisfy, for each $x=(tau_x,s_x) in S$,
$ 0 < U(x)-u + P(tau_x-tau_1)+Theta(s_0-s_x) . $
Averaging gives $u<H$. Conversely the strict two-variable alternative in #mono[Envelope.direct_iff] says that $u<H$ supplies such a derivative. In finite data this is the determinant test of Section 8. For clarity, if a triple had no such pair $(P,Theta)$, separation of its strict half-planes together with the two sign constraints would give a positive dependence. Divide by the sum of weights on measured rows, which is positive since the sign rows alone are independent. The result is an admissible average with energy at most $u$, a contradiction.

Each triple therefore has a witness with positive slack. By continuity each witness works on a neighborhood of that triple. Finitely many neighborhoods cover $S^3$, so a common positive margin and a compact rectangle in the open positive quadrant suffice for every triple. Intersect each closed half-plane with that rectangle, imposing this margin. Planar Helly gives intersection for every finite family. Compactness then gives one positive pair satisfying all the original strict tests.

The strict inequalities in both directions permit a smooth, positive-curvature germ with value $u$ and derivative $(-P,Theta)$ at $X_*$. Apply #mono[Envelope.extra_jet] to preserve the original law near every point of $S$. That extension uses smooth maxima with a positive separation margin and keeps gradients in the open convex cone $(-P,Theta)$, $P,Theta>0$. Thus every interior energy is realized and both endpoints are excluded. The decreasing map $lambda$ reverses their order. Retaining the minimizer of the average or maximizer of the tangent preserves the corresponding inequality.]

#slot[How much of the germ matters?][For a fixed realized record, only its position, value and two first derivatives enter the two bounds. A germ contains more information, which may have affected the observer's choices. The extension above preserves those choices by matching the germs themselves. For comparison, Azagra and Mudarra #tag(3,<r3>) study convex $C^1$ extension of first jets on compact sets.]
#sec(7)[Which constraints must be retained?]

Take the actual history of Section 5 and assume positive specific volume for every inspection. The two end calibrations are always available. Selecting a record means keeping an inspected site with its material data, or a gauge paired with one received value. For subsets $T subset.eq A$, $Y' subset.eq Y$, let $W(T,Y')$ denote the right side of Theorem 5 using only the retained records.

#lead[Theorem 7.][Some $T,Y'$ satisfy
$ abs(T)+abs(Y')<=4, quad W(T,Y')=W. $
The equality includes membership of both endpoints. All histories in this theorem have at least one compatible law. The conclusion is independent of the original number of records.]

#proof[If $X_*$ was inspected, keep just that inspection. Otherwise write $I(A)=(l,u)$. Theorem 6 supplies one set of at most three material records enforcing $q>l$, and another of at most one enforcing $q<u$. For gauges with $beta_s!=0$, let $l'$ be the largest lower endpoint of their closed strips and $u'$ the smallest upper endpoint. Choose an attaining gauge separately at each end. The finite history ensures they exist if any such gauges occur.

#tab((.88fr,1.85fr,.94fr,.71fr),
  [Condition],[Constraint to retain],[Result],[Cost],
  [$l' > l$],[Strip attaining $l'$],[$q>=l'$],[1],
  [$l' <= l$],[Material average],[$q>l$],[At most 3],
  [$u' < u$],[Strip attaining $u'$],[$q<=u'$],[1],
  [$u' >= u$],[Material tangent],[$q<u$],[At most 1],
)
#caption[Table 3.][Use the two material rows if there is no active gauge. Ties favor material constraints. A fixed end calibration used in an average or tangent costs zero additional records.]

On each side the chosen records enforce every omitted inequality on that side. Their union thus gives a subset of $W$. Conversely, discarding constraints cannot remove any feasible rate. The costs add to at most four, and may overlap.]

== Why the open ends matter

Suppose the material alone requires $1<q<4$ and a gauge allows $1<=q<=3$. Keeping the gauge alone would include $q=1$. Both sets have the same midpoint and worst absolute error, but give different answers to a query asking whether $q=1$ is physically possible. The numbers here illustrate the set operations in arbitrary units.

#slot[When do two suffice?][If both scalar extremes cut strictly inside the material interval, at most two scalar records suffice. They can coincide. A single gauge of nonzero sensitivity with $epsilon=0$ fixes both ends. If a realized history contains only scalar reports, the same two-record bound holds even when a material endpoint dominates, since all of its material constraints are the fixed calibrations.]

#slot[Counting convention.][The result concerns a subset of measured constraints. It does not bound the size of the observer's decision tree, the cost of obtaining a germ, or the number of bits in an exact real. Small bases for optimization problems are classical #tag(4,<r4>). Here separate endpoint witnesses preserve an entire projected interval with its strict inequalities.]
#sec(8)[Finite arithmetic on the retained data]

Use the two coordinates $x_(i,1),x_(i,2)$ of each material site. For each retained scalar report store $(b_s,beta_s,r_s)$. For every retained material site and the two trace states store $(x_i,U_i,nabla U_i)$. The common tolerance and calibration are known. Use $u=e_1-q/Z$ to test a candidate rate $q$. If a site equals $X_*$, require its recorded value there, together with all scalar constraints. Otherwise require $u$ to exceed every recorded tangent at $X_*$ and pass the following strict upper tests.

== Eliminating the unobserved derivative

Write the strict tests from Section 6 as
$ c_i-u d_i + v_i dot (P,Theta)>0, quad
 v_i=(x_(i,1)-tau_1,s_0-x_(i,2)), quad (c_i,d_i)=(U_i,1). $
Add rows $v=(1,0),(0,1)$ with $c=d=0$ for positivity. For ordered tuples use $D_(i j)=det(v_i,v_j)$. Consider only the active cases in Table 4.

#tab((.63fr,1.55fr,1.62fr),
  [Rows], [Active when], [Weights $w$ in row order],
  [$i$], [$v_i=0$], [$1$],
  [$i,j$], [$D_(i j)=0$ and $v_i dot v_j<0$], [$-v_i dot v_j, v_i dot v_i$],
  [$i,j,k$], [$D_(j k),D_(k i),D_(i j)>0$], [$D_(j k),D_(k i),D_(i j)$],
)
#caption[Table 4.][Any active tuple has $sum w_i v_i=0$ and $sum w_i d_i>0$. A positive dependence cannot use just the two sign rows.]

#lead[Proposition 8.][Every active tuple requires $u<C_w=(sum w_i c_i)/(sum w_i d_i)$. These inequalities and the tangent and scalar tests above are sufficient. If $k<=4$ additional sites were kept, the enumeration uses $m+m^2+m^3$ ordered tuples with $m=k+4$, at most $584$.]

#proof[Weight and sum the strict inequalities. In the reverse direction, infeasibility gives a positive dependence with nonpositive weighted constant. Normalize its weights to sum to one. Among normalized nonnegative dependencies minimizing the weighted constant, choose an extreme point. The two zero slope sums and one normalization leave at most three nonzero weights. The zero vector, opposing pair or oriented triple of Table 4 lists such a dependence up to scaling. There are $k+2$ material rows and two sign rows. The maximum count is $8+64+512$.]

For feasible data without a direct inspection, take the maximum of $0$, all $lambda(C_w)$ and all scalar lower limits. Take the minimum of $q_"max"$, all $lambda(T_x)$ and all scalar upper limits. These are the infimum and supremum. Retest each end with the original strict and closed inequalities. The count excludes finding the subset in the full record, comparisons with tangents, and evaluating the physical windows. For instance, a direct search can compute the original endpoints with all rows, retain the attaining active tuple and tangent, and then apply the comparison rule of Table 3. Each active tuple uses at most three sites.

#tab((1.7fr,.58fr,.58fr,.58fr,.58fr,.58fr),
  [Extra sites $k$], [0], [1], [2], [3], [4],
  [Ordered tuples], [84], [155], [258], [399], [584],
)
#caption[Table 5.][The count includes repetitions and inactive tuples. Only active cases require division. Values and comparisons use exact real arithmetic. Rounding can decide a near tie incorrectly and change inclusion of an endpoint.]
#sec(9)[A configuration requiring all four records]

The following dimensionless interpolation data will be moved into a small neighborhood of the missing state. Until that step the center is $o=(2,0)$ in the plane of specific volume and entropy. For a trial at $o$ with value $u$ and derivative $(-P,Theta)$, let $d_i=x_i-o$.

#{
  let X(a)=69pt+40pt*a
  let Y(b)=104pt-40pt*b
  let mark(a,b,name,dx,dy,col)={
    place(top+left,dx:X(a)-3pt,dy:Y(b)-3pt,circle(radius:3pt,fill:col))
    place(top+left,dx:X(a)+dx,dy:Y(b)+dy,graph-text(name,color:col))
  }
  let fig=box(width:176pt,height:171pt)[
    #for t in (-1,0,1,2) {
      place(top+left,line(start:(X(-1),Y(t)),end:(X(2),Y(t)),stroke:.55pt+rule))
      place(top+left,line(start:(X(t),Y(-1)),end:(X(t),Y(2)),stroke:.55pt+rule))
    }
    #place(top+left,polygon(fill:tint,stroke:1.25pt+teal,(X(-1),Y(-1)),(X(1),Y(0)),(X(0),Y(1))))
    #place(top+left,line(start:(X(0),Y(0)),end:(X(2),Y(2)),stroke:(paint:rust,thickness:1pt,dash:"dashed")))
    #mark(-1,-1,[A],-14pt,-4pt,teal)
    #mark(1,0,[B],7pt,-4pt,teal)
    #mark(0,1,[C],-14pt,-5pt,teal)
    #mark(2,2,[D],7pt,-4pt,rust)
    #mark(0,0,[$o$],-11pt,-9pt,ink)
    #place(top+left,dx:6pt,dy:0pt,graph-text([Entropy],color:grey))
    #place(top+left,dx:81pt,dy:152pt,graph-text([Specific volume],color:grey))
  ]
  grid(columns:(177pt,1fr),gutter:7pt,align:horizon,fig,[
    #tab((.55fr,1fr,.65fr,.8fr,.8fr),
      [Site], [$d_i$], [$U_i$], [$P_i$], [$Theta_i$],
      [A], [$(-1,-1)$], [38], [11], [1],
      [B], [$(1,0)$], [20], [9], [2],
      [C], [$(0,1)$], [32], [15], [5],
      [D], [$(2,2)$], [16], [9.3], [2.7],
    )
    #tight[One grid spacing is one unit in each direction. The three vectors to A, B and C sum to zero.]
  ])
}
#caption[Figure 2.][The triangle fixes an upper value bound through its average. The point D provides the tightest lower tangent. Decimals here and in Table 6 are exact.]

#lead[Lemma 9.][The strict support conditions in both directions hold for some derivative at $o$ exactly when $29.2<u<30$. Removing any one row permits a value outside that interval.]

#proof[The tangent values at $o$ are $28,29,27,29.2$. The candidate tangent must in turn obey $u+(-P,Theta) dot d_i<U_i$. Sum the first three inequalities to get $3u<90$. The choice $(P,Theta)=(10,2)$ works throughout this interval. In order A through D, the directed gaps $U_j-U_i-(-P_i,Theta_i) dot (x_j-x_i)$ form the matrix
$ mat(0,3,3,8;2,0,1,1;1,8,0,9;2.2,0.1,0.1,0). $
All off-diagonal entries are positive. Table 6 proves the omission claim.]

#tab((.9fr,.8fr,.65fr,.65fr,1.65fr),
  [Omitted], [$u$], [$P$], [$Theta$], [Violated bound],
  [A], [30.05], [10.1], [1.9], [Upper],
  [B], [30.05], [9.8], [1.9], [Upper],
  [C], [30.05], [10.1], [2.2], [Upper],
  [D], [29.1], [10], [2], [Lower],
)
#caption[Table 6.][Each trial tangent lies strictly below all three remaining data values, and each trial value lies strictly above the remaining tangents. For example, removing A gives predictions $19.95,31.95,13.65$ at B, C, D.]

These four sites are auxiliary. Section 10 embeds them next to any actual missing state, retaining the two physical end calibrations and any compact earlier catalogue away from that state.
#sec(10)[Local sharpness after earlier inspections]

Fix a true law $U$ and a compact catalogue $cal(A)$ in positive specific volume missing $X_*$. Include the two fixed states in $cal(A)$. Put $q_0=Z(e_1-U(X_*))$. Choose any neighborhood of $X_*$.

#lead[Theorem 10.][For every sufficiently small $a>0$ a law $U_a$ preserves all original germs on $cal(A)$ and at $X_*$. There are four additional sites in the chosen neighborhood, disjoint from $cal(A) union {X_*}$. With their $U_a$ germs the exact rate set, even with all old constraints, is
$ q_0-h < q < q_0+h, quad h=2/5 Z a^2. $
Among subsets of the old and new sites, retaining this interval requires and is guaranteed by keeping all four new sites, with both trace calibrations always available.]

#proof[Let $b=U(X_*)$, $g=nabla U(X_*)$, $b_0=29.6$, $g_0=(-10,2)$. For an auxiliary position $x=o+d$, energy $u$ and derivative $l$, use
$ x'=X_*+a d, quad l'=g+a(l-g_0), $
$ u'=b+a g dot d+a^2(u-b_0-g_0 dot d). $
Each directed support gap is multiplied by exactly $a^2$. The transformed data have positive volumes and the required gradient signs for all sufficiently small $a$. Their strict support gaps against $cal(A)$ persist uniformly by compactness and strict separation from $X_*$. The same reasoning applies to the omission trials and the central values at $29.2,30$ with slope $g_0$. Affinity covers all intermediate central values.

The central row $(o,b_0,g_0)$ transforms to the true first jet at $X_*$. Interpolate the four transformed rows with positive curvature. Strict support against the central jet and $cal(A)$ allows the compact extension theorem to preserve the full original germs at those old sites and $X_*$. This gives a single law $U_a$ for all four inspections.

To test an alternative central energy, keep only the required measured germs. The construction of Section 6 realizes each transformed interior value and the relevant omission trials. Conversely any competitor's central jet can be unscaled. The upper bound from A, B, C and the lower tangent from D in Lemma 9 hold for every unscaled derivative, regardless of sign. Thus the open energy interval has half-width $0.4a^2$. Reversing it gives the stated rate interval. Dropping A, B or C permits $q_0-9h/8$. Dropping D permits $q_0+5h/4$.]

#slot[Quantifier order.][The site offsets are fixed by Figure 2. The size allowed for $a$ may depend on the true law, neighborhood and earlier sites. The new law can depend on $a$. The theorem does not assert that every fixed constitutive law requires four readings.]

#lead[Corollary 10.1.][Start with any exact history that has missed $X_*$ and has only zero-exposure gauges. Assume every inspection has positive specific volume. Take the catalogue to consist of those sites and the two trace states. Use $U_a$ as the true law for the continuation. Among continuations inspecting only old sites and the four new sites, the open interval of Theorem 10 is preserved exactly when every new gauge on the realized path has zero exposure and all four sites are visited.]

#proof[Earlier replies agree because both the original germs and $q_0$ were preserved. A nonzero exposure makes the set a singleton. Otherwise replay reduces to matching the union of the old and new inspected germs. Theorem 10 applies to that union.]
#sec(11)[Three material inspections and a noisy box]

Choose the law $U_a$ of Theorem 10. Inspect the germs at the transformed A, B and C. Take a signed gauge with $beta_s!=0$, for instance any tracking box from Section 4. The single additive measurement error and the declared bound are
$ e=-3/8 beta_s h, quad epsilon=7/8 abs(beta_s) h . $
These satisfy $0<abs(e)<epsilon$. The recorded scalar is $b_s+beta_s q_0+e$.

#lead[Theorem 11.][The exact set of compatible rates is $q_0-h<q<=q_0+h/2$. Every proper subset of these four records enlarges the set. The unique minimax estimate of $q$ is $q_0-h/4$, with worst absolute error $(3h)/4$.]

#{
  let X(v)=302pt+105pt*v
  let bar(a,b,y,title,col,la,lb)={
    place(top+left,dy:y - 6pt,graph-text(title,color:col))
    place(top+left,line(start:(X(a),y),end:(X(b),y),stroke:2.25pt+col))
    for (v,closed) in ((a,la),(b,lb)){
      place(top+left,dx:X(v)-3.1pt,dy:y - 3.1pt,circle(radius:3.1pt,fill:if closed {col} else {white},stroke:1.3pt+col))
    }
  }
  box(width:100%,height:145pt)[
    #for (v,s) in ((-1.25,[$-5/4$]),(-1,[$-1$]),(-.25,[$-1/4$]),(0,[0]),(.5,[$1/2$]),(1,[1])){
      let p=X(v)
      place(top+left,line(start:(p,9pt),end:(p,102pt),stroke:.55pt+rule))
      place(top+left,dx:p - 13pt,dy:106pt,box(width:26pt,align(center,graph-text(s,color:grey))))
    }
    #bar(-1,1,23pt,[All four material sites],teal,false,false)
    #bar(-1.25,.5,54pt,[Scalar strip],rust,true,true)
    #bar(-1,.5,85pt,[Sites A, B, C and gauge],ink,false,true)
    #place(top+left,dx:X(-.25)-3.5pt,dy:81.5pt,rect(width:7pt,height:7pt,fill:ink))
    #place(top+left,dx:230pt,dy:128pt,graph-text([Normalized rate $(q-q_0)/h$],color:grey))
  ]
}
#caption[Figure 3.][An open circle excludes the limit. A filled circle includes it. The square is the minimax center. The middle row shows just the scalar inequality before material constraints.]

#proof[The three germs imply $q>q_0-h$ by the averaged upper energy bound. The scalar gives $-5/4<=(q-q_0)/h<=1/2$. Every remaining rate was already feasible with all four material sites. Thus the intersection is exact. Omitting any one of A, B or C permits the corresponding trial at $-9/8$, inside the scalar strip. Omitting the gauge permits $3/4$, inside the four-site interval. The midpoint and radius follow by taking the closure, as in Section 12.]

The bound depends on the scale of the construction and the chosen exposure. It disproves a universal three-record compression rule even when the measured error leaves strict slack. No particular laboratory noise level is assumed to realize the example.

== What does the fourth record buy?

In normalized units the optimum is $-1/4$. Reading the gauge as exact gives $-3/8$. Keeping the old estimate $q_0$ would be exact for the particular law that generated the data, yet worse for some laws with precisely the same record.

#tab((1.8fr,1fr,1.2fr),
  [Choice of estimate], [Offset in units of $h$], [Worst error in units of $h$],
  [Midpoint of compatible rates], [$-1/4$], [$3/4$],
  [Direct scalar inversion], [$-3/8$], [$7/8$],
  [True value in this example], [$0$], [$1$],
)
#caption[Table 7.][Each row follows by taking the larger distance to the two limits. The last row is a comparison only. The unknown true value is unnecessary for computing the first two estimates.]
#sec(12)[One archive for every control volume]

Take an open slab $V$ cut by finitely many moving graph walls with compact closure, lying in the physical domain. Its thermal input $I_V$ is the difference of internal energies on the end slices plus exterior thermal outflow, including wall motion. Let $Q(q)=b_V+beta_V q$ be its shock heat, where $beta_V>=0$. Let $R_V$ contain the four fixed heats from drag, liquid viscosity, solid viscosity and interfacial slip, and write $r_V$ for their sum. Thermal balance gives reversible work $I_V-r_V-Q(q)$.

A numerical assessment supplies a total discrepancy $D$ in storage change and two nonnegative bounds $tau,sigma$ for trajectory differences. Here $tau$ is an error tolerance. The three signed errors $(X,Y,Z_e)$ obey
$ X+Y+Z_e=D, quad abs(X-D)<=tau, quad abs(Z_e)<=sigma . $
For example, let $Delta_0$ be the continuum storage change and $Delta_1,Delta_2,Delta_3$ the changes from a spatially discretized evolution, exact backward Euler steps and the stopped iterations, starting from common discrete data. Then
$ X=Delta_1-Delta_0, quad Y=Delta_2-Delta_1, quad Z_e=Delta_3-Delta_2, quad D=Delta_3-Delta_0. $
Bounds on $abs(Delta_1-Delta_3)$ and $abs(Delta_2-Delta_3)$ suffice. The comparison theorem #mono[Film.from_one_path] gives one route under additional trajectory hypotheses. Here we take $D,tau,sigma$ as inputs. The error class admits every triple satisfying the sum constraint and the two bounds. A fixed numerical scheme may realize a smaller set.

#lead[Theorem 12.][The exact set of nine entries after the run consists of
$ M(q,u,v)=(Q(q),R_V,D+u,v-u,-v,I_V-r_V-Q(q)), $
for $q in W$, $abs(u)<=tau$, $abs(v)<=sigma$. Each sums to $I_V+D$. The subset from Theorem 7 preserve this set for every $V,D,tau,sigma$ simultaneously.]

#proof[Set $u=X-D$ and $v=-Z_e$. The sum enforces $Y=v-u$. Conversely every allowed pair gives an error triple. Theorem 5 realizes each compatible rate with its full history. Theorem 3 and the thermal balance fix all physical entries. The error constraints are independent of the choice of caloric law.]

Let $l=inf W$, $r=sup W$, $c=(l+r)/2$, $h_V=beta_V (r-l)/2$ and $M_0=M(c,0,0)$. Any linear contrast with weights $w_0,...,w_8$ has exact worst error about $w dot M_0$ equal to
$ R(w)=abs(w_0-w_8) h_V+abs(w_5-w_6) tau+abs(w_6-w_7) sigma . $
Indeed the difference is a sum of three independent signed variations. Choose their signs to approach either extreme. Closing $W$ leaves every continuous absolute-error bound unchanged. For a proposed estimate $a$, the sharp bound is $abs(a-w dot M_0)+R(w)$.

#slot[All nine entries.][The coordinate half-widths are
$ d=(h_V,0,0,0,0,tau,tau+sigma,sigma,h_V). $
For any proposed vector $m$ the worst maximum norm error is $max_i (abs(m_i-(M_0)_i)+d_i)$. Thus $M_0$ preserves the balance and attains the least radius $max(h_V,tau+sigma)$. This is conditional optimal recovery for a given record #tag(5,<r5>). Independent rounding of the nine midpoints would need an additional check.]
#sec(13)[Transferring two readings to a third box]

Take a gas at rest at the marked point, $M=0$, and choose $N=2$, $gamma=g=2$, $omega=3$. The shock moves left at speed 2. The downstream curl at the same height is $3/2$. Set $R=1$, $sigma_c=1/4$, $rho_0=c_v=1$, $pi_0=e_r=0$. Take all five positive drive parameters in Section 2 equal to one and $xi=1/2$. The window lasts one time unit. Use the elastic law $W_49$ of Section 3.

#slot[Checking the weight.][The sufficient threshold from WP 29, Section 13, uses $K_0=(p_0+pi_0)/rho_0$, $A=((g+1)/(g-1))^2$, $B=2 alpha nu/k$ and $C_0=min(1+B^4,1+A^2)$. It is
$ w_0=min(k,K_0)/(2 k)+1/2 max(A(1+B^2)/2, ((3+k A/K_0) C_0+1+8 B^2)/4). $
Here $K_0=1/2$, $A=9$, $B=2$, $C_0=17$. Hence $w_0=1/4+1/2 max(45/2,390/4)=49$.]

The pressure rise is $d=2$ and $K=4$. Hence $Z=2$, $J_1=1/2$ and the upper densities are 1 and 2. The pressures are $1/2,5/2$, with $e_0=1/2$, $e_1=5/4$ and $s_1-s_0=ln(5/4)$. Proposition 2 gives
$ 0<q<min(1,5/2 ln(5/4)) approx 0.55786. $
The reference chart evaluated at $X_*$ gives energy 1, hence $q=0.5$. We leave only the two trace germs fixed and collect the following synthetic readings. The common tolerance is $0.015$. All entries except the displayed logarithm approximation are exact.

#tab((.95fr,.85fr,.95fr,1.25fr,1.35fr),
  [Tracking box], [Duration], [Exposure], [Reading less intercept], [Rates allowed by the reading],
  [First], [$1/2$], [1], [0.275], [$[0.26,0.29]$],
  [Second], [$1/4$], [$1/2$], [0.150], [$[0.27,0.33]$],
)
#caption[Table 8.][Axial half-width is arbitrary and positive. We subtract each box's own intercept. The two records are compatible with $q=0.28$ and errors $-0.005$ and $0.010$.]

Their intersection is $[0.27,0.29]$. Every point of this interval satisfies the material constraint, since $ln(5/4)>=1/5$. The data therefore exclude the complete reference chart while allowing a material identical to it near both traces. The best conditional rate estimate is $0.28$ with error at most $0.01$. The second reading alone would give $0.30$ with error at most $0.03$.

== A longer unmeasured exposure

Use a third tracking box of duration $3/4$ and the supplied values $D=0.02$, $tau=0.007$, $sigma=0.004$. Write $C=I_V-r_V-b_V$. The exposure is $1.5$. Applying Theorem 12 gives the following intervals for this box.

#tab((1.43fr,1.6fr,1fr,1fr),
  [Entry], [Attainable interval], [Estimate], [Radius],
  [Shock heat less $b_V$], [$[0.405,0.435]$], [0.420], [0.015],
  [Work less $C$], [$[-0.435,-0.405]$], [$-0.420$], [0.015],
  [Spatial $X$], [$[0.013,0.027]$], [0.020], [0.007],
  [Temporal $Y$], [$[-0.011,0.011]$], [0], [0.011],
  [Iteration $Z_e$], [$[-0.004,0.004]$], [0], [0.004],
)
#caption[Table 9.][The four other heat terms are known. The optimal maximum error over all nine entries is $0.015$. These are conditional bounds for integrated quantities in a constructed data set.]

The sum of shock heat and work has zero uncertainty. Their difference has radius $0.030$. The sum $X+Y$ has radius $0.004$ because $X+Y=D-Z_e$. Adding the two separate radii would give $0.018$. The full joint set matters when a decision uses several entries together.
#sec(14)[Relation to earlier results]

#slot[Earlier KASUMI results.][WP 29 supplies the travelling solution and solid stability test. WP 30 studies the curved surface balance. WP 31 varies the measurement windows to recover five physical heats. WP 32 characterizes recovery through signed measures and studies small errors in the full thermal balance. Here the unmeasured solid states reduce to one point. This restriction makes it possible to follow a completed adaptive run for arbitrary bounded scalar errors, retain the exact feasible interval and prove a sharp lower bound on the number of retained constraints.]

#slot[The thermodynamic inverse problem.][Adiabatic subtraction has an established use in estimating heat generation at gas shocks #tag(1,<r1>). Dilts #tag(6,<r6>) estimates consistent, stable derivatives from tabulated data. Here the unknowns are the values between calibrated neighborhoods. Germs at two traces can agree to every order while the energy at an intermediate state varies. The compact extension step maintains both derivative signs, strict curvature and agreement on neighborhoods. These conditions differ from the prescribed values and gradients in convex $C^1$ interpolation #tag(3,<r3>).]

#slot[How many measurements?][Adaptive thresholding in set membership estimation #tag(2,<r2>) uses previously received data to refine the next measurement. Baranowski #tag(7,<r7>) compares finite sampling with continuous-history minimax reconstruction for linear systems with bounded noise. We ask how many constraints from an already completed run reproduce one conditional set. Our four-record upper bound uses a planar feasibility problem of the type behind small bases in geometric optimization #tag(4,<r4>). The lower bound requires realizing indispensable constraints with genuine caloric germs in a coupled flow.]

#slot[What Lean certifies.][The estimates implement the local worst-case criterion of optimal recovery #tag(5,<r5>). Boldo et al. #tag(8,<r8>) follow a wave-equation scheme through convergence and a floating-point C implementation. Here the formal result ends at real-arithmetic identities and conditional error inequalities. It assumes the two numerical bounds of Section 12. The comparisons are selective and establish no claim of priority.]

== References

#{
set text(size:10.9pt)
set par(leading:5.8pt,spacing:6pt)
[
#ref(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/pdf/astro-ph/0305164#page=9")[Cosmological shock waves and their role in the large scale structure of the universe]. Eq. (3).] <r1>
#ref(2)[M. Casini, A. Garulli and A. Vicino (2023). #link("https://arxiv.org/abs/2311.00611")[Adaptive threshold selection for set membership state estimation with quantized measurements]. arXiv 2311.00611.] <r2>
#ref(3)[D. Azagra and C. Mudarra (2020 revision). #link("https://arxiv.org/abs/1911.04166")[Convex $C^1$ extensions of 1-jets from compact subsets of Hilbert spaces]. arXiv 1911.04166.] <r3>
#ref(4)[N. Amenta (1994). #link("https://doi.org/10.1007/BF02574379")[Helly-type theorems and generalized linear programming]. Discrete & Computational Geometry 12, 241-261.] <r4>
#ref(5)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/pdf/2004.00192v1#page=3")[Instances of computational optimal recovery. Dealing with observation errors]. arXiv 2004.00192v1, pp. 2-3.] <r5>
#ref(6)[G. A. Dilts (2005). #link("https://arxiv.org/abs/physics/0510195")[Consistent thermodynamic derivative estimates for tabular equations of state]. arXiv physics/0510195.] <r6>
#ref(7)[J. Baranowski (2026). #link("https://arxiv.org/abs/2610.26326")[Beyond observability. Sharp sample bounds for minimax state reconstruction]. arXiv 2610.26326, preprint.] <r7>
#ref(8)[S. Boldo, F. Clément, J.-C. Filliâtre, M. Mayero, G. Melquiond and P. Weis (2014 revision). #link("https://arxiv.org/abs/1212.6641")[Trusting computations. A mechanized proof from partial differential equations to actual program]. Research report RR-8197, arXiv 1212.6641.] <r8>
]
}
#sec(15)[Proof map, reproduction and scope]

The source root is #mono[ImpactArcObserver.lean] in #mono[research/proofs/formal]. The declaration #mono[observer] combines the exact observation theorem, four-record archive, adaptive continuation and mixed lower bound for a fixed experiment. The declaration #mono[all_speeds] constructs experiments with independently specified incident laboratory Mach number, relative shock Mach number and vorticity. Both use #mono[Kasumi.Impact.Atlas.ArcObserver] as namespace.

#tab((.9fr,1.37fr,1.93fr),
  [Paper],[Module suffix],[Key declaration],
  [Sections 2–3],[AllMach],[all_mach],
  [Theorem 3],[Family, Response],[matches_loads, scalar],
  [Tracking box],[Tracking],[recover, duration_iff],
  [Theorems 4–5],[Branch, Noise],[decidable_record, replay],
  [Theorem 6],[Interval, Sources],[extrema, sources],
  [Theorem 7],[Combined],[four_noisy],
  [Proposition 8],[Data, Certificate],[test_bound, certificate],
  [Section 10],[Scale, Central],[gap_eq, middle],
  [Theorem 10],[Sharp, Optimal],[local_sharpness, optimal],
  [Theorem 11],[Clipped, Mixed],[mixed_irredundant, physical_mixture],
  [Theorem 12],[Support, Ledger],[sharp_support, all_volumes],
)
#caption[Table 10.][Prepend #mono[ImpactArcObserver] to each suffix. The index #mono[records/observatory/claims.tsv] includes all 200 named axiom queries across the 50 modules with this prefix and selected supporting results, including the unscaled numerical data in #mono[ImpactFourData].]

== Reproducing the check

Use Python 3.10 or newer and Lean 4.19.0 with the mathlib revision pinned in #mono[research/proofs]. Run from #mono[research]. The first line prepares the dependencies. It can be omitted with #mono[MATHLIB_PROJECT] set to a prepared checkout at that revision.

#block(fill:tint,inset:9pt,width:100%)[
#mono[(cd proofs && lake update && lake exe cache get)] \
#mono("python3 -B verify.py observatory --list") \
#mono[python3 -B verify.py observatory]
]

The saved audit covers 674 local modules, including 624 shared with earlier papers. It reports 4,872 named source queries and 8,187 theorem declarations including generated ones. The audit and kernel replay totals agree. The reported axioms are #mono[propext], #mono[Quot.sound] and #mono[Classical.choice]. Checking the stored source fingerprint alone does not replay the proofs. The exposition, diagrams and numerical illustration in Section 13 are outside the kernel.

#lead[Scope of the result.][The shock plane, curved interface and shear deformation are prescribed. The observer has exact access to material germs and calibrated shock readings up to bounded additive error. Removing these assumptions would change the inverse problem. Recovering a general three-dimensional flow with moving shocks, interacting vortices, evolving free surfaces and unknown solid deformation would require a forward solution theory and a separate error analysis.]

#mini[Working paper for review. AI assistance was used in mathematical development, formalization and writing.]
