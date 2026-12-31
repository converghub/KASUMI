#import "style.typ": *
#show: paper.with(
  id: "WP 44",
  title: "Which boundary determines the motion of a three-dimensional body?",
  short: "Weak transport and moving boundaries",
  date: "31 December 2026",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let tbl(cols,..xs) = tight(text(size:10.6pt,table(columns:cols,inset:(x:5pt,y:6pt),..xs)))
#let refs(..xs) = text(fill:teal, size:9pt, "["+xs.pos().map(str).join(", ")+"]")
#let verified(..xs) = block(above:10pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(xs.pos().join("  /  "))
])
#let dista = math.op("dist")
#set text(size:12.85pt)
#set par(leading:10.9pt,spacing:13pt)
#show math.equation: set text(size:12.25pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)

#label[Abstract] \
One isolated point can change a distance measurement while contributing nothing to any spatial integral. In a three-dimensional model driven by that measurement, the point changes the velocity on a region of positive volume. We characterize all solutions of a kinetic weak equation and prove uniqueness of the observable motion when the force reads the boundary of the volume support. For a family with the original force the sharp terminal error radius is $1/12$. For the corrected model we derive error bounds from a residual and a boundary point cloud. Lean 4 checks the proofs.

= 1#h(.65em)What does the force measure?

Use the maximum norm on $RR^3$, time $t in [0,1]$ and coordinate vectors $e_0,e_1,e_2$. All quantities are dimensionless. Let $S$ be the initial compact region and $W_t$ its reported position. Unit density gives the mass measure $mu_t = 1_(W_t) thin d x$. Define
$ C(U) = { x : abs(B(x,r) inter U)>0 " for every " r>0 }, quad A=C(S). $
Here bars denote volume. Write $D(U)=dista(e_0,partial U)$, with $D=0$ for an empty boundary. The scalar acceleration $b(t)$ acts along $e_0$.

#tbl((1fr,1.28fr,1.46fr),
  [Force rule],[Allowed regions],[Uniqueness conclusion],
  [$b(t)=D(W_t)$],[Compact time slices],[Fails even with Lipschitz motion of the frontier.],
  [$b(t)=D(W_t)$],[$W_t=C(W_t)$ throughout],[The region and its velocity are unique when $S=A$.],
  [$b(t)=D(C(W_t))$],[Compact time slices],[The support and the velocity on it are unique for every compact $S$.])

#slot[What changes from WP 43.][That paper constructed a material motion and verified weak balances. Here the weak equation is the starting point. It uses every joint test of position and velocity. The unknowns include the region and its velocity. No trajectories are prescribed.]

#lead[Scope.][We use a fixed initial shear and a spatially uniform acceleration in a pressureless model. Theorems below apply to this kinetic formulation. A general thermal and elastic three-phase problem with shocks requires additional equations and hypotheses.]

#sc(2,"Recovering motion from integral data")

Set $g(p) = 1/2 min(1,max(-1,p_2)) e_1$. Each $W_t$ is compact, $W_0=S$, $v_t$ is continuous on $W_t$ and $b$ is continuous on $[0,1]$. A single velocity is assigned to each occupied point. For every $C^1$ function $phi(t,x,u)$ on $RR times RR^3 times RR^3$ and every $s in [0,1]$ require
$ integral_(W_s) phi(s,x,v_s (x)) thin d x - integral_S phi(0,p,g(p)) thin d p $
$ = integral_0^s integral_(W_t) D phi(t,x,v_t (x))[1,v_t (x),b(t)e_0] thin d x thin d t . $
Here $D phi$ is the total differential. The spatial integral on the right must be integrable in time. No differentiability in time of the reported sets or velocities is assumed.

#lead[Theorem 1. Classification for prescribed acceleration.][Let $q'=b$, $a'=q$ with zero initial values. Write
$ F_t (p)=p+t g(p)+a(t)e_0, quad V_t (x)=g(x)+q(t)e_0. $
The weak equation holds if and only if at every time
$ C(W_t)=F_t (A), quad v_t = V_t " on " C(W_t). $]

#proof[Extend $b$ continuously by clamping time before taking its two primitives. On phase space introduce the inverse flight coordinates
$ w=u-q(t)e_0, quad p=x-a(t)e_0-t w. $
Every $C^1$ function of $(p,w)$ is a valid test whose transport derivative vanishes. Thus all its integrals agree with those of the initial graph. A compact set agrees with its volume support almost everywhere, since the open null neighborhoods admit a countable subcover. The two compact images of the supports agree. Indeed a nonnegative smooth function vanishing exactly on either image has zero integral on the other. Continuity and the support condition force it to vanish at every point there. Inverting the flight coordinates gives the stated graph, since the third coordinate is fixed.]

#slot[Converse.][The shear translates one coordinate on each fixed layer and preserves volume. Along the resulting flight the derivative of the test equals the displayed integrand. Integrate in time, apply Fubini on the compact label cylinder and change variables. The two support identities allow replacement by the reported graph in every spatial integral.]

#verified("carrier_ae","same_image","invariant","identify","classify")

#sc(3,"Closing the feedback loop")

For a scalar $z$ write $H_(t,z)(p)=p+t g(p)+z e_0$. Each map is a volume-preserving homeomorphism, with inverse $x arrow.r x-t g(x)-z e_0$. Thus it takes frontiers to frontiers. The support rule reduces Theorem 1 to
$ (a,q)' = L_A (t,a,q) = (q, dista(e_0,H_(t,a)(partial A))), quad (a,q)(0)=(0,0). $

#lead[Theorem 2. Existence and uniqueness.][The support rule has a solution for every compact $S$. All solutions agree on $C(W_t)$ and on its velocity at every time. For the original rule in the class $W_t=C(W_t)$, existence with uniqueness of these regions and velocities is equivalent to $S$ being compact and $S=C(S)$.]

#proof[Pair points with the same boundary label. A shift of $z$ by $h$ moves every point by $abs(h)$, so the scalar distance changes by at most $abs(h)$. The right side is 1-Lipschitz in the maximum norm of the two states. Continuity in time follows from bounded shear. The finite-interval flow construction in WP 43 gives existence and uniqueness. Extend the primitives as in Theorem 1. Transporting $S$ itself gives a witness, since $C(F_t (S))=F_t (A)$. Every other solution yields the same two states by Theorem 1. If $S=A$, this witness stays equal to its support. The converse follows at time zero.]

#slot[What remains free.][Changing reported sets on null sets cannot change their volume supports. With the support rule one may therefore keep the same matter and report extra isolated points. The uniqueness statement leaves such points, and velocities in empty space, unspecified.]

#slot[Theorem 3. When the original rule is sufficient.][Suppose $A$ is nonempty. A solution with the original rule satisfies the support rule exactly when $D(W_t)=D(C(W_t))$ throughout. At each time one point of matter suffices to recover $q$ from the first component of its velocity. Its time derivative determines $b$, including the one-sided values at the endpoints. Conversely equal loads give the same weak equation.]

#slot[Mechanical consequences.][The recovered motion also satisfies the material evolution law of WP 43 on $A$. Every bounded measurable subregion transported by this motion satisfies the weak mass, momentum and kinetic-energy balances with the same force. On $abs(p_2)<1$ the deformation gradient has entry $(1,2)=t/2$ and determinant one. These kinematics do not determine an elastic stress.]

#verified("all_compact","material_iff","force_test","material_equations")

#sc(4,"From boundary samples to field error")

Let a cloud $P$ approximate $partial A$ to radius $rho >= 0$ in both directions. Each point of either set must have a partner in the other within $rho$. A finite cloud exists for every $rho>0$ by compactness. Define the sampled right side
$ L_P^* (t,z,w) = (w,dista(e_0,H_(t,z)(P))). $
Take a continuous reconstruction $y=(z,w)$ with right derivative throughout $[0,1)$, initial error at most $delta$ and residual $norm(y'_+ - L_P^* (t,y)) <= epsilon$. These are input bounds, including all errors in the reconstruction. Define
$ R(t) = delta exp(t) + (epsilon+3 rho/2)(exp(t)-1), quad Y_t=H_(t,z(t)). $

#lead[Theorem 4. A posteriori estimate.][For every solution with the support rule and every time, the following bounds hold without a reference trajectory.]

#tbl((2.85fr,1fr),[Measured discrepancy],[Upper bound],
  [Placement, uniformly in the material label],[$R(t)$],
  [Velocity on matter against $g(x)+w(t)e_0$ at the same point],[$R(t)$],
  [True acceleration against the sampled acceleration],[$R(t)+3 rho/2$],
  [Hausdorff distance of the actual frontier to $partial Y_t (A)$],[$R(t)$],
  [Hausdorff distance of the actual frontier to $Y_t (P)$],[$R(t)+3 rho/2$])

#proof[The spatial Lipschitz constant of $H_(t,z)$ is at most $1+t/2<=3/2$. Replacing the boundary by the cloud thus costs at most $3 rho/2$ in the right side. Grönwall's inequality for the two states gives $R(t)$. Equal-label pairing bounds the frontier displacement. One additional pairing with the cloud yields the last row.]

#slot[Phase labels.][If $A$ is known, let $B$ consist of points within $R(t)$ of some point on $partial Y_t (A)$. A disagreement between $C(W_t)$ and $Y_t (A)$ forces a closed ball of that radius to meet both sides of the computed boundary. Hence all labels outside $B$ are correct, and the disagreement volume is at most $abs(B)$. A cloud alone does not specify the inside of a region.]

#slot[Inputs to check.][For nonempty finite $P$ the sampled acceleration is the minimum of distances to moved samples. One still needs the two covering bounds and a residual estimate between time nodes. Matching only the time-node values does not supply that estimate.]

#verified("state_error","field_certificate","finite_cloud","cloud_front")

#sc(5,"An explicit certificate and a point query")

Assume $0 in partial A$ and $p_0 <= 0$ on $partial A$. This includes the closed box $[-2,0] times [-1,1]^2$. Use the exact initial boundary and the rational polynomials
$ z(t) = t^2/2 - t^4/24 + t^6/720 - t^8/40320 + t^10/3628800, $
$ w(t) = t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880 - t^11/39916800. $

#lead[Theorem 5. Uniform radius.][On the whole interval the placement, velocity on matter, acceleration and frontier errors of this pair are at most
$ R_* = 1 / 23000000. $
The phase label is correct outside the boundary band of this radius.]

#proof[Here $z<=1$. The moved origin is on the boundary at $z e_0$, and every boundary point has first coordinate at most $z$. Thus the computed distance is $1-z$. Differentiate to get $z'-w=t^11/39916800$ and $w'=1-z$. With $delta=rho=0$, Theorem 4 with the full initial frontier gives $(exp(t)-1)/39916800$. The bound $exp(1)<=2.73$ suffices.]

The earlier radius for the lower-degree approximation in WP 43 was $1/2000$. The guaranteed radius has decreased by a factor of 11,500. This ratio compares analytical bounds. Both certificates use exact real arithmetic.

== A spatial query for the closed box

The approximate inverse label at time $t$ is $p^* = x-z(t)e_0-t g(x)$. The shear uses the unchanged third coordinate, so the inverse error is also at most $R_*$. Put $r=norm(p^* +e_0)_infinity$.

#tbl((1.15fr,2.31fr),[Test],[Decision],
  [$r+R_* <=1$],[Inside. Report $g(x)+w(t)e_0$ with radius $R_*$.],
  [$r>1+R_*$],[Outside. No velocity of matter is reported.],
  [Otherwise],[Undetermined. Return the inverse label and the bound.])

For $t=1$, $x=(0,0,1/2)$, the estimate is inside. Its first velocity component is $33588829/39916800$ and the acceleration estimate is $1960649/3628800$. The accompanying program evaluates rational inputs without floating-point rounding.

#verified("poly_residual","polynomial_certificate","inverse_error","query")

#sc(6,"A point that changes the force")

Return to the original law $b=D(W_t)$. Use the same initial box as in Section 5. For $0<=theta<=1$ choose
$ r_theta (t) = (1-theta)t + theta t^2, quad b_theta (t)=1-r_theta (t), $
$ q_theta (t) = (1-theta)(t-t^2/2) + theta(t-t^3/3), $
$ a_theta (t) = (1-theta)(t^2/2-t^3/6) + theta(t^2/2-t^4/12). $
Write $F_t^theta = H_(t,a_theta (t))$. Take the reported region and velocity to be
$ W_t^theta = F_t^theta (S) union {r_theta (t)e_0}, quad v_t^theta (x)=g(x)+q_theta (t)e_0. $

#lead[Theorem 6. Nonuniqueness with regular time dependence.][Every member solves the same weak problem with the original force. Initial sets and velocities agree pointwise. Each region and its frontier vary in time with Hausdorff Lipschitz constant at most two.]

#proof[The extra point starts at the origin. Since $a_theta <= r_theta <= 1$, the entire region lies behind the extra point along axis zero. The point belongs to the frontier and realizes the distance $1-r_theta$ to the probe. Thus $dot(q)_theta=1-r_theta$ and $dot(a)_theta=q_theta$. Inserting a singleton changes no spatial integral. The volume-preserving transport formula therefore proves the weak equation with the required load.]

The frontier is the union of the transported frontier and the added point. The speed of that point is at most two. The speed of each bulk label is also at most two, by the uniform shear bound and $abs(q_theta)<=1$. Pair equal labels and the added points at the two times to obtain the two Lipschitz bounds.

#slot[Why the distinction matters.][The weak equation integrates with respect to volume. It supplies no motion law for a point outside the support. Such a point can change a topological frontier and thereby the acceleration of the entire body. None of these solutions satisfies the support rule. At time one the added point is the probe itself, while the support lies strictly behind it.]

#verified("Ghost.family","Ghost.time_regular","Ghost.excluded")

#sc(7,"The sharp cost of the ambiguity")

At time one the two extreme solutions share the same added point. Their bulk shifts are $1/3$ and $5/12$. A neighborhood of $(3/8)e_0$ lies inside the second region and outside the first. In particular their symmetric difference has positive volume. The intersection also has positive volume, since it contains a neighborhood of the origin.

#align(center,block(width:393pt,height:113pt,above:10pt,below:2pt,{
  let note(x,y,s,clr:ink) = place(top+left,dx:x*1pt,dy:y*1pt,text(size:9.7pt,fill:clr,s))
  let px(r) = 225+r*120
  let dotat(r,y) = place(top+left,dx:(px(r) - 3.3)*1pt,dy:(y - 3.3)*1pt,circle(radius:3.3pt,fill:rust))
  for (y,a,b,name,clr) in ((30,-5/3,1/3,[$theta=0$],teal),(63,-19/12,5/12,[$theta=1$],ink)) {
    place(top+left,dx:px(a)*1pt,dy:(y - 5)*1pt,rect(width:240pt,height:10pt,fill:clr))
    dotat(1,y)
    note(110,y - 19,name,clr:clr)
  }
  note(256,8,[$1/3$],clr:teal)
  note(269,43,[$5/12$])
  note(324,8,[Added point],clr:rust)
  place(top+left,dx:15pt,dy:84pt,line(length:362pt,stroke:.65pt+grey))
  for (r,s) in ((-1.5,[$-1.5$]),(-1,[$-1$]),(-.5,[$-0.5$]),(0,[$0$]),(.5,[$0.5$]),(1,[$1$])) {
    place(top+left,dx:px(r)*1pt,dy:81pt,line(end:(0pt,6pt),stroke:.65pt+grey))
    note(px(r) - 5,90,s)
  }
}))
#caption[Figure 1.][Terminal projection onto coordinate zero. The intervals show the two supports. Both isolated points lie at the probe. Horizontal distances are to scale.]

#lead[Theorem 7. Exact minimax error for the constructed family.][Consider one estimate $u(x)$ for all members. Require
$ norm(u(x)-v_1^theta (x))_infinity <= R $
almost everywhere on $W_1^theta$ for each $theta$. The least possible $R$ is $1/12$.]

#proof[The velocity distance between any two members at a common point is $abs(theta-eta)/6$. The choice $theta=1/2$ gives the upper bound. On the common region of the two endpoints one can discard both exceptional null sets and still find a point. The triangle inequality there forces $2R>=1/6$.]

#slot[Information available to the estimator.][The choice of $u$ can use the common initial data and the force law. It cannot depend on the unknown parameter. Observing the intervening force history would change the estimation problem.]

The radius is a lower bound for the larger class of all weak solutions with the original force. The matching upper bound is specific to this family. Enforcing the support rule changes the problem, so the smaller error bound of Section 5 is consistent with this result.

#verified("Ghost.shape_gap","Ghost.terminal_gap","Ghost.sharp")

#sc(8,"Relation to other models and verification")

Characteristic uniqueness for continuity equations has a substantial history #refs(1). Here the inverse phase coordinates are explicit. The support recovery step matters because a topological force can distinguish representatives of a mass distribution. Slepčev studies nonlocal front motion in a level-set formulation #refs(2). Our acceleration depends on distance to a frontier and acts uniformly throughout the body.

Nonlocal Euler systems admit different solution concepts and different uniqueness results #refs(3). Kinetic equations can also lead to pressureless equations through a hydrodynamic limit #refs(4). We impose a kinetic graph equation at the outset. The classification uses more tests than mass, momentum and kinetic energy alone.

The nonlinear shell problem in #refs(5) couples heat-conducting compressible flow to an elastic boundary. The present model has no pressure, heat transfer, solid constitutive response or imposed external walls. Its support is a homeomorphic image of its initial support. The proof provides no general theorem for shock interaction, topology changes, heat identification or arbitrary Mach numbers. We make no priority claim.

== Reproduction record

The proof source #mono[examples/kinetic.lean] contains 99 named results. The local dependency closure includes #mono[examples/evolve_feedback.lean] from WP 43. A clean Lean 4.19.0 build checked 11 modules, 288 named results and 498 kernel theorems including generated declarations. The dependencies on axioms are confined to propositional extensionality, classical choice and quotient soundness.

Run #mono[python3 -B verify_example.py kinetic] under #mono[research/]. The theorem index and the audit receipt are in #mono[records/kinetic/]. The rational evaluator #mono[examples/kinetic.py] is tested separately. Its Python implementation and input parsing are outside the kernel proof.

== References

#tight[
#set text(size:10.3pt)
#set par(leading:5pt,spacing:6pt)
#ref(1)[L. Ambrosio and P. Bernard. #link("https://arxiv.org/abs/0807.1592")[Uniqueness of signed measures solving the continuity equation for Osgood vector fields]. arXiv 0807.1592.]
#ref(2)[D. Slepčev. #link("https://www.math.cmu.edu/users/slepcev/nonlocal.pdf#page=1")[Approximation schemes for propagation of fronts with nonlocal velocities and Neumann boundary conditions]. Nonlinear Analysis 52, 79–115 (2003).]
#ref(3)[J. A. Carrillo, E. Feireisl, P. Gwiazda and A. Świerczewska-Gwiazda. #link("https://arxiv.org/abs/1512.03116")[Weak solutions for Euler systems with non-local interactions]. arXiv 1512.03116.]
#ref(4)[J. A. Carrillo, Y.-P. Choi and J. Jung. #link("https://arxiv.org/abs/2007.04613")[Quantifying the hydrodynamic limit of Vlasov-type equations with alignment and nonlocal forces]. arXiv 2007.04613.]
#ref(5)[D. Breit and S. Schwarzacher. #link("https://arxiv.org/abs/2101.00824")[Navier-Stokes-Fourier fluids interacting with elastic shells]. arXiv 2101.00824.]
]
