#import "style.typ": *
#show: paper.with(
  id: "WP 45",
  title: "When mass and momentum determine a moving shear flow",
  short: "Pressureless motion and interphase drag",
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
Can balance laws recover the motion of a region whose boundary is itself an input to the force? For a clipped three-dimensional shear, mass, momentum and a kinetic energy inequality determine the support and velocity, even with an unresolved stress controlled by excess energy. We prove existence and uniqueness for finitely many interacting regions and bound the error of their momentum fields on all of space. For symmetric drag, the growth exponent in a weighted estimate is independent of the drag coefficients. Lean checks both the reconstruction and the estimates.

= 1#h(.65em)The force reads the occupied region

Work in $RR^3$ with coordinates $0,1,2$ and $0 <= t <= 1$. Use the maximum norm for distances, and the Euclidean norm in kinetic energy. All quantities are dimensionless. Initially a phase occupies a compact set $S$ at unit density, with velocity
$ g(x) = ell(x_2) e_1, quad ell(z) = 1/2 min(1,max(-1,z)). $
Write $W_t$ for the compact reported region, $W_0=S$. The support $C(U)$ consists of points at which every open ball intersects $U$ in positive volume. Put $A=C(S)$ and $D(U)=dista(e_0,partial U)$, taking zero for an empty boundary.

#lead[Main result.][Each phase reports $D(C(W_t))$ and its mean axial velocity. A Lipschitz function of all reports specifies the axial accelerations. For any finite number of phases of positive mass, every admissible history gives the same supports and the same velocities almost everywhere at each time.]

#slot[Model limits.][Phases can overlap. Each experiences a spatially uniform acceleration. The pressureless equations have no sound speed. A transported region can deform in shear, but the model has no elastic restoring stress, contact constraint or thermal equation.]

#sc(2,"Exactly which balances are imposed?")

For one phase take a continuous scalar acceleration $b$ and velocity $v_t$ on $W_t$. Let $T_t$ be an extra momentum flux with rows $T_j$, and $d_t$ an unresolved energy density. Suppress $t,x$ inside integrals. Set
$ k(v)=1/2 sum_(j=0)^2 v_j^2, quad L phi=partial_t phi + v dot nabla phi . $
Write $⟨ f ⟩_t = integral_(W_t) f thin d x$, with $⟨ f ⟩_"in"$ the integral on $S$ evaluated at $t=0$, $v=g$. For every $s in [0,1]$ and every $C^1$ space-time test $phi$ require
$ ⟨ phi ⟩_s - ⟨ phi ⟩_"in"
 = integral_0^s ⟨ L phi ⟩_t thin d t, $
$ ⟨ phi v_j ⟩_s - ⟨ phi v_j ⟩_"in"
 = integral_0^s ⟨ v_j L phi + phi b (e_0)_j + T_j dot nabla phi ⟩_t thin d t, $
$ ⟨ k(v) + d ⟩_s - ⟨ k(g) ⟩_"in"
 <= integral_0^s ⟨ b v_0 ⟩_t thin d t + eta. $

#lead[Admissibility.][At each time, $v_j,v_i v_j,T_(i j),d$ are spatially integrable on the region. Almost everywhere there,
$ d>=0, quad abs(T_(1 2)) <= d, quad abs(T_(i j)) <= 2d. $
All right-hand spatial integrals above are time integrable. The scalar $eta$ bounds cumulative energy excess at every terminal time. The coupled problem uses $eta=0$ for each phase.]

The stress restrictions hold, for example, for a covariance matrix with half its trace as $d$. We use only the displayed bounds. No continuity of the velocity, path of a marker, derivative of the front or joint test of position and velocity enters these hypotheses.

#slot[Ordinary solutions.][In the continuous-velocity formulation set $T=d=0$ and $eta=0$. Continuity means continuity on each compact slice. Section 4 recovers the stronger joint test equation of WP 44 in this class.]

#verified("moments_zero","relax","mass_of_kinetic","momentum_of_kinetic")

#sc(3,"A relative energy bound through both corners")

Let $q'=b$, $a'=q$, with both initial values zero. For a profile $h$ put $V_h=q e_0+h(x_2)e_1$ and $E_h (t)=⟨ k(v-V_h)+d ⟩_t$.

#lead[Theorem 1.][For every admissible history and every $s in [0,1]$,
$ E_ell (s) <= 2 eta. $
The comparison uses the acceleration of this history. A change in the force requires a separate stability estimate.]

#proof[For $0<epsilon<=1$ take $f(z)=sqrt(z^2+epsilon^2)$ and
$ h(z)=(f(z+1)-f(z-1))/4 . $
Then $abs(h-ell)<=epsilon$ and $abs(h')<=1/2$ by direct differentiation. Use mass with $(q^2+h^2)/2$ and momentum with tests $q,h$ in rows $0,1$. Subtracting the two momentum identities cancels the work of $b$ and gives
$ E_h (s) <= c+integral_0^s J(t) thin d t, quad
 c=eta+integral_S k(g-V_h (0)) thin d x, $
$ J(t)=⟨ h'(x_2)((h(x_2)-v_1)v_2-T_(1 2)) ⟩_t. $
Twice the absolute mixed product is bounded by the sum of the two squared errors. Hence $abs(J(t))<=1/2 E_h (t)$. The exchange integral is time integrable by the test identities. Put $N=integral_0^1 abs(J(t)) thin d t$. Then $E_h (t)<=c+N$ pointwise, so $N<=(c+N)/2$ and $E_h (s)<=2c$. This argument needs no time measurability of the energy trace.

The initial mismatch costs at most $abs(S) epsilon^2/2$. At a fixed terminal slice, the absolute difference of the relative energy densities is at most $epsilon (1+abs(v_1))$. Its integral tends to zero by the first moment bound. Sending $epsilon$ to zero proves the claim.]

#slot[Consequence.][With no allowance, each nonnegative contribution vanishes almost everywhere. Thus $v=V_ell$, $d=0$ and every row of $T$ vanishes on every slice up to a spatial null set.]

#verified("smooth_layer","relative_budget","absorb","stability","vanishing")

#sc(4,"Recovering the region from mass transport")

Write $H_(t,a)(p)=p+t g(p)+a e_0$, $H_t=H_(t,a(t))$ and $V_t=g+q(t)e_0$. Each map $H_t$ preserves volume and has inverse $x arrow.r x-t g(x)-a(t)e_0$, since the third coordinate is unchanged.

#lead[Theorem 2.][For $eta=0$ the mass support is $C(W_t)=H_t (A)$ at every time. Replacing the velocity by $V$ gives the kinetic equation of WP 44. In the ordinary continuous-velocity class the two formulations are equivalent, and the global energy inequality is an equality.]

#proof[Theorem 1 permits replacing $v$ in the mass integral on each time slice. To identify the terminal support at $s$, work in each of the three open slabs separated by $x_2=plus.minus 1$. Choose a smooth global extension $h$ of the formula for $ell$ within that slab. For a smooth terminal test $psi$ vanishing outside the slab, test mass with
$ phi(t,x)=psi(x+(s-t) h(x_2)e_1+(a(s)-a(t))e_0). $
Its derivative along $V$ vanishes, including outside the slab, where the test stays zero along the motion. The terminal integral therefore agrees with that over $H_s (S)$.

Smooth tests supported near a point of one support missing from the other would separate the integrals. The two cutting planes have zero volume. Taking the closed supports of the agreeing measures recovers the entire sets, including both cuts. This proves the asserted transport.

WP 44 classifies kinetic histories by exactly this support relation and equality of the velocity on it. Two continuous velocities equal almost everywhere coincide on the support. Conversely, testing the kinetic equation with a space-time factor times $1,u_j,k(u)$ yields the balances, including exact kinetic work.]

#slot[Why the support matters.][The isolated-point family in WP 44 also satisfies the ordinary balances. A force that reads the raw frontier can still make physically different histories from the same initial box.]

#verified("transport_support","canonical","kinetic_iff","energy_equality","raw_family")

#sc(5,"Coupling an arbitrary finite set of phases")

Let $i$ range over a finite set. Put $m_i=abs(S_i)>0$, $A_i=C(S_i)$ and define the two signals
$ w_i (t) = (D(C(W_(i,t))), m_i^(-1) integral_(W_(i,t)) v_(i,0) thin d x). $
Here $v_(i,0)$ is the axial velocity of phase $i$. Choose any controller $F(t,w)$ continuous in time for fixed $w$, globally $K$-Lipschitz in $w$ uniformly on the time interval. Use the maximum norm across signals and phases. Impose $b_i (t)=F_i (t,w(t))$ along with Section 2 for each phase.

#lead[Theorem 3.][There exists a coupled history. All such histories give identical measurements, accelerations and supports at every time. Velocities agree almost everywhere in the material on each slice. All extra stresses and unresolved energies vanish in the same sense.]

#proof[For any history take the two primitives per phase. Testing mass by one gives $abs(W_(i,t))=m_i$. By Theorems 1 and 2, $v_(i,0)=q_i$ almost everywhere, so with $z_i=(a_i,q_i)$ the measurements are
$ M_i (t,z)=(D(H_(t,a_i)(A_i)),q_i). $
Every solution therefore determines a trajectory from $z(0)=0$ for
$ a_i'=q_i, quad q_i'=F_i (t,M(t,z)). $
The distance to the frontier changes by at most the translation difference, by pairing points with the same initial label in both directions. The shear is bounded, so this measurement is continuous in time. Thus $M$ is nonexpansive in $z$ and the right-hand side is $max(1,K)$-Lipschitz.

Finite-interval ODE theory gives a unique trajectory. Extend the acceleration continuously outside the time interval and integrate twice to obtain global smoothness of order one for the primitive tests. Move each $S_i$ by $H_(t,a_i)$ with velocity $g+q_i e_0$. WP 44 supplies the kinetic equation, hence all balances. The measured signals recover $M$, closing the law. Uniqueness now follows by reduction and equality of the restricted volume measures.]

#verified("measured","phases","reduce_system","interacting_exists","wellposed")

#sc(6,"Separating external work from drag")

For symmetric nonnegative coefficients $kappa_(i j)$ use the observed distance $D_i$ as an external acceleration, and linear exchange of axial momentum. Write $q_i$ for the second signal.
$ f_i=sum_j kappa_(i j)(q_j-q_i), quad b_i=D_i+f_i/m_i . $
The triangle inequality gives a valid controller constant
$ K=max_i (1 + 2/m_i sum_j kappa_(i j)) $
for nonempty phase sets. Symmetry is unnecessary for existence. It enters when interpreting exchange as internal work.

#lead[Theorem 4.][Let $cal(K)(s)=sum_i integral_(W_(i,s)) k(v_i) thin d x$, with initial value computed using $g$. For the coupled histories of Theorem 3,
$ cal(K)(s)-cal(K)(0)+integral_0^s cal(H)(q) thin d t =
  integral_0^s sum_i m_i q_i D_i thin d t, $
where $cal(H)(q)=1/2 sum_(i,j) kappa_(i j)(q_j-q_i)^2 >=0$.]

#proof[Reversing each pair shows $sum_i f_i=0$. Pairing the work terms gives
$ 2 sum_i q_i f_i = -sum_(i,j) kappa_(i j)(q_j-q_i)^2. $
The kinetic equation of the recovered field gives equality in each phase energy balance. Substitute the measured mean in the spatial work integral to get $m_i q_i b_i$. Integrate the pairing identity and sum the balances. The measurements are continuous by the trajectory representation.]

#slot[What a numerical report can certify.][If $abs(q_i-hat(q)_i)<=r$ for each phase, the relative speed error is at most $2r$. Factoring the difference of squares yields
$ abs(cal(H)(q)-cal(H)(hat(q))) <= 2r sum_(i,j) kappa_(i j)(abs(hat(q)_j-hat(q)_i)+r). $
This is the rate of loss to drag. A thermal model would also have to specify which phases receive the energy.]

#verified("drag_controller","drag_momentum","drag_work","energy_ledger","dragHeat_error")

#sc(7,"From measurements to all of space")

Take a two-sided radius-$rho$ cover $P_i$ of $partial A_i$. Every point in either set has a partner in the other at distance at most $rho$. Compute the distance signal using the transported cloud. Assume that a continuous reconstruction $y=(hat(a),hat(q))$ starts within $delta$ of zero and has a right derivative on $[0,1)$ within $epsilon$ of this sampled right-hand side.

#lead[Theorem 5.][Set $L=max(1,K)$ and $B(d,l,r,t)=d e^(l t)+frac(r (e^(l t)-1),l)$ for $l>0$. All shift and speed errors are at most
$ R=B(delta,L,epsilon+3 K rho/2,t). $
A separate valid radius for each phase may replace $R$ below.]

#proof[At fixed shift $H$ is $3/2$-Lipschitz. Moving the cover therefore changes the input by at most $3 rho/2$. Apply the controller bound and Grönwall's inequality to the reconstructed path.]

Suppress the phase index. Put $Y=H_(t,hat(a))$, $U=Y(A)$, $V=g+hat(q)e_0$. Every material point and velocity on the recovered support are accurate within $R$ using the canonical velocity. The frontier lies within Hausdorff distance $R$ of $partial U$ and $R+3 rho/2$ of $Y(P)$. Membership in $C(W_t)$ and in $U$ can differ only in the closed band $B_R$ of width $R$ around $partial U$.

#slot[All-space estimate.][Using zero extensions, with $norm(·)_infinity$ the component maximum norm,
$ integral_(RR^3) norm(1_(W_t) v-1_U V)_infinity^2 thin d x
 <= m R^2+(1/2+abs(hat(q))+R)^2 abs(B_R). $
On the overlap use the velocity error. On the symmetric difference either speed is bounded by the second coefficient before squaring. The reported region agrees almost everywhere with its support. A cloud of $n$ points gives
$ abs(B_R) <= n (2R+3rho)^3 $
by covering the band with maximum-norm balls about the transported points. The initial support is still required to define $U$ and decide membership.]

#verified("feedback_certificate","all_space","cube_cover","finite_loss")

#sc(8,"An exponent independent of drag strength")

The general bound contains the controller constant. In a tightly coupled system that constant can be large. With symmetric nonnegative drag we instead measure the squared state error with the phase masses.

#lead[Theorem 6.][Let $a_i^star=a_i-hat(a)_i$, $Q_i=q_i-hat(q)_i$, $M=sum_i m_i$, and
$ E=sum_i m_i ((a_i^star)^2+Q_i^2), quad r=epsilon+3rho/2. $
Under the hypotheses of Section 7 applied to the drag law,
$ E(t)<=B(E(0),3,2 M r^2,t), quad
 R_i=sqrt(B(E(0),3,2 M r^2,t)/m_i). $
Each $R_i$ is valid in Section 7. The maximum over phases is valid in the dissipation estimate of Section 6.]

#proof[At the computed state the cloud changes only the distance input. Speed differences and hence all drag forces are unchanged, giving residual at most $r$ for the exact right-hand side. Write $b_i^star$ for the difference of exact geometric accelerations at the true and numerical shifts. It satisfies $abs(b_i^star)<=abs(a_i^star)$.

In the right derivative of $E$, the difference of internal forces contributes $-2 cal(H)(Q)<=0$. For the other terms, dropping the phase index and writing $a=a_i^star$, $q=Q_i$, $b=b_i^star$, the signed defects $c,d$ satisfy $abs(c),abs(d)<=r$. Completing squares gives
$ 2a(q+c)+2q(b+d)<=3(a^2+q^2)+2r^2. $
After summing with weights $m_i$, Grönwall gives the claim. Each squared coordinate error is at most $E/m_i$.]

#slot[Limit of the estimate.][The exponent 3 applies to the weighted squared state discrepancy. The measured defect must include drag. Both this defect and the error in dissipated power may depend on the coefficients. No time step, solver speed or floating-point guarantee follows.]

#verified("drag_residual","weighted_rate","weighted_error","drag_certificate")

#sc(9,"Relation to earlier work and verification")

Weak solutions with nonlocal interactions depend sensitively on the solution class #refs(1). Pressureless Euler systems with concentration and oscillation measures have been studied for Poisson attraction, repulsion and alignment #refs(2,3). In particular, Gwiazda and collaborators address weak-strong stability and uniqueness using generalized Young measures #refs(3).

Here the extra stress and energy are integrable densities, with explicit component bounds. The occupied mass has density one on a compact set. We exploit a fixed initial shear, unit time window and spatially uniform acceleration to remove the joint test assumption of WP 44. The same cutoff that creates the two nonsmooth layers also gives a uniform bound on the stretching term. We make no priority claim for relative energy, weak-strong uniqueness or drag dissipation.

#slot[What remains outside the model.][An elastic shell coupled to compressible fluid and heat conduction has different equations and admissibility conditions #refs(4). Here the phase supports move by homeomorphisms. These results do not cover topology change, shocks, arbitrary Mach numbers, temperature recovery, or the identification of five simultaneous heat sources.]

== Reproduction

The 106 named results in #mono[examples/euler.lean] use the audited sources for WP 43 and WP 44. In #mono[research/], run #mono[python3 -B verify_example.py euler]. The clean build uses Lean 4.19.0 with trust level zero. The dependency audit and kernel replay agree on 12 modules and 666 theorems, including generated declarations. There are 394 named results in the closure. The only axiom dependencies are propositional extensionality, classical choice and quotient soundness. See #mono[records/euler/] for the index and receipt.

== References

#tight[
#set text(size:10.4pt)
#set par(leading:5pt,spacing:6pt)
#ref(1)[J. A. Carrillo, E. Feireisl, P. Gwiazda and A. Świerczewska-Gwiazda. #link("https://arxiv.org/abs/1512.03116")[Weak solutions for Euler systems with non-local interactions]. arXiv 1512.03116.]
#ref(2)[J. A. Carrillo, T. Dębiec, P. Gwiazda and A. Świerczewska-Gwiazda. #link("https://arxiv.org/abs/2109.07536")[Dissipative measure-valued solutions to the Euler-Poisson equation]. arXiv 2109.07536.]
#ref(3)[P. Gwiazda, D. N. Reynolds, A. Świerczewska-Gwiazda and J. Woźnicki. #link("https://arxiv.org/abs/2611.34227")[Weak-strong stability and uniqueness of measure-valued solutions to (nonlocal) pressureless Euler-type systems]. arXiv 2611.34227.]
#ref(4)[D. Breit and S. Schwarzacher. #link("https://arxiv.org/abs/2101.00824")[Navier-Stokes-Fourier fluids interacting with elastic shells]. arXiv 2101.00824.]
]
