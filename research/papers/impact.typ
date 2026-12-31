#import "style.typ": *
#show: paper.with(
  id: "WP 25",
  title: "Recovering five heat sources and three errors in a gas–liquid–solid impact",
  short: "Two reflections and a one-sided heat measurement",
  date: "30 December 2026",
)
#set text(size:12.1pt)
#set par(leading:8.7pt,spacing:10.8pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let sc(n,title)=linebreak-section(str(n),title)
#label[Abstract] \
How much of an apparent heat gain came from shock compression, relative motion, fluid viscosity, solid damping or interfacial slip? We construct a finite liquid layer between a shocked gas and a deforming plate. We prove in Lean a measured thermal balance, with all five irreversible terms positive, for every combination of compression, matching and release at the two reflections. An endpoint projection and a stopped drag integrator add three signed errors. Two exterior flux samples and the total reading leave exactly one ambiguity in the eight entries. A single one-sided seam sample removes it. We give sharp deterministic error bounds and show how the conclusions change when the gas law is unknown.

= 1#h(.65em)A measurement that separates two losses

Measure the outward thermal current of one liquid constituent at the wall. In the two experiments below the wall records agree at every time before impact. A probe at the internal slip plane immediately distinguishes the experiments.

#{
  set text(size:9.7pt)
  let X(u) = 43pt+376pt*u
  let Y(v) = 135pt-142pt*v
  box(width:100%,height:171pt)[
    #place(top+left,dx:4pt,head[Density-normalized current toward the outer wall])
    #for v in (0,.2,.4,.6,.8) {
      place(top+left,dx:13pt,dy:Y(v)-5pt,text(fill:grey,str(v)))
      place(top+left,line(start:(X(0),Y(v)),end:(X(1),Y(v)),stroke:.45pt+rule))
    }
    #for u in (0,.25,.5,.75,1) {
      place(top+left,line(start:(X(u),Y(.8)),end:(X(u),Y(0)),stroke:.45pt+rule))
      place(top+left,dx:X(u)-4pt,dy:139pt,text(fill:grey,str(u)))
    }
    #for (s,c) in ((.1,teal),(.4,rust)) {
      place(top+left,line(start:(X(0),Y(s)),end:(X(1),Y(.7)),stroke:1.65pt+c))
      place(top+left,dx:X(0)-3pt,dy:Y(s)-3pt,circle(radius:3pt,fill:c))
    }
    #place(top+left,dx:X(1)-3pt,dy:Y(.7)-3pt,circle(radius:3pt,fill:ink))
    #place(top+left,dx:279pt,dy:19pt,text(fill:grey)[Same wall flux, 0.70])
    #place(top+left,dx:49pt,dy:59pt,text(fill:rust,weight:"bold")[B · slip rate 0.40])
    #place(top+left,dx:85pt,dy:115pt,text(fill:teal,weight:"bold")[A · slip rate 0.10])
    #place(top+left,dx:153pt,dy:155pt,text(fill:grey)[Distance from the seam to the wall])
  ]
}
#caption[Figure 1.][Entry profiles at a fixed axial station. Squared drift is 0.20 in both cases. The viscous rates are 0.40 in A and 0.10 in B. Swapping them against the slip rates preserves the sum. Sections 11–12 prove the full ambiguity and the inverse for a fixed mechanical experiment.]

#lead[Scope.][The laboratory Mach number at a prescribed incident crossing can be any $M >= 0$. The upstream Mach number relative to the shock is independently $N>1$. The three-dimensional solutions have planar axial fronts, tangential shear and zero velocity normal to the slip plane. The result concerns this family and a specified numerical measurement.]

#sc(2,"Currents and work in the two strips")

Use nondimensional coordinates $(t,x,y,z)$. On an axial interval $[x_-,x_+]$, take two strips $-1<=y<=0$ and $0<=y<=1$, each of unit extent in $z$. Each contains two superposed constituents indexed by $i=plus.minus 1$. The two may have different velocities. In the gas and solid they are identical copies. We sum both constituents on both strips. Thus an axial front of constant strength contributes four times its rate per unit area and time.

== Local field equations

For each constituent write $rho$, $v$, $p$, $e$, $theta$, $q$ for density, velocity, physical pressure, specific thermal energy, temperature and heat flux. Let $F$ be a transported matrix, $W(F)$ the elastic energy per mass and $P_F$ its gradient. With $G=nabla v$, $D_v=(G+G^T)/2$ and nonnegative viscosities $mu,zeta$, use
$ sigma=-p I+rho P_F F^T + 2 mu D_v+zeta "tr"(G) I. $
Write $cal(D)$ for space–time divergence. Suppressing the constituent index, set
$ m=(rho,rho v), quad U=m e+(0,q), quad J_j=m v_j-(0,sigma_(j ast)), $
$ E=U + m (W+abs(v)^2/2) - (0,sigma^T v). $
In a smooth region the equations are
$ cal(D)m=0, quad cal(D)J_j=-f_j, quad cal(D)E=s,
  quad rho(partial_t+v dot nabla)F=rho G F. $
For constituent indices $i,l$ set $(L a)_i=sum_l k_(i l)(a_i-a_l)$, with symmetric, nonnegative drag coefficients. We take $f_i=(L v)_i$ and $s_i=-(L abs(v)^2)_i/2$ in constituent notation. Direct thermal exchange is zero here. These exchanges sum to zero across the two constituents.

#lead[Lemma 1. Bulk caloric balance.][On each differentiable piece,
$ cal(D) U_i=-p_i "tr" G_i+2 mu_i D_(v_i):D_(v_i)
  +zeta_i ("tr" G_i)^2 + 1/2 sum_l k_(i l) abs(v_i-v_l)^2. $]

#proof[Write $E=U+m(W-abs(v)^2/2)+sum_j v_j J_j$. Apply the product rule, continuity and matrix transport. Elastic power cancels by $P_F:(G F)=(P_F F^T):G$. The remaining exchange is $s_i+v_i dot f_i$. Expanding the square gives the last term.]

#mini[The gas and liquid have $W=0$. Matrix transport for a fluid is auxiliary. The solid has an explicit material motion and the additional conservative equations of Section 6.]

#tbl((1.1fr,1.85fr,1.8fr),
 [Region], [Motion shared by the pair], [Source of a thermal rise],
 [Gas], [Axial flow and advected shear], [Compression fronts],
 [Liquid], [Axial flow, shear and slip], [Fronts, drag, viscosity and slip],
 [Plate], [Finite strain and shear], [Damping and reversible work],
)
#caption[Table 1.][The liquid constituents also drift in opposite directions. A positive irreversible source can be balanced by outward heat transport without raising the temperature at a material point.]

#sc(3,"A compression with independently set shear")

Each fluid uses a stiffened gas with $gamma>1$, pressure offset $pi>=0$, heat capacity $c_v>0$ and reference energy $e_0$. For a state with $rho>0$ and $P=p+pi>0$,
$ rho e=P/(gamma-1)+pi+rho e_0, quad
 theta=P/((gamma-1)rho c_v), quad c=sqrt(gamma P/rho). $
In a liquid strip $c_v$ can depend on a transported transverse label. For a pressure rise $d>0$ define
$ A=gamma P, quad B=(gamma+1)/2, quad K=A+B d, quad Z=sqrt(rho K), $
$ r=K/(K-d), quad u=d/Z, quad s=Z/rho. $
A shock entering axially stationary fluid has speed $s$, downstream density $rho r$, pressure $p+d$ and axial velocity $u$. Indeed $r(s-u)=s$, $Z u=d$ and $s d=u K$ give mass, momentum and energy matching. The two tangential traces coincide. One has $c<s$ and $s-u<c_"down"$.

== What counts as irreversible shock heat?

Isentropically compress the upstream state to the downstream density. Its effective pressure there is $P r^gamma$. The downstream thermal excess times the mass flux is
$ Q(d)=s (P+d-P r^gamma)/(r(gamma-1)), quad
 I(d)=(p+d/2)u, quad C(d)=I(d)-Q(d). $
Here $I$ is the full thermal input across the front and $C$ its reversible share. This choice extends the subtraction used for ideal gases [1]. The jump $log((P+d)/P)-gamma log r$ is strictly positive by the compressive jump inequality, so $Q>0$. All three rates vanish at $d=0$.

#lead[Lemma 2. Independent controls.][For $M>=0$, $N>1$, $epsilon>0$, $Omega in RR$ and any $t_*<0$, one can set $s/c=N$ and obtain incident Mach $M$ and signed curl $Omega$ at $x=s t_*$. Upstream Mach differs from $M$ by less than $epsilon$ everywhere. The downstream curl at the crossing is $r Omega$.]

#proof[Choose $d=A(N^2-1)/B$, $b=s t_*$, $delta=c epsilon$, $a=Omega(x-b)/delta$. Use upstream velocity $(0,0,f(x))$ with $f(x)=c M-delta a/(1+a^2)$. Then $abs(f-c M)<=delta/2$ and $-f'(b)=Omega$. Behind the shock use $(u,0,f(r(x-u t)))$. Transport follows by differentiation and the traces agree by the mass identity. Differentiating the compressed label multiplies the curl by $r$.]

#slot[Check at a strong jump.][Set $p=rho/2=1$, $gamma=2$, $pi=0$ and $N=2$. Then $c=1$, $d=4$, $K=8$, $Z=4$, $r=2$, $s=2$ and $u=1$. The thermal input $I=3$ splits into $C=2$ and $Q=1$. At $M=0$ and $Omega=2$, the incident velocity at the target point is zero while the shocked curl is 4.]

#mini[This construction prescribes a shear profile. Linear interaction with a random vortical field [2] concerns additional degrees of freedom, including disturbances of the shock.]

#sc(4,"Two pressure solves and the return time")

Initially the gas–liquid contact is at $x=0$ and the liquid–plate contact at $x=D>0$. The common base pressure is $p_0>=0$. The gas shock arrives at zero time. Each encounter uses the following scalar construction. The receiving load has
$ Z_L (x)=sqrt(C_L+B_L x), quad v_L (x)=x/Z_L (x), quad C_L>0, quad B_L>=0. $
Here $x$ denotes a trial pressure rise. For liquid take $(C_L,B_L)=(rho A,rho B)$ in its initial state. For the plate use $((rho_s c_s)^2,0)$, with reference density $rho_s$ and longitudinal speed $c_s$. In the compressed incident state, indicated by a bar, use the reflected wave curve
$ psi(h)=cases(
  h/sqrt(bar(rho)(bar(A)+B h)) & h>=0,
  (2 bar(c))/(gamma-1) ((1+h/bar(P))^((gamma-1)/(2 gamma))-1) & -bar(P)<h<0.
) $

#lead[Theorem 1. Interface solve.][For incident $(d,u,Z)$, the residual $R(x)=psi(x-d)+v_L (x)-u$ has exactly one nonnegative zero $x_*$ and it is positive. The reflected wave is a compression, absent, or a release according as $Z_L (d)-Z$ is positive, zero, or negative.]

#proof[Both branches of $psi$ increase and meet at zero. Also $v_L$ increases strictly. At zero $R<0$, while $R(H)>=0$ for $H=max(d,B_L u^2+sqrt(C_L)u)$ by squaring the load inequality. Evaluate $R(d)=d(1/Z_L (d)-1/Z)$ to classify the wave. For $x>=0$ the load secant between $x$ and $x_*$ is at least $1/(2 Z_L (max(x,H)))$. Thus
$ abs(x-x_*) <= 2 Z_L (max(x,H)) abs(R(x)). $
For a fluid receiver evaluate the increasing $Q$ at the clipped bracket endpoints. Half their heat difference bounds the error of their heat midpoint.]

== Composing the two encounters

The first zero becomes the liquid shock rise $d_l$, giving $u_l,s_l,Z_l$. Use it as the incident wave in the second solve. Its zero $d_s$ sets the plate velocity $v_s=d_s/(rho_s c_s)$. Require $v_s<c_s$, equivalently a positive second residual at $rho_s c_s^2$. With $a=D/s_l$ and $b_l=u_l-s_"post"(max(0,d_s-d_l))$, the leading return edge meets the first contact at
$ t_b=a+(D-u_l a)/(u_l-b_l)>a. $
Here $s_"post"$ uses the compressed liquid. Observe from $t_0<0$ to $a<t_1<=t_b$. If $d_s=d_l$, the second reflection is absent and $t_1$ may exceed $t_b$. Choose the axial box to contain the incident, reflected and transmitted waves throughout.

#slot[Range of experiments.][Fix both fluid laws at the given base pressure. The initial liquid density can set $Z_l (d)/Z$ to any positive value. Independently prescribe $rho_s c_s/Z_l (d_l)>0$ and solve for $v_s$. Choosing $c_s=v_s+"gap"$ for any positive gap gives a positive $rho_s$ with the specified impedance. This realizes all nine pairs of branches without assuming an admissible plate for arbitrary fixed material inputs.]

#sc(5,"A liquid film and a finite strain plate")

Let $b=plus.minus 1$ denote the strip, so $r_y=b y in [0,1]$. Let $t_d<=t_0$. All six parameters $alpha,V,W_0,nu,lambda,eta$ below are positive. In the liquid use
$ w(t)=W_0 exp(t_d-t), quad v_i=(u,0,alpha y+b V+i w(t)), quad k_(+ -)=rho/2. $
The axial component $u$ is supplied by the waves. The specific rates of liquid viscosity and slip are $f=nu alpha^2$ and $l=nu alpha V$. On a plateau take $mu=rho nu$, $zeta=0$ and
$ q=(0,rho ((f+w^2)y+b l),0). $
Each constituent loses relative speed at rate $w$. Its drag heating is $rho w^2$. The transverse divergence of $q$ removes exactly $rho(f+w^2)$. At $y=0$, the tangential velocity difference $2V$ times the common traction $rho nu alpha$ is the heat flux jump $2 rho l$. The slip coefficient there is $rho nu alpha/(2V)$.

== Temperature and the expansion fan

Take $g(y)=3-r_y-y^2/2$. Divide the nominal heat capacity by $g$ and multiply the nominal temperature $theta_0$ by $g$. The product is unchanged. On plateaux $q=-kappa nabla theta$ with
$ kappa=rho ((f+w^2)r_y+l)/(theta_0(1+r_y))>0. $
In a liquid release the designated viscosity is zero at positive dilation. Keep the same velocity profile and drag, set $q_y=rho w^2 y$ and retain zero axial flux. Only transverse conduction acts there, since the fan has an axial temperature gradient. The shear and slip contributions cease within the fan. This constitutive choice is essential to the exact solution.

== Elastic energy and motion

Write $J=1-v/c_s$ for $v=0$ ahead of the plate wave and $v=v_s$ behind. The current density is $rho_s/J$, the velocity $(v,0,lambda y)$ and
$ F=mat(J,0,0;0,1,0;0,lambda(t-t_d),1), quad
 W(F)=c_s^2/2(det F-1)^2+c_s^2/4 norm(G_*)^2, $
where $G_*$ is $F^T F-I$ with the axial diagonal entry set to zero. The normal stress is $-(p_0+rho_s c_s v)$, independent of the transverse strain. Use $mu=eta rho$, $zeta=0$, $q=0$, base energy $e_s>0$ and
$ theta_s=e_s+eta lambda^2(t-t_d), quad e=theta_s+p_0(1-J)/rho_s. $
The longitudinal wave carries reversible thermal work $p_0 v_s$. Its axial kinetic and elastic increments are each $v_s^2/2$ per mass. Dissipation in the solid is entirely from shear in this model.

#slot[Material map.][For reference coordinates $(X,Y,Z)$ with $X>=D$, set $y=Y$, $z=Z+lambda(t-t_d)Y$. The axial position is $X$ ahead of the wave and $D+v_s (t-a)+J(X-D)$ behind. These expressions coincide on $X=D+c_s (t-a)$. This yields the stated $F$ and $v$ away from the wave and $rho det F=rho_s$ on both sides.]

#sc(6,"Weak equations through both encounters")

Let $phi_b$ be $C^1$ tests on the two charts, equal at the seam. Write $⟨ A,d phi ⟩$ for the sum over both strips and constituents of the space–time integral of $A dot nabla_(t,x,y,z) phi_b$. A time section $U_phi (t)$ integrates $phi_b rho e$. Let $Phi_phi$ integrate $phi_b$ times outward spatial thermal flux over all exterior faces. Let $C_phi$ integrate reversible compression in the bulk and across the fronts.

#lead[Theorem 2. One field for all balances.][Under Sections 3–5, tests vanishing on exterior faces and at both time sections satisfy
$ ⟨ m,d phi ⟩ = ⟨ J_j,d phi ⟩ = ⟨ E,d phi ⟩ = 0. $
For every joined test, including ones with nonzero exterior values,
$ ⟨ U,d phi ⟩ + C_phi + sum_(k=0)^4 H_(k,phi)
   = U_phi (t_1)-U_phi (t_0)+Phi_phi. $
The five measures represent shock heating, drag, liquid viscosity, solid damping and slip, in that order. Each acts nonnegatively on nonnegative tests.]

#proof[Partition time at $0$ and $a$. Between successive waves integrate the differentiated currents of Lemma 1. On an axial cut with speed $s$ the trace is $A_x-s A_t$. The jump relations cancel conservative traces and leave the prescribed thermal work and heat. At material contacts the common normal velocity and normal traction give common power. The paired lateral traces add the slip power of Section 5.

In a left release, use similarity coordinate $xi=(x-x_e)/(t-t_e)$ from its emission event. With head speed $h=u-bar(c)$ set
$ c(xi)=bar(c)-(gamma-1)/(gamma+1)(xi-h), quad v_x=xi+c(xi), quad
 rho=bar(rho)(c(xi)/bar(c))^(2/(gamma-1)). $
Pressure is isentropic. Gas shear uses the advected label $-(t-t_e)rho c(xi)/bar(rho)$ relative to the incident compressed profile. Traces match at the fan edges in the axial currents. Its width cancels the inverse time factor in dilation. The bounded time section at a shrinking tip has vanishing integral. Joining the time sections now gives the formula.]

#slot[Entropy.][For the fluid use $s_e=c_v (log P-gamma log rho)$ and for the plate $s_e=log theta_s$. The current $m s_e+(0,q/theta)$ has six nonnegative production terms. Besides shock entropy gain and the drag, viscous and slip powers divided by temperature there is $-q dot nabla theta/theta^2$. A single joined nonnegative interior test gives strictly positive values for all six productions and all five heating terms.]

#slot[Solid constraint.][For a material column $A$ define $B=rho F_(dot A)$. In the solid the conservative equations are $nabla dot B=0$ and
$ partial_t B_i+sum_j partial_j (B_i v_j-v_i B_j)=0. $
The plate wave contributes no defect. Extend the solid quantities by zero through the liquid wall with normal into the solid. Their distributional sources there are $rho_s delta_(A x)$ and $-v_i rho_s delta_(A x)$ per unit area and time, respectively. The latter sign follows by subtracting the wall speed times $B_i$ from the spatial flux. Omitting these terms would impose an incorrect global constraint.]

#sc(7,"An explicit thermal balance with boundary flux")

Write $T=t_1-t_0$, $tau=t_1-a$, $m_l=rho_l D$, $m_s=rho_s (x_+-D)$ and $w_0=w(t_0)$. For a liquid release set $Lambda=bar(rho)_l bar(c)_l-rho_* c_*$ using the states at the head and tail. Otherwise set $Lambda=0$. Define
$ cal(A)=m_l T-Lambda tau^2/2, quad K_0=2m_l w_0^2. $
Put $Q_g,Q_l$ for the incident gas and transmitted liquid shock rates. Write $Q'_g,Q'_l$ for the rates evaluated in the corresponding compressed states at the positive parts of the reflected rises. Thus a fan or a missing wave gives zero.

#lead[Theorem 3. Five positive contributions.][For the constant test write $Delta U=U(t_1)-U(t_0)$. The exact identity is
$ Delta U+Phi-C=H_0+H_1+H_2+H_3+H_4, $
$ H_0=4(-t_0 Q_g+t_1 Q'_g+a Q_l+tau Q'_l), quad H_1=K_0(1-exp(-2 T)), $
$ H_2=4 cal(A) f, quad H_3=4 m_s T eta lambda^2, quad H_4=4 cal(A) l. $
Every entry on the right is strictly positive.]

#proof[Integrate Section 6 with $phi=1$. The front durations give $H_0$. Each constituent conserves the mass of each material and transports liquid heat capacity with that mass. Integrating $4 m_l w^2$ in time gives $H_1$. For a release the mass in the fan at time $t>a$ is $Lambda(t-a)$ by integration of its similarity profile. Its removal from the viscous and slip integrals gives $cal(A)>m_l T/2$ by the return time restriction. The full solid mass contributes through the entire window.]

== Separate evaluations of flux and work

With $bar(U)_g$ the thermal energy per volume of compressed incident gas,
$ Phi=-4 T u_g bar(U)_g + H_1+H_2+H_4. $
The first term is inflow. The others come from the outer walls. The two $z$ faces cancel for a constant test. For each reflection set $I'$ equal to the full input of Section 3 for a compression, zero for a match, and $-2/(gamma+1) integral_h^("tail") p(xi) dif xi$ for a release. Then
$ C=4(-t_0 I_g+t_1 I'_g+a I_l+tau (I'_l+p_0 v_s))-H_0. $
Here $p(xi)$ includes subtraction of the stiffening offset. These formulas evaluate actual boundary and work integrals independently of endpoint storage. Closure alone would allow adding the same arbitrary constant to $Phi$ and $C$.

#slot[Checking the endpoint integrals.][On each constant axial plateau multiply $rho e$ by its length. In a release, integrate the similarity profile per unit time since emission. With $h_1,h_2$ the head and tail speeds and $P_1,P_2$ the corresponding effective pressures, its contribution per strip and constituent is
$ ((P_1 c_1-P_2 c_2)(gamma+1))/((3 gamma-1)(gamma-1))+
   pi (h_2-h_1)+ e_0(rho_1 c_1-rho_2 c_2). $
The last two terms follow from the volume and mass of the fan. For the plate a shift $Delta e_s$ in the baseline adds $4 m_s Delta e_s$ to both sections. Thus the actual thermal increment is independent of this baseline.]

#sc(8,"Apparent heating under spatial projection")

For each strip and constituent, remove stored elastic energy before projecting. In a cell $B$ of mass $m>0$ define $bar(v)=integral_B rho v / m$ with the integral understood over the cell. Subtracting only the mean kinetic energy from thermal plus kinetic energy raises the inferred thermal value by
$ cal(E)_B=1/2 integral_B rho abs(v-bar(v))^2 dif V. $
Zero-mass cells contribute zero. The identity follows by expanding the square. Thus unresolved motion can increase inferred thermal storage even for exact fields.

#lead[Theorem 4. Signed change and local asymptotics.][Use the same finite measurable partition at both endpoints and keep $Phi,C$ exact. The excess in the total reading is final minus initial summed variance. If $x_-<s_g t_0<b_g t_1$ and $D+c_s tau<x_+$, fixed partitions giving either sign exist for the same solution. Here $b_g$ is the reflected gas head speed, using $u_g-bar(c)_g$ at matching. A sequence of shrinking finite partitions recovers the total.]

#proof[Around the initial gas shock, leave one cut cell whose final state has constant axial velocity and smooth shear. Around the final plate wave the reverse construction starts from a smooth state. A cut contributes a positive term linear in width, dominating the smooth variance. Refine the complementary region until its contribution is smaller. For shrinking cells one can bound the variance by comparison with the velocity at a representative point. Away from finitely many surfaces, continuity and dominated convergence give recovery.]

== A local vorticity signature

At an incident time strictly between $t_0$ and 0 take a cell of transverse area $A_c$ with downstream and upstream lengths $L h,R h$. Write $rho,r,u$ as in Section 3, $Omega$ for the upstream curl there and $S=r L+R>0$. For one constituent in one strip,
$ cal(E)_B = A_c rho/2 (r L R)/S u^2 h +
    (A_c rho Omega^2 S^3)/24 h^3 + cal(O)(h^4). $
Indeed the transported coordinate turns the tangential variance into an ordinary variance over length $S h$. If the squared derivative of the incident profile is Lipschitz with constant $K_f$ on the material interval, the remainder is bounded by $A_c rho K_f S^4 h^4/24$. For nonzero curl, equal one-sided widths and positive area the downstream to upstream ratio tends to $r^3$.

#mini[Maximizing the normal term for $L+R=1$ gives $d^2/(2(sqrt(K)+sqrt(K-d))^2)$ per unit volume. It scales as $d^2/(8 A)$ for weak shocks. The thermal value $Q/s$ scales as $(gamma+1)d^3/(12 A^2)$. A band width $o(d)$ makes this worst normal excess negligible relative to the shock heat from sweeping a unit length.]

#sc(9,"A stopped measurement with three signed errors")

We next specify precisely which information is discarded. Keep all transverse second moments, the smooth bulk, the exterior terms and the work. Average only axial momentum in one cell around the incident front at $t_0$ and one around the final plate wave at $t_1$. For the drag calculation use the iteration below. To use $W_0$ directly for $w_0$ in the scalar implementation, set $t_d=t_0$.

== Two mixed cells

For densities $a,b>0$, velocity difference $v$, width $H>=0$ and fraction $p in [0,1]$ put $m=a H p$, $n=b H(1-p)$. The four copies of the unresolved axial kinetic energy sum to
$ B(p)=2 (m n)/(m+n) v^2, quad B_"max"=2 H (a b)/(sqrt(a)+sqrt(b))^2 v^2. $
Take $B=0$ at zero width. Use subscripts $0,1$ for the following data. The width may be any nonnegative number at most the value in the last column.

#tbl((.9fr,1fr,.85fr,.75fr,2.55fr),
 [Band],[$a$],[$b$],[$v$],[Available width],
 [Entry],[$rho_g r_g$],[$rho_g$],[$u_g$],[$min(s_g t_0-x_-,-s_g t_0)$],
 [Exit],[$rho_s J^(-1)$],[$rho_s$],[$v_s$],[$min((c_s-v_s)tau,x_+-D-c_s tau)$],
)
#caption[Table 2.][Here $J=1-v_s/c_s$. Dividing both available widths by a common integer $n_x>=1$ gives the resolution rule of the scalar evaluator.]

== The stopped backward Euler path

Take $n>=1$ equal steps of size $h=T/n$ for $w'=-w$. One backward Euler step gives $w/(1+h)$. Starting at the old velocity, leave the fraction $h/(1+h)$ of this correction undone. Thus the stopped update is $beta w$ with
$ beta=(1+h^2/(1+h))/(1+h), quad (1+h)beta w-w=h^2/(1+h) w. $
The three terminal kinetic energies are
$ K_e=K_0 exp(-2 T), quad K_b=K_0(1+h)^(-2n), quad K_z=K_0 beta^(2n). $
Define $X=B_1(p_1)-B_0(p_0)$, $Y=K_e-K_b$ and $Z_e=K_b-K_z$. The measured thermal increment is
$ I_z=Delta U+X-H_1+(K_0-K_z). $
Thus $X$ is a storage projection error, $Y$ a time discretization error and $Z_e$ an iteration error. In this section the subscripts on $p$ denote fractions.

#mini[All quantities use real arithmetic. This procedure advances one drag mode. A solver evolving all waves on a grid would need additional error estimates.]

#sc(10,"Sharp bounds with unknown front positions")

Let $P_i$ be the maximum $B_"max"$ in band $i$, $H=sum_(j=0)^4 H_j$ and $R=I_z+Phi-C$. Define $L=Y+Z_e$. The two fractions $p_0,p_1$ may vary independently.

#lead[Theorem 5. Eight entries and a minimax correction.][In the measurement of Section 9,
$ R=H_0+H_1+H_2+H_3+H_4+X+Y+Z_e. $
The exact range of $R-H$ is $[L-P_0,L+P_1]$. For any constant $c$, the largest absolute error of $R-c$ as an estimate of $H$ is
$ r_*+abs(c-c_*), quad
 r_*=(P_0+P_1)/2, quad c_*=L+(P_1-P_0)/2. $
Hence $c_*$ is the unique best constant subtraction, including zero-width bands.]

#proof[The identity follows from Theorem 3 and $H_1=K_0-K_e$. For one cell, subtracting mean kinetic energy gives $2(m v^2-(m v)^2/(m+n))=B(p)$. For $H>0$ the maximum occurs at $p=sqrt(b)/(sqrt(a)+sqrt(b))$. This follows by completing a square after multiplying by the positive denominator. Continuity and the two zero endpoints give the full interval $[0,P_i]$. Subtracting the intervals gives the signed range. The larger distance to its two endpoints is the stated radius plus the offset from the midpoint.]

== A bound without evaluating the exponential lag

Since $exp(-h)<1/(1+h)<beta<1$, both $Y$ and $Z_e$ are negative. The finite-step bounds proved for the drag path are
$ -K_0 h<=Y<0, quad -2 K_0 h<=Z_e<0. $
Consequently
$ -P_0-3 K_0 h<=R-H<P_1, quad abs(R-H)<=max(P_0+3 K_0 h,P_1). $
The initial and terminal spatial maxima enter opposite sides. In the sharp correction they add to the interval width.

#slot[Design rule.][At fixed physical data, $P_i$ is linear in the band width. If $P_i^(1)$ denotes the value at $n_x=1$, choosing $n_x>=(P_0^(1)+P_1^(1))/(2 delta)$ makes $r_*<=delta$ for any $delta>0$. This controls uncertainty in the corrected total when the lag is known. The bound for the uncorrected reading also involves the time step.]

#mini[The independent positions and the constant-correction class are part of the theorem. A known front location changes the information available to the estimator. We next assume both locations known and vary the film parameters instead.]

#{
  set text(size:9.5pt)
  let X(u) = 323pt+3610pt*u
  box(width:100%,height:80pt)[
    #for (j,c,t) in ((0pt,rust,-.024365799),(37pt,teal,0)) {
      place(top+left,dx:0pt,dy:j+7pt,text(fill:c,weight:"bold",if t==0 [Corrected] else [Raw]))
      place(top+left,line(start:(X(t - .032297831),j+13pt),end:(X(t + .032297831),j+13pt),stroke:2pt+c))
      for v in (t - .032297831,t,t + .032297831) {
        place(top+left,dx:X(v)-2.6pt,dy:j+10.4pt,circle(radius:2.6pt,fill:c))
        place(top+left,dx:X(v)-15pt,dy:j+17pt,text(fill:grey,str(calc.round(v,digits:4))))
      }
    }
    #place(top+left,line(start:(X(0),0pt),end:(X(0),51pt),stroke:(paint:grey,thickness:.6pt,dash:"dashed")))
  ]
}
#caption[Figure 2.][Attainable errors of the raw and corrected total for the matched case in Table 4. The correction moves the midpoint to zero while preserving the width. Values rounded to four decimal places.]

#sc(11,"The exact ambiguity of exterior measurements")

Fix the mechanical stack, observation window, step count, both admissible widths and both fractions. Allow the parameters in Section 5 to vary. The unknown is the eight-entry vector
$ x=(H_0,H_1,H_2,H_3,H_4,X,Y,Z_e). $
We index its entries from zero. At the axial midpoint of the initial liquid, $x_"axial"=D/2$, $z=1/2$, take one constituent on either strip. For $t_0<=t<=0$ the signed thermal flux pointing away from the seam, divided by initial liquid density, is
$ j(t,r_y)=r_y (w_0^2 exp(2(t_0-t))+f)+l. $
No axial front has yet crossed this station. At the outer wall $r_y=1$ this is outward flux. At $r_y=0$ it is flux from the seam into the selected strip.

== What information does the exterior provide?

Assume agreement of every constituent’s outward thermal current on the two outer $y$ faces throughout the box. Also impose agreement of the integrated exterior thermal flux against every continuous test periodic at the $z$ ends, of all reversible work moments with continuous time weights, of both total endpoint energies and of $R$. No interior temperature or tangential velocity history is supplied.

#lead[Theorem 6. Exact compatible set.][For a feasible vector $x$, the set of vectors $x'$ consistent with these observations consists of all
$ x'_2>0, quad x'_4>0, quad x'_2+x'_4=x_2+x_4, $
with $x'_j=x_j$ for every remaining index. The compatible set is an open line segment of positive length.]

#proof[Write $j_0=j(t_0,1)$, $j_1=j(0,1)$ and $a_0=exp(2 t_0)<1$. The difference fixes $w_0^2=(j_0-j_1)/(1-a_0)$. The difference $j_0-w_0^2$ fixes $f+l$, hence $H_2+H_4$. The stack fixes $H_0$ and $X$. The drift fixes $H_1,Y,Z_e$. Subtracting these entries and the pair sum from $R$ determines $H_3$.

For sufficiency choose any $p in (0,1)$ and put
$ alpha'=p(alpha+V), quad V'=(1-p)(alpha+V), quad nu'=nu alpha/alpha'. $
These preserve $nu alpha$ and split $f+l$ in proportions $p,1-p$. All other parameters are unchanged. The wall current on plateaux depends only on the sum and in a release only on drift. The $z$ end terms cancel by periodicity. Axial fluxes, work, caloric sections and total reading are unchanged.]

#slot[Realizing Figure 1.][Choose $(alpha,V,nu)=(0.8,0.2,0.625)$ or $(0.2,0.8,2.5)$. Both give $nu alpha=0.5$ and $f+l=0.5$. With $w_0^2=0.2$ the entry wall reading is $0.7$ in both cases, whereas the seam reading is $0.1$ or $0.4$. A wall reading at every time still leaves the split undetermined.]

#sc(12,"The seam inverse and its sharp noise bounds")

Read one additional scalar $j_s=j(t_0,0)$. Collect $y=(j_0,j_1,j_s,R)$ and put $a_0=exp(2 t_0)$, $k=1-a_0>0$ and $A_m=4 cal(A)$. The inverse begins with
$ w_0^2=(j_0-j_1)/k, quad l=j_s, quad f=j_0-w_0^2-j_s. $
The mechanical stack, box, widths, fractions and step count remain known. In particular $H_0$ and $X$ are computable before taking flux readings. Define the coefficients
$ D=frac(H_1 (1),k), quad T'=frac(Y(1),k), quad I'=frac(Z_e (1),k), quad V'=A_m/k, $
$ C'=V'-D-T'-I'. $
Parentheses with argument 1 indicate calculation at unit entry drift. They require no unknown parameter of the film. In this section $D$ denotes a gain.

#lead[Theorem 7. Affine recovery.][The rows in Table 3 give $x=b+G y$ exactly. Extend this affine map to arbitrary real inputs. With independent perturbations $abs(eta_k)<=epsilon_k$, $epsilon_k>=0$, the largest absolute change of entry $j$ is $sum_k abs(G_(j k))epsilon_k$. It is attained.]

#tbl((1.75fr,1.45fr,1.25fr,1.16fr,1.05fr,.6fr),
 [Entry], [Offset $b$], [$j_0$], [$j_1$], [$j_s$], [$R$],
 [Shock $H_0$],[$H_0$],[0],[0],[0],[0],
 [Drag $H_1$],[0],[$D$],[$-D$],[0],[0],
 [Liquid $H_2$],[0],[$A_m-V'$],[$V'$],[$-A_m$],[0],
 [Solid $H_3$],[$-H_0-X$],[$C'-A_m$],[$-C'$],[0],[1],
 [Slip $H_4$],[0],[0],[0],[$A_m$],[0],
 [Space $X$],[$X$],[0],[0],[0],[0],
 [Time $Y$],[0],[$T'$],[$-T'$],[0],[0],
 [Iteration $Z_e$],[0],[$I'$],[$-I'$],[0],[0],
)
#caption[Table 3.][The two seam coefficients cancel before taking absolute values. An error in the seam reading alone cannot affect the recovered solid dissipation.]

#proof[The three drift-dependent entries scale as $w_0^2$. Substitute the three recovered scalars in Theorem 3 and Section 9. Recover $H_3$ by the total. The row error is exactly $sum_k G_(j k) eta_k$. Choose the sign of each perturbation to equal the sign of its coefficient in that row.]

#slot[Timing.][For equal flux tolerances $epsilon$, the worst absolute error in $w_0^2$ is $2 epsilon/k$. As $t_0$ approaches zero from below, $k$ is asymptotic to $2 abs(t_0)$. The two wall samples then become a poor measure of drag even though the seam still gives $l$ directly.]

#mini[Sharpness is entry by entry for the stated noise box. Different rows may require different extremal perturbations. A perturbed reading need not be physically attainable. The result excludes uncertainty in the mechanical calibration and the two front fractions.]

#sc(13,"A reproducible numerical check")

We evaluated three dimensionless cases with the repository’s independent interval implementation. Case A has two matched loads, B two releases, C two reflected compressions. The same time integrator and measurement rule apply in all three. The entries below are rounded for display.

#tbl((2.25fr,1.1fr,1.1fr,1.1fr),
 [Input or result], [A · match], [B · release], [C · compression],
 [Incident $(M,N,Omega)$],[$(0.2,2,2)$],[$(0.001,3,4)$],[$(4,6,-5)$],
 [Gas $(rho,gamma,pi)$],[$(2,2,0)$],[$(2,1.4,0.2)$],[$(1,1.4,0)$],
 [Liquid $(gamma,pi)$],[$(2,0)$],[$(3,0)$],[$(4.4,60)$],
 [Liquid and plate loads],[$(1,1)$],[$(0.6,0.5)$],[Fixed below],
 [Depth and lead time],[$(1,0.5)$],[$(1,0.5)$],[$(2,0.1)$],
 table.hline(stroke:.45pt+rule),
 [Storage change $Delta U$],[88.442953],[284.419103],[2172.818707],
 [Outward flux $Phi$],[−72.172789],[−254.936375],[−1181.362383],
 [Reversible work $C$],[9.011929],[9.741869],[678.958594],
 [Shock $H_0$],[4.000000],[19.228191],[289.003437],
 [Drag $H_1$],[2.066407],[0.373832],[16.816016],
 [Liquid $H_2$],[0.563842],[0.071258],[2.632555],
 [Solid $H_3$],[0.252091],[0.020073],[2.290685],
 [Slip $H_4$],[0.375895],[0.047505],[1.755037],
 table.hline(stroke:.45pt+rule),
 [Physical total $H$],[7.258235],[19.740858],[312.497730],
 [Space $X$],[−0.020585],[−0.192277],[−0.520258],
 [Time $Y$],[−0.004500],[−0.000940],[−0.037697],
 [Iteration $Z_e$],[−0.009270],[−0.001897],[−0.075619],
 [Raw reading $R$],[7.223880],[19.545744],[311.864156],
 [Corrected $R-c_*$],[7.248245],[19.654806],[312.304661],
 [Radius $r_*$],[0.032298],[0.121435],[0.675960],
)
#caption[Table 4.][The load ratios of Section 4 set densities in A and B with plate speed gap 1. In C take $rho_l=12$, $rho_s=20$, $c_s=14$. The pressure offset of the liquid is 60 in C. No measured physical data enter this check.]

#tight[Use $p_0=1$, upstream gas $e=3$, $theta=1$, nominal liquid $c_v=1$, plate $e_s=1$, $t_d=t_0$, $(alpha,V,W_0,nu,lambda,eta)=(0.75,0.5,0.75,0.1,0.5,0.1)$. Set $t_1=a+0.8(t_b-a)$, $x_-=min(s_g t_0,b_g t_1)-0.5$ and $x_+=D+c_s tau+0.5$. Use $n_x=16$, $n=64$ and both fractions $1/2$. These are presets 1, 3 and 4 in #mono[kasumi-cae/solvers/impact.py]. The checked real identities and the Python implementation have separate assurance levels.]

#slot[Sensor check in A.][The normalized fluxes are $0.656250$, $0.300682$ and $0.037500$. With independent tolerances $0.001$ on the three fluxes and an exact total, the liquid, slip and solid error radii are approximately $0.031715$, $0.010024$ and $0.010145$.]

#sc(14,"If the gas law is unknown")

Change the information model. Fix a shot $(rho,p,d,K,e,theta)$ with $rho,d,theta>0$, $p>=0$ and $K>p+d$. The unknown gas must fit this initial density, pressure, energy, temperature and measured secant modulus at rise $d$. Put $r=K/(K-d)$, $s=sqrt(K/rho)$, $G=(K-d/2)/(p+d/2)$. For trial exponent $g$,
$ P(g)=(K-(g+1)d/2)/g, quad pi=P(g)-p, quad
 c_v=P(g)/((g-1)rho theta). $
Choose the reference energy to match $e$. This gives precisely $1<g<=G$ for $p>0$ and $1<g<G$ for $p=0$. All candidates have identical $r,s$ and axial velocity jump. Their upstream sound speeds can differ.

#lead[Theorem 8. Heat at fixed mechanical data.][The incident shock heat per unit area and time is strictly increasing and strictly convex in $g$,
$ Q(g)=s K/(2r^2) ((g+1)r-(g-1)-((g+1)-(g-1)r) r^g)/(g(g-1)). $
Its range has lower endpoint $s K(r^2-1-2r log r)/(2r^2)$, always excluded, and upper endpoint $Q(G)$, included exactly when $p>0$.]

#proof[Substitute $P(g)$ in Section 3. Call the fraction following $s K/(2r^2)$ the shape function. At $r=1$ its value and first derivative in $r$ vanish. Its second derivative is $(g+1)(r-1)r^(g-2)$. For $r>1$ this has strictly positive first and second forward differences in $g$ for positive steps. Integrating twice preserves the signs. Continuity, the one-sided limit at $g=1$ and monotonicity yield the range.]

== What a second measurement can add

Match the first receiver to $Z=sqrt(rho K)$. Even observing every branch with temperatures and production labels removed leaves the exponents indistinguishable. Only the incident heat and reversible work trade against each other in the total. A second secant $K'$ at $d'>0$, $d'!=d$, recovers $g=2(K'-K)/(d'-d)-1$. With absolute error $epsilon$ on $K'$, intersect the exponent range with the interval of radius $delta=2 epsilon/abs(d'-d)$ about that estimate.

#slot[Sharp price.][Extend $Q$ continuously to both ends. The conditional estimate is the midpoint of the resulting heat bounds. The smallest uniform error over all such readings is
$ r_Q=(Q(G)-Q(max(1,G-2 delta)))/2. $
Indeed equal noisy readings permit exponents at most $2 delta$ apart. Convexity puts the largest heat gap next to $G$, attainable or approached from the interior.]

#slot[Two gases.][Take $(rho,p,d,K,e,theta)=(2,1,4,8,3,1)$. At $g=2$ one has $P=1$ and $Q=1$. At $g=3/2$ one has $P=2$ and $Q=12-8 sqrt(2) approx 0.6863$. In both trials $r=s=2$ and $u=1$. A second rise $d'=6$ gives $K'=11$ or $10.5$, respectively.]

#sc(15,"A guarantee from one stopped trajectory")

The preceding drift calculation has an explicit exact path. A separate result applies when a general finite-volume trajectory is stopped before the implicit equations are solved. We state its conditional content for the matched gas experiment of Section 14.

Let $I$ be the continuum thermal increment. Write $I_q,I_u,I_z$ for the increments of the exact semidiscrete, solved backward Euler and stopped histories of one scheme with common initial data. Use
$ X=I_q-I, quad Y=I_u-I_q, quad Z_e=I_z-I_u, quad D=I_z-I. $
The recorded caloric sections determine $I$ even when the incident gas law is hidden. This is a substantive observation assumption.

== Required checks on the numerical path

In coordinates relative to the stopped final velocity of each cell and constituent, interpolate the stopped conservative states on each time interval. Require the segments and the two compared histories to remain in a prescribed domain. Supply valid time and state Lipschitz bounds, one-sided stability constants $mu_i$, $1-h_i mu_i>0$ and a terminal mass floor $m>0$. The two state radii start at zero. The first applies the Grönwall estimate to the interpolation defect. The second advances by
$ b_(i+1)=(b_i+norm(d_i))/(1-h_i mu_i), $
where $d_i$ is the stopped backward Euler residual in these coordinates. Require both final radii below $m$. For $n_c$ cell–constituent pairs convert a radius $b$ to
$ E(b)=sqrt(n_c)b + b^2/(2(m-b)). $
Cauchy–Schwarz bounds the linear energy error. The relative kinetic remainder gives the second term. Call the two converted radii $r,s$ in the same order.

#lead[Theorem 9. Joint error bound.][Assuming at least one compatible pair of exact histories and the path checks above, every compatible pair satisfies
$ abs(X-D)<=r, quad abs(Z_e)<=s, quad X+Y+Z_e=D. $
Give the heats weights $w_j$ (here $w_0$ is a weight), reversible work weight $c$ and the errors weights $alpha,beta,gamma$. The weighted sum has guaranteed radius
$ 4(-t_0)abs(w_0-c) r_Q + abs(alpha-beta)r+abs(beta-gamma)s. $]

#proof[Set $X=D+x$, $Z_e=-z$, $Y=z-x$. The numerical center is $alpha D$. The residual terms have coefficients $alpha-beta$ and $beta-gamma$. The remaining variation equals $4(-t_0)(w_0-c)$ times the incident heat variation. Use the estimate of Section 14.]

#mini[For no additional probe take half the full prior width as $r_Q$. Optimality holds for the product of the uncertainty intervals. No assertion requires a particular scheme to attain all extremal errors.]

#sc(16,"Can entropy identify shock heating?")

Use the same fitted gas family. Let $m=K-d/2$, $x=d/(2m)$ and $L(x)=log(1+x)-log(1-x)$. Then $0<x<g x<1$. Entropy production at the incident shock, divided by $Z m/(rho theta)$, equals
$ F(g,x)=(1-g x) (L(g x)/g-L(x))/(g-1). $
This follows from $log((P+d)/P)-g log r=L(g x)-g L(x)$ and the fitted heat capacity. Measuring production can identify the material when this function is one-to-one on the admissible interval.

#lead[Theorem 10. Sharp range of indistinguishable shots.][There exist two fitted gases having equal incident entropy production and different irreversible heat at a given normalized width $x$ exactly for
$ 0<x<x_*, quad 0.439292817<x_*<0.439292818, $
where $x_*$ is the unique root in $(0,1)$ of
$ B(x)=L(x)-2x-(2x^4)/((1-x)(1+x)^2)=0. $
This is an existence statement across shots. Initial density, temperature, rise and energy can be prescribed. Base pressure and secant are selected.]

#proof[Put $y=g x$, $W(y)=(1-y)L(y)/y$. Algebra gives
$ F(g,x)=x^2 (W(y)-W(x))/(y-x)+x L(x). $
The sign of the derivative in $y$ is that of $A(x,y)=W'(y)(y-x)-W(y)+W(x)$. Its derivative is $(y-x)W''(y)$, where $W''(y)=2 B(y)/y^3$. Also
$ B'(x)=(2x^2(1-3x))/((1-x)^2 (1+x)^3). $
Thus $B$ rises and then falls. Rational exponential bounds certify the displayed bracket. For $x>=x_*$ the secant decreases strictly. For $x<x_*$ it first increases and then decreases to zero at $y=1$. Two points with the same positive value can be chosen below 1. Choose $p>0$ small enough to admit both. Their heats differ by Theorem 8.]

#slot[Fixed shot.][With $b=d/(2p+d)$, production identifies the gas precisely if $B(x)<=0$ or if $p>0$ and $A(x,b)>=0$. In the ambiguous family a matched receiver can hide the entire temperature-masked recording and all six production functionals while shock heat differs. A post-shock thermometer breaks this degeneracy. The point $(t_0/2,3s t_0/4,1/2,1/2)$ lies strictly behind the incident front in the chart and $r theta_"post"/theta-1=d/P(g)$.]

#sc(17,"Pressure readings and a change of scale")

Two distinct designs occur here. One measures both interfaces of a single stack. The other repeats a gas–receiver experiment with varied load. Holding their information sets apart is essential.

== Two interfaces at one setting

Write $A(g)$ and $B(g)$ for the two pressure rises in Section 4 at fixed receiving fluid and final load. If both readings have bounded additive errors $epsilon>=0$, the optimal worst absolute error in $Q$ is
$ 1/2 sup {abs(Q(g)-Q(h)) : max(abs(A(g)-A(h)),abs(B(g)-B(h)))<=2 epsilon}, $
over fitted exponents. For each pair satisfying this difference bound, the two error boxes overlap. Conversely the midrange of compatible heats attains the bound, with infimum and supremum used for open ends.

If $Z_l (d)>=Z/2$, zero error is possible exactly at $epsilon=0$ with $Z_l (d)!=Z$. The proof uses a sufficient load test at quarter rise. Allowing all receiver densities, for a fixed pair of distinct fitted gases and fixed receiving law, exactly two positive receiver densities make both pressure readings coincide. One matches the impedance. The other density lies below one quarter of the matching density. It yields a reflected release and common first pressure strictly between 0 and $d/4$. Changing only the final load cannot separate either pair of coincident first readings.

== Varying the receiver

Multiply its impedance by $u in [1,k]$, equivalently its density by $u^2$. Read the first pressure with error at most $epsilon$ at each selected setting. At an interior fitted exponent $g_c<G$ assume the baseline response is stationary in the exponent, i.e. the gas release velocity at the solved pressure has zero exponent derivative.

#lead[Theorem 11. Global and central orders.][For $1<k<=3/2$ and $0<epsilon<=1$, the global worst error has order $min(1,epsilon/(k-1))$. At the central data of $g_c$, restricting to gases whose pressures stay within $epsilon$ of that response at every setting, the order is $min(sqrt(epsilon),epsilon/(k-1))$. The constants are positive and independent of $k,epsilon$.]

#proof[Two endpoint readings bound heat variation by a constant times $epsilon/(k-1)$. A quadratic separation at the stationary point also bounds central variation by a multiple of $sqrt(epsilon)$. For a perturbation of size $h$, the central pressure change is bounded by $C h^2+C'(k-1)h$. This yields the matching central obstruction. Globally a pair with coincident baseline response removes the quadratic term in the comparison. Its reports overlap at every setting, covering even terminating adaptive policies.]

#sc(18,"Pressure feasibility and exact release checks")

A finite inverse calculation needs both a guarantee that no feasible gas is lost and a bound on what an undecided cell can contain. For two receiver loads $L_1,L_2$ write $x_i (g)$ for the first pressure rise under load $L_i$. Measurements $y_i$ allow $abs(x_i (g)-y_i)<=epsilon$. These are two first-interface experiments, distinct from the two gauges on one stack.

== From pressure brackets to a finite set of cells

Start with $[1,G]$. At each positive pressure endpoint, Theorem 1 converts an upper or lower pressure test into a signed velocity inequality. Nonpositive thresholds have a known result by positivity of $x_i$. Reduce exact tests when possible. Carry each unresolved test into subdivision. For each interval one needs a valid enclosure of the oriented velocity score, and any discarded interval needs a rejection certificate. Retained intervals carry upper bounds on possible violation. Filter out cells supported only on forbidden physical endpoints.

#lead[Proposition 1. Two passes.][Use the first gauge to restrict the prior. Apply both tests to its survivors. Under the enclosure and reduction conditions of #mono[Gauge.Restrict], every feasible exponent survives. Every admissible survivor satisfies both pressure tests with enlarged tolerances. If the final unresolved score allowance and the reduction rounding at the exponent are both zero, survival is equivalent to exact feasibility.]

#proof[The first restriction preserves every exponent passing its inequalities. Intersections preserve inclusion in the earlier cells. Apply the inverse residual bound of Theorem 1 at each positive threshold to convert velocity slack to pressure slack. A rounded exponent cut contributes via a forward pressure bound. The larger allowance governs each test and the maximum over the upper and lower tests gives the enlargement #mono[gaugeError]. These bounds are conditional on the subdivision evidence.]

== A radical identity without an exponent cutoff

For a real subfield $K$ containing the rationals let $R,x^2,y^2 in K$, $0<R<1$, $x>=0$ and let $p,q$ be coprime positive integers. Put $z=1+x-y$. Then $z=R^(p/(2q))$ holds exactly when
$ z>0, quad (y=1 " or " x,y in K), quad
  exists u in K : u>0, u^q=R, u^p=z^2. $
Successive descent through the two quadratic extensions gives $z^2 in K$ and the displayed cancellation alternative. Bézout’s identity recovers $u$ from its two powers. Positivity fixes the converse root.

#mini[Exact Lean examples. For the shot $(2,1,4,8,3,1)$ and loads $(36,45/4)$, $(144,45)$, a first rise $33/5$ forces $g=3/2$ and a repeat rise $141/16$. With shot $(3,1,5,13,3,1)$, $g=3$ and load $(93639/131072,1911/4096)$ the release reading is $49/32$. These tests do not certify a particular arithmetic implementation.]

#sc(19,"A separate solid inverse experiment")

Keep a unit reference density and positive $K,B,mu,p,T$. In this section $d in (0,1)$ denotes loss of specific volume. For a unit material axis $n$, write $J=det F$, $G=F^T F-I-(J^2-1)n ⊗ n$. Use the stored energy
$ W(F)=K/2 (J-1)^2+B/4 (J-1)^4+mu/4 norm(G)^2. $
Here $mu$ measures shear stiffness. The plane wave connects $I$ to $I-d n ⊗ n$ with relative mass flux $Z=sqrt(K+B d^2)$. The temperatures are $T$ and $T_1=T+B d^4/4$. The upstream velocity $v$ is arbitrary, the downstream velocity $v-Z d n$ and the front speed $v dot n-Z$.

== A stable family with the same response at both traces

At volume $tau$ and entropy $s$, set $u=(1-tau)/d$ and
$ U_z (tau,s)=exp(s+z(10u^3-15u^4+6u^5))+p(1-tau). $
Use entropies $log T$ and $log T_1-z$. Put $a=log(T_1/T)$, $C=T_1 exp(a)$, $w=min(a/2,K d^2/(30 C),p d/(4 C))$.

#lead[Proposition 2. A hidden interval.][For $abs(z)<=w$ the strict first-family ordering holds precisely when $mu<K+B d^2$. Under that condition the compatible irreversible powers of this family are exactly
$ [Z(T_1-T exp(w)), Z(T_1-T exp(-w))]. $
The fields and the full first variations of seven material currents at the two traces coincide. Half the interval length is the optimal worst error from these data.]

#proof[The polynomial shift has zero first and second derivatives at both endpoints. The entropy adjustment preserves trace temperature and all measured derivatives. At the isentropic comparison point the exponential changes to $T exp(z)$. The window keeps pressure positive and the volume–entropy Hessian of the total specific energy positive definite on $1-d<=tau<=1$, $s<=log T_1+a/2$. Rank-one positivity is checked at zero transverse strain. Comparing the shear speed $sqrt(mu)$ with $Z$ yields the threshold. The two endpoints force the radius.]

#slot[Calibration by local measurements.][In a separate class of smooth positive-temperature laws, require agreement near the two reference traces and all sample sites $S$. Heat is fixed exactly when $(1-d,log T)$ is in the closure of $S$. Otherwise a smooth, localized change alters its energy while preserving the sampled neighborhoods. This result holds for all axes and boosts at fixed $d$ with trace stability. It imposes no common stability bound throughout the strip.]

#sc(20,"Further limits of the available information")

The following results test the scope of the main inverse problem by changing either the flow geometry or the admissible law. Each has its own hypotheses.

== A curved material sheet crossed by a shock

In a single inviscid gas consider a stationary contact $y=H(z)$, $H in C^1$, and a planar shock $x=D t$. The contact has zero tension. On either side take a positive $C^2$ profile $a(y)$. The upstream pressure, density and axial velocity are $1/gamma$, $1/a(y)^2$ and $D+N a(y)$, with $gamma,N>1$. This gives curl component $-N a'(y)$. The scalar heating seen by a compactly supported $C^1$ test is a fixed positive coefficient times its integral against the side-selected profile on the shock. The other four heat entries vanish.

#lead[Proposition 3. Unobserved derivatives.][At any chosen $z$ both incident curls on the intersection curve can be prescribed independently while matching any finite set of profile samples and any finite family of tested thermal readings, works and heat vectors of the constant profiles 1 and 2. Both the density and tangential velocity jumps across the sheet remain nonzero.]

#proof[Use multiplicative perturbations vanishing on the sampled set and at $H(z)$. Each tested change is a bounded linear functional in the uniform norm. A derivative at $H(z)$ is unbounded even on perturbations vanishing at those points. If its restriction to the common kernel were bounded, extending that restriction and factoring the remainder through the finite measurements would make the derivative bounded. Scale the resulting changes to preserve positivity and strict ordering. A terminating adaptive experiment has a finite path to which the same argument applies.]

== Caloric functions under curvature restrictions

Let $U(tau,s)$ be smooth with $-U_tau>0$, $U_s>0$ and positive definite Hessian for $tau>0$. Take two local laws near $L,R$, where $tau_L>tau_R>0$, $s_L<s_R$. Require each tangent plane to lie strictly below the other value. Writing $m>0$ for mass flux, compatible powers $m(U_R-U(tau_R,s_L))$ fill the open interval
$ (0, m min(U_R-U_L-p_L (tau_L-tau_R),theta_R (s_R-s_L))). $
The two tangent inequalities give the upper bound. Smooth convex extension realizes every interior value.

#mini[For compatible local laws on a compact set, at most four selected sites preserve the entire value range at a fixed unsampled positive-volume point. Under a global strict Hessian cap $0<nabla^2 U<I/t$ on the whole plane with $t>0$, at most six suffice for a bounded law. The sites depend on the data. These are statements about constitutive functions, independent of the five-positive film.]

#sc(21,"Relation to prior work and practical use")

The shock heat convention [1] subtracts an isentropic contribution. Without naming the reference path, even a precisely measured thermal jump does not define that split. Section 19 shows how the value off the measured path can remain uncertain in a solid. Our gas shear example shares the subject of shock–vorticity interaction with [2] but has a prescribed planar shock and an exactly transported tangential velocity.

Del Razo and LeVeque [3] developed high-resolution interface calculations using the Tammann equation of state for strongly contrasting materials. Banks, Henshaw and Schwendeman [4] used an elastic piston and a fluid–solid Riemann solution in the development of deforming composite grids. The scalar contact conditions and the use of exact wave tests have clear antecedents. Here the two scalar solves determine the durations over which the same viscous, slipping and deforming states contribute to thermal and entropy balances.

Thornber and coauthors [5] analyzed kinetic energy dissipation in shock-capturing schemes. Section 8 isolates loss of spatial information before any time advance. Section 9 specifies a different, deliberately limited numerical experiment. Its error bounds can test a code that implements that measurement. The general question of optimal recovery from bounded observations has a substantial literature, including [6]. The interval and noise results here depend on which compatible states our mechanical construction can realize. Formal verification of discretization error also has precedents such as [7].

#lead[Conclusion.][For the known mechanical stack, place the third flux sensor at the seam and keep the first two readings at distinct times. For an unknown gas law, choose an additional material measurement according to Sections 14–17. Neither a converged total nor agreement of wall fluxes suffices to validate all five physical entries.]

== References

#tight[
 #ref(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones. #link("https://doi.org/10.1086/376723")[Cosmological Shock Waves and Their Role in the Large-Scale Structure of the Universe]. _The Astrophysical Journal_ (2003).]
 #ref(2)[J. G. Wouchuk, C. Huete Ruiz de Lira and A. L. Velikovich. #link("https://doi.org/10.1103/PhysRevE.79.066315")[Analytical linear theory for the interaction of a planar shock wave with an isotropic turbulent vorticity field]. _Physical Review E_ 79 (2009), 066315.]
 #ref(3)[M. J. Del Razo and R. J. LeVeque. #link("https://doi.org/10.1137/16M1067834")[Numerical Methods for Interface Coupling of Compressible and Almost Incompressible Media]. _SIAM Journal on Scientific Computing_ (2017).]
 #ref(4)[J. W. Banks, W. D. Henshaw and D. W. Schwendeman. #link("https://doi.org/10.1016/j.jcp.2011.12.034")[Deforming composite grids for solving fluid structure problems]. _Journal of Computational Physics_ 231 (2012), 3518–3547.]
 #ref(5)[B. Thornber, D. Drikakis, R. J. R. Williams and D. Youngs. #link("https://doi.org/10.1016/j.jcp.2008.01.035")[On entropy generation and dissipation of kinetic energy in high-resolution shock-capturing schemes]. _Journal of Computational Physics_ 227 (2008), 4853–4872.]
 #ref(6)[M. Ettehad and S. Foucart. #link("https://doi.org/10.1137/20M1328476")[Instances of Computational Optimal Recovery: Dealing with Observation Errors]. _SIAM/ASA Journal on Uncertainty Quantification_ 9 (2021).]
 #ref(7)[S. Boldo, F. Clément, J.-C. Filliâtre, M. Mayero, G. Melquiond and P. Weis. #link("https://arxiv.org/abs/1005.0824")[Formal Proof of a Wave Equation Resolution Scheme: the Method Error]. ITP (2010).]
]

#sc("A","Formal scope and reproduction")

The 13 entry modules below import a common library. Each name in the first column carries the prefix #mono[Impact]. The source index #mono[records/impact/claims.tsv] associates section labels with modules and fully qualified Lean declarations, including supporting lemmas. The paper’s calculations and diagrams illustrate the results. The formal assertions are the declarations with their hypotheses.

#tbl((1.64fr,.58fr,3.05fr),
 [Entry module], [Secs.], [Result or supporting construction],
 [Boundary], [6–7, 9–12], [Physical current, work, endpoint values, inverse and sensor error. See #mono[certificate] and #mono[sensor_certificate].],
 [Piola], [5–6], [Material motion, column constraints, conservative evolution and wall sources in #mono[solid_law].],
 [Tracer], [6–7], [Conservation of individual material and heat capacity currents. Time moments in #mono[heating_by_mass].],
 [Coarse], [3–4, 8], [Both signs, convergence and local asymptotics on a common Mach realization in #mono[arbitrary_mach].],
 [Stopped], [14–15], [Policy and path bounds for fitted gases. Theorems #mono[tube_price], #mono[promote] and #mono[universal].],
 [EntropicFrontier], [16], [Identifiability, equal production, physical probes and the attainable widths in #mono[coupled_spectrum].],
 [SoftForwardMinimax], [17], [Two consecutive interfaces. Pairwise lower bounds and the exact criterion in #mono[echo_exact_iff].],
 [Crossover], [17], [Varying the impedance. Matching upper and lower orders in #mono[global_and_local].],
 [GaugeInverse], [18], [Two first-interface experiments. #mono[two_gauge_enclosure] and #mono[two_gauge_exact].],
 [DegreeTestRelease], [18, 20], [Quadratic extensions and #mono[release_test]. The same dependency tree includes constitutive envelopes.],
 [CrystalWaves], [19], [Seven currents and the sharp ordering criterion in #mono[wave_interval].],
 [Germ], [19], [Local agreement, calibration and closure in #mono[uniform_identifiable].],
 [CurvedCrossing], [20], [Graph cuts, weak equations and the intersection example in #mono[realized].],
)
#caption[Table A1.][The audit covers the full dependency closure. A supporting lemma may be used by more than one section.]

#tight[From #mono[research/] use Python 3.10 or later and Lean 4.19.0. With the pinned mathlib checkout prepared in #mono[proofs/] or provided through #mono[MATHLIB_PROJECT], run
#mono[python3 -B verify.py impact --list] to print the input closure and fingerprint, then #mono[python3 -B verify.py impact] to compile, audit and replay. The existing record lists 714 local modules, 5,576 named theorem checks and 9,211 theorem declarations including generated proofs. The axioms are #mono[propext], #mono[Classical.choice] and #mono[Quot.sound]. The record check alone compares source hashes, counts and declaration names.]

#mini[Limitations. We prove no general existence or uniqueness result for three-dimensional arbitrary initial data, freely evolving interfaces, topology change or solid failure. The estimates concern specified observables and conditional histories. The Python evaluator and hardware arithmetic are outside the Lean proof. This paper makes no claim of priority.]
