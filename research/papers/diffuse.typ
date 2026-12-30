#import "style.typ": *
#show: paper.with(
  id: "WP 28",
  title: "Can vorticity reveal shock heating in an elastic solid?",
  short: "Transverse waves and shock calorimetry",
  date: "30 December 2026",
)
#set text(size:12.1pt)
#set par(leading:7.8pt,spacing:10.8pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5.2pt,y:5.1pt),..body))
#label[Abstract] \
A transverse wave crosses a plane shock in a thermally stratified solid. We prescribe the incident vorticity and its signed flux independently and recover both wave profiles. Even exact recovery leaves a thermal ambiguity. The energy at the downstream volume and upstream entropy enters the heating formula, although the shock skips that state. We characterize which heat readings a finite adaptive experiment determines. Two smooth material laws can agree on the observations and on derivatives of every positive order at the skipped states over an interval of Mach numbers, yet predict different heating. At a fixed compression, a single table of 466 exact temperatures suffices for less than 1% relative error at every position and over every transverse band. We prove these results for an explicit family in Lean 4.

= 1#h(.65em)A measurement at a moving front

At the instant a wave crest reaches the shock in Section 7, an observer sees vorticity double from 1 to 2. The signed flux through the front is 4. An estimate based on potential vorticity gives 5 units of shock heat per unit area and time. The caloric energy balance gives a total input rate of 25 in the same units. What accounts for the remaining 20? Under the nominal material law they pay for reversible compression.

To see why the attribution matters, change the specific energy at the skipped state by a small amount $delta$ while preserving the measured traces. Five units of mass cross the front per unit area and time. The new heat rate is $5-5 delta$ and the compression rate is $20+5 delta$. The measured input stays at 25. We ask which observations rule out this change, and how much information suffices if a small error is acceptable.

#tbl((1.55fr,1.6fr,1.35fr),
  [Information supplied], [What follows], [Scope],
  [Vorticity and its flux as functions of time], [Both shear waves given two starting values], [Unique in this family, Section 6],
  [All fields on the two sides and finitely many trials], [Exact criterion for identifying a heat integral], [Nominal data, §§ 9–10],
  [Temperatures at prescribed entropies], [Guaranteed error for points and bands], [One compression, §§ 12–13],
)
#caption[Table 1.][The last row uses additional material tests at fixed volume. The first row uses the flux including elastic stress.]

#lead[Scope.][The shock-relative normal Mach number can be any $M>1$. The incident laboratory Mach number at a specified encounter can be any $L>=0$, including zero. These two statements concern different frames. The solution is planar with transverse structure in one solid. It gives a test for heat reconstruction in a restricted geometry.]

#mini[Working paper in the KASUMI series. All numerical examples use nondimensional variables. Section 14 gives proof entry points, related work and limitations.]

#linebreak-section(2)[One material and its balance laws]

Use time $t$ and Cartesian coordinates $(x,y,z)$. With unit reference density, write $F$ for the deformation gradient, $tau=det F>0$ for specific volume and $rho=1/tau$. Specific entropy is $s$, velocity is $v$, and the material constants are $c,B>0$. Put $k=c^2$ and $A=4k$. The specific energy has three parts,
$ E=U(tau,s)+W(F)+abs(v)^2/2, quad W(F)=k/2 norm(F)^2, $
where the matrix norm is Frobenius. The nominal caloric potential and the constitutive relations for a general potential $U$ are
$ U_0 (tau,s)=A/tau + B exp s, quad p=-U_tau , quad theta=U_s ,
   quad sigma=-p I+rho k F F^T . $
Adiabatic thermoelasticity relates the entropy inequality to the total energy law. Christoforou, Galanopoulou and Tzavaras #head[\[1\]] study weak–strong uniqueness for measure-valued solutions in that setting. At fixed entropy the nominal mechanical energy has the quadratic plus volume-dependent form used by Plaza and Vallejo #head[\[2\]] to study shock stability in nonthermal solids.

The quadratic elastic term is objective. The nominal pressure $A/tau^2$ is independent of entropy. This special decoupling makes a transverse entropy gradient possible without transverse acceleration. Sections 9–13 vary $U$ while preserving it near the states visited by the motion.

== Currents tested on space-time

Place the front at $x=D t$, with downstream side $x>D t$. Set $delta_D (phi)=integral phi(t,D t,y,z) dif t dif y dif z$. For density $u$ and spatial flux $j$, a row with source $R delta_D$ means
$ -integral_(RR^4) (u partial_t phi+j dot nabla phi) = integral_(RR^3) (R phi)(t,D t,y,z) dif t dif y dif z $
for compactly supported $C^1$ tests. Write $i,j$ for spatial indices and $alpha$ for a material index. In the table $j$ indexes a flux component and repeated $i$ in the energy flux is summed.

#tbl((1.25fr,.75fr,2.35fr,.68fr),
  [Rows], [Density], [Flux in direction $j$], [Source $R$],
  [Mass · 1], [$rho$], [$rho v_j$], [$0$],
  [Momentum · 3], [$rho v_i$], [$rho v_i v_j -sigma_(i j)$], [$0$],
  [Total energy · 1], [$rho E$], [$rho E v_j -v_i sigma_(i j)$], [$0$],
  [Constraint · 3], [$0$], [$rho F_(j alpha)$], [$0$],
  [Transport · 9], [$rho F_(i alpha)$], [$rho (F_(i alpha) v_j-F_(j alpha) v_i)$], [$0$],
  [Caloric · 1], [$rho U$], [$rho U v_j$], [$cal(I)$],
)
#caption[Table 2.][The 18 scalar rows include constraints and the derived caloric balance. The given sources apply to the solutions constructed here. Entropy has its own positive surface production.]

The stored elastic energy accounts for reversible deformation. Thermal conduction and viscosity vanish, and there are no other phases or material contacts. Of the five heat channels in the KASUMI balance, drag, fluid viscosity, solid viscosity and slip are identically zero. Shock heating and reversible compression together supply $cal(I)$.

#linebreak-section(3)[Compression and the entropy profile]

Fix $M>1$ and an arbitrary real speed $D$. Define the compression ratio, mass flux and nominal change of temperature by
$ r=(3M-1)/2>1, quad m=c(2r+1)=3c M, quad g=2k (r-1)^3/r. $
Use $-$ for upstream and $+$ for downstream, and $[u]=u_+ - u_-$. On each side take
$ tau_- =1, quad tau_+ =1/r, quad
   v=vec(D+m tau,0,V), quad F=mat(tau,0,0; 0,1,0; K,0,1). $
Here $K,V$ will be functions of $t,x$ with continuous traces across the shock. The Cauchy traction is $sigma e_1=(k tau-p,0,k K)^T$. In particular its normal component is independent of shear.

== How the compression selects the mass flux

The secant slope of $k tau-A/tau^2$ between $1$ and $1/r$ is $k+A r(r+1)=k(2r+1)^2$. Taking its positive square root fixes the incident mass flux. The remaining energy equation then selects the temperature increase $g$. In particular, $g$ can be small while the change of normal velocity is of first order in $r-1$.

== Why the nominal heating is constant

Let $f(y)=1/4+8/(32+exp y)$. This function decreases strictly from $1/2$ to $1/4$, attaining neither endpoint. Prescribe
$ theta_- =g f, quad theta_+ =g(1+f), quad s_± =ln(theta_± /B). $
Both the temperature jump and the caloric energy jump are constant. The entropy jump $[s]=ln((1+f)/f)$ is positive and increases with $y$. Thus the entropy production varies along the front even for uniform shock heating.

#lead[Proposition 1. Jump balances.][For these traces all source-free rows of Table 2 have continuous normal flux. The caloric and entropy sources are respectively
$ cal(I)=m A(r-1)+m g, quad m [s]>0. $]

#proof[For the graph measure of Section 2 the normal flux is $j_x-D u$. Mass gives $rho(v_x-D)=m$. The vector $rho F^T e_1=e_1$ is fixed, and $m [F]=[v] ⊗ e_1$ with the outer product understood. For momentum and caloric energy, substitution gives
$ [k tau-p]=m^2 [tau], quad [U_0]=A(r-1)+g=-1/2 (p_-+p_+) [tau]. $
Consequently $[sigma e_1]=m [v]$. In $[v dot sigma e_1]$, expand the product jump using arithmetic means. The term with $[sigma e_1]$ is $m [abs(v)^2/2]$. The term with $[v]$ is $m ([U_0]+k [tau^2]/2)$, including exactly $m[W]$. This proves the total energy row. The two remaining flux jumps follow from the mass flux.]

At fixed upstream entropy, compression from $1$ to $1/r$ costs $A(r-1)$ per unit mass under $U_0$. Write $W_0=m A(r-1)$ for this rate and $H_0=m g$ for the remaining heat. $W_0$ is separate from elastic storage $W(F)$ in Table 2.

#linebreak-section(4)[Two transverse waves and one material motion]

Let $ell_1=m+c$ and $ell_2=m-c$. Both are positive. Choose arbitrary real $C^1$ functions $P_1,P_2$ on the time axis. Define
$ xi_i=t-(x-D t)/(tau ell_i), quad a_i=P_i (xi_i), quad
 K=a_1+a_2, quad V=c(a_2-a_1). $
The two phase coordinates reduce to $t$ on the front. Each profile propagates at the corresponding speed $D+tau ell_i$ in its half-space. Linear transverse propagation is familiar in special compressible solids #head[\[3\]]. We need the same two profiles to join across a finite compression and to realize a single deformation.

#lead[Theorem 2. Exact motion.][For every such pair, the fields of Sections 2–4 satisfy Table 2 and the entropy balance on all space-time. They arise from one homeomorphism preserving time. Every material point crosses the shock once.]

#proof[In a smooth half-space set $cal(D)=partial_t+(D+m tau) partial_x$. The two phase equations give
$ cal(D) K=tau partial_x V, quad cal(D) V=tau k partial_x K. $
These are the only varying equations of deformation and momentum. Indeed $rho,tau,p$ are constant there, $nabla dot v=0$, and the fields are independent of $z$. The $y$-dependent entropy is advected exactly. The flux constraint follows by differentiating each column of $rho F$ in its divergence. Multiplying the two equations by $rho k K$ and $rho V$ gives
$ rho cal(D) ((k K^2+V^2)/2)=partial_x (k K V), $
which accounts for the varying part of total energy. Integrate against a test in the two half-spaces. The boundary terms are exactly the jumps in Proposition 1.

For material coordinates $(X,Y,Z)$ write $u=X+m t$ and let $chi(u)=u$ when $u<=0$, $chi(u)=u/r$ otherwise. The realization is
$ x=D t+chi(u), quad y=Y, quad
 z=Z-sum_(i=1)^2 ell_i integral_0^(((ell_i-m)t-X)/ell_i) P_i (w) dif w. $
To invert, apply $chi^(-1)$ to $x-D t$, subtract $m t$, then recover $Z$ by adding the two integrals. Both maps are continuous. Along this trajectory the upper limits are $xi_i$. Thus $partial_X z=K$ and $partial_t z=V$. Off $u=0$ the derivative of $chi$ is $tau$, giving the remaining entries of $F$ and $v$. Finally $x=D t$ exactly at $t=-X/m$.]

For example, in the first half-space a fixed material label samples a signal with phase rate $1-m/ell_i$. These rates have opposite signs. The opposite directions relative to the material coexist with transmission of both wave families from upstream to downstream in the frame of the shock.

No small-amplitude hypothesis enters the construction. The inverse is for this motion on all of $RR^4$. The momentum, density and energy need only be locally integrable. The background solid has infinite extent.

#linebreak-section(5)[Which Mach number is arbitrary?]

Freeze one side at a point. Keep the second and third columns of $F$ fixed at $e_2,e_3$. Vary the first column $h$, velocity $v$ and entropy $s$ in direction $(a,b,d)$. For an axial plane of speed $S$, differentiate every normal flux in Table 2 along this variation. In the smooth caloric equation include the linearized compression source $-p b_1$ from $-p nabla dot v$.

#lead[Proposition 3. Axial characteristics.][Set $beta=(v_x-S)/tau$ and $C(tau)=k+2A/tau^3$. The characteristic equations on this state space are equivalent to
$ b=beta a, quad "diag"(C(tau),k,k) a=beta b, quad beta d=0. $
The shock has the first-family Lax ordering in this direction, for every pair of shear signals.]

#proof[The mass variation is $delta beta=(b_1-beta a_1)/tau$. Once it vanishes, the transport flux in the first column gives $beta a-b=0$. The other columns and all three constraints are then automatic. Since $sigma e_1=k h-p e_1$, differentiating momentum gives the diagonal matrix above. In the caloric equation $beta(-p a_1+theta d)=-p b_1$ leaves $beta d=0$. Conversely, substitution gives all these rows and cancels the energy variation against traction power.

The nontrivial modes have $beta=0$, $beta^2=k$, or $beta^2=C(tau)$. At $S=D$, one has $beta=m$ and
$ k<C(1)=9c^2<m^2<C(1/r), quad C(1/r)-m^2=4k r(2r+1)(r-1). $
Every upstream speed exceeds $D$. Downstream only $v_x-tau sqrt(C(tau))$ lies below $D$, and its mode has purely longitudinal polarization with $d=0$. The two wave speeds of Section 4 lie on opposite sides of $v_x$, both above $D$.]

== Changing the laboratory frame

The incident normal Mach number relative to the front is $m/(3c)=M>1$ while the downstream value $m/sqrt(C(1/r))$ is below one. For any $L>=0$, set $D=3c(L-M)$. At a chosen time $t_0$ impose zero transverse velocity on the front. Then $abs(v_-)/(3c)=L$ there. At other times this laboratory ratio may change.

== A separate check on material stability

For every admissible potential in Section 9, consider the stored energy along a perturbation $(F+t a ⊗ b,s+t d)$ with $det F>0$. Its second derivative at zero is at least $k abs(a)^2 abs(b)^2$. Indeed the determinant is affine along this rank-one line. The caloric part contributes a nonnegative second derivative by convexity, strictly positive when $d!=0$. Thus this curvature is positive whenever the deformation direction or entropy direction is nonzero.

Proposition 3 concerns the axial symbol. Stability to oblique disturbances and selection of shocks from general initial data would require additional arguments. The case $L=0$ describes a moving shock incident on locally stationary material.

#linebreak-section(6)[What crosses the shock?]

Vorticity jumps in a gas can depend on the upstream flow and shock geometry #head[\[4\]]. Here the front stays flat and elastic stress contributes to transport. Denote the common traces by $K_*,V_*$ and set
$ Omega(t)=c(frac(P'_2 (t),ell_2)-frac(P'_1 (t),ell_1)), quad Gamma(t)=c(P'_2 (t)-P'_1 (t)). $
The curl has only a $y$ component $omega=-partial_x V$. The tangential velocity is continuous, so its weak curl has no sheet on the shock. On either trace $tau omega=Omega$, giving $omega_+=r omega_-$. We specify a current explicitly, since adding a solenoidal flux can alter local transport diagnostics #head[\[5\]].

#lead[Theorem 4. Transmission and inverse.][The space-time current
$ J=(omega, v_x omega+tau partial_x sigma_(z x),0,0)=(-partial_x V,partial_t V,0,0) $
has weak divergence zero. Its signed normal flux is $Gamma=V'_*$ on both sides. For any continuous pair $(Omega,Gamma)$ and any specified $(K_*,V_*)$ at $t_0$, there is exactly one pair of wave profiles in Section 4 realizing these data.]

#proof[The momentum equation yields the second formula for $J$. Its two scalar derivatives need only be continuous on each side. For a direct weak proof write $J$ as the sum of two currents
$ tau^(-1) w_i (xi_i) (1,D+tau ell_i,0,0),
  quad w_1=-c P'_1 /ell_1, quad w_2=c P'_2 /ell_2. $
Along a ray of speed $D+tau ell_i$, $xi_i$ is constant. Integrating the test derivative along rays leaves the same normal flux $ell_i w_i (t)$ on either side. Their sum is $Gamma$. The advective contribution is $m Omega$ and the elastic contribution is $Gamma-m Omega$.

To invert, first integrate
$ V'_*=Gamma, quad k K'_*=(m^2-k)Omega-m Gamma $
from $t_0$ with the prescribed constants. Set $P_1=(K_*-V_* /c)/2$ and $P_2=(K_*+V_* /c)/2$. Differentiation verifies both data. The two initial values fix the integration constants and hence the profiles.]

For example, fixing $Omega$ alone leaves $Gamma$ free. If $Gamma=m Omega$, elastic stress contributes nothing to the normal vorticity flux. If $Gamma=0$ with the same incident curl, the elastic contribution exactly offsets advection. Either choice is possible with the same starting velocity and tilt. Section 7 gives examples with bounded amplitudes.

== The mechanical power passes through

Subtract the unsheared normal energy flux from the total. On the front the increment is
$ m (k K_*^2+V_*^2)/2 - k K_* V_* = k (ell_1 P_1^2+ell_2 P_2^2)>=0. $
Its jump is zero, and its current is separately conserved. The added lab-frame energy density is $rho(k K^2+V^2)/2$. Its downstream trace is $r$ times the upstream trace, even though the transmitted power agrees. The normal caloric flux is unchanged. A large wave power therefore need not add any heat in this material.

#linebreak-section(7)[A pulse with and without net transmission]

Fix $epsilon>0$, a nonzero signed peak $Omega_0$ and an encounter time $t_0$. With $u=t-t_0$, define two profile pairs as follows.

#tbl((1.1fr,2.7fr,1.2fr),
  [Experiment], [Signals on the front], [Normal flux],
  [Balanced], [$P_1=P_2=epsilon/2 tanh(((m^2-k)Omega_0 u)/(k epsilon))$], [$0$],
  [Passing], [$P_1=epsilon/4$, $P_2=epsilon/4+epsilon/2 tanh((2 ell_2 Omega_0 u)/(c epsilon))$], [$ell_2 Omega$],
)
#caption[Table 3.][In either row $Omega=frac(Omega_0,cosh^2 w)$, where $w$ is the argument of the corresponding hyperbolic tangent. The two peaks coincide. Their widths can differ.]

In the balanced case the elastic contribution cancels advection even though the vorticity on the front never vanishes. In the passing case $abs(K)<epsilon$ and $abs(V)<c epsilon/2$ throughout. With the speed chosen in Section 5, the upstream laboratory Mach number lies in $[L,L+epsilon/6)$ and equals $L$ at the encounter. The peak follows the slow ray $x-D t=tau ell_2 (t-t_0)$, changing from $Omega_0$ to $r Omega_0$.

#{
  set text(size:9.7pt)
  let X(u)=283pt+39pt*u
  let Y(t)=76pt-58pt*t
  let seg(a,b,col,width)=place(top+left,line(start:a,end:b,stroke:width+col))
  let txt(u,t,s,col)=place(top+left,dx:X(u),dy:Y(t),text(fill:col,s))
  box(width:100%,height:166pt)[
    #for t in (-1,0,1) {
      seg((X(-6.25),Y(t)),(X(3.35),Y(t)),rule,.55pt)
      txt(-6.88,t+.08,if t==-1 [−1] else [#t],grey)
    }
    #for u in (-6,-4,-2,0,2,3) {
      seg((X(u),Y(-1)),(X(u),Y(1)),if u==0 {ink}else{rule},if u==0 {1.2pt}else{.55pt})
      txt(u - .12,-1.08,if u < 0 [−#calc.abs(u)] else [#u],grey)
    }
    #for (ell,col) in ((6,teal),(4,rust)){
      seg((X(-ell),Y(-1)),(X(0),Y(0)),col,1.6pt)
      seg((X(0),Y(0)),(X(ell/2),Y(1)),col,1.6pt)
    }
    #place(top+left,dx:X(0)-3pt,dy:Y(0)-3pt,circle(radius:3pt,fill:ink))
    #txt(-6.93,1.28,[$t$],ink)
    #txt(-5.95,.81,[#strong[Upstream]],grey)
    #txt(-1.08,.91,[Shock],ink)
    #txt(.30,-.42,[#strong[Downstream]],grey)
    #txt(-5.61,-.38,[#strong[Fast ray]],teal)
    #txt(-2.3,-.76,[#strong[Slow peak]],rust)
    #txt(-3.92,-1.37,[Distance from the shock $x-D t$],ink)
  ]
}
#caption[Figure 1.][For $m=5$, $c=1$, $r=2$ and $t_0=0$, the slow speed relative to the shock drops from 4 to 2. The fast characteristic changes from 6 to 3. Only the slow signal varies in the passing experiment.]

== A check with exact numbers

Take $c=B=epsilon=Omega_0=1$, $M=5/3$ and $L=0$. Then $D=-5$, $g=1$. At the origin the passing pair gives $K_*=1/2$, $V_*=0$, $omega_-=1$, $omega_+=2$ and $Gamma=4$. The excess power is $5/8$ on both sides. The flux 4 splits into 5 advective units and $-1$ elastic unit. On the unit box in $(t,y,z)$, the mass crossing is 5. The nominal caloric input is $25=20+5$, and the potential-vorticity source integrated over this box is positive.

#tbl((2.1fr,1fr,1fr,1fr),
  [Trace at the encounter], [Upstream], [Downstream], [Jump],
  [Mass density], [1], [2], [1],
  [Mechanical energy density added by shear], [$1/8$], [$1/4$], [$1/8$],
  [Normal power added by shear], [$5/8$], [$5/8$], [0],
  [Signed vorticity flux], [4], [4], [0],
)
#caption[Table 4.][Compression raises both densities. Normal fluxes account for the motion of the front.]

#linebreak-section(8)[A second way to recover the flux]

On each smooth side define the specific potential vorticity $q=tau (nabla times v) dot nabla s=tau omega s'(y)$. All traces below use one-sided gradients. We define no product between a surface delta and a discontinuous state. Write $R(y)=[s](y)$. Since $f'<0$,
$ s'_-=f'/f, quad s'_+=f'/(1+f), quad R'=-f'/(f(1+f))>0. $

#lead[Proposition 5. Attenuation and production.][For $Omega!=0$ on the front,
$ 1/5<q_+/q_-=f/(1+f)<1/3, quad theta_+ q_+=theta_- q_-. $
The four-divergences of the piecewise currents $s' J$ and $theta s' J$ are respectively $Gamma(t) R'(y) delta_D$ and zero.]

#proof[The traces are $q_± =Omega s'_±$. Thus the two factors that control amplification of raw curl, $tau$ and $1/tau$, cancel in $q$. The weighted current $s' J$ has density $rho q$. Each carrier in Theorem 4 stays at constant $y$ and $z$, so weighting it by a continuous function of $y$ preserves its bulk balance. Its flux jump contributes $R'$ times its normal flux. Summing gives the stated surface source. Since $theta_± s'_±=g f'$ on both sides, the temperature-weighted current has no flux jump.]

For a box $[t_0,t_1] times [a,b] times [d,e]$ on the front, integration of this source gives
$ (V_* (t_1)-V_* (t_0)) (R(b)-R(a))(e-d). $
For $a<b$ and $d<e$, vanishing of the integral is equivalent to equality of the endpoint velocities. For the passing pulse and $t_1>t_0$ its sign is that of $Omega_0$. The balanced pulse gives zero on every box, despite strict entropy production.

== Oriented histories and an apparent heat measurement

Consider the integral from an anchor $t_0$ to a variable $t$, with orientation reversed for $t<t_0$. For any $C^1$ history $h$ with $h(t_0)=0$, the required flux is
$ Gamma(t)=frac(h' (t),(R(b)-R(a))(e-d)). $
Theorem 4 now recovers the unique profiles from this history, incident curl and two initial values. This inversion uses an exact derivative. It has no noise guarantee.

In the specimen, $f(ln 32)=3/8$. The transmitted fraction of potential vorticity at this location is $3/11$, despite a twofold increase in ordinary vorticity. Weighting by temperature compensates exactly, since the temperature increases from $3/8$ to $11/8$. This example also illustrates why a change in potential vorticity alone is an unreliable heat measurement.

The trace ratio itself suggests the heat estimate
$ H_("PV")=m theta_- (q_-/q_+-1)=m g=H_0 quad (Omega!=0). $
It works for the nominal material. The next section isolates precisely the constitutive information that the observed ratio omits.

#linebreak-section(9)[A state the shock skips]

Adopt the convention of subtracting an isentropic compression to the final density, as in gas shock diagnostics #head[\[6\]]. The work refers to the caloric potential, with elastic storage treated separately. Fix $c,B$ once. Allow any smooth potential $G$ on $tau>0$ with $-G_tau>0$, $G_s>0$ and positive definite Hessian. Require equality to $U_0$ on a neighborhood of each point of the closed calibration set
$ cal(C) = {(tau,s) : 2k(1-tau)^3 <= B exp(s) tau^2}. $
The formalization uses total functions. It requires neighborhood agreement even on the nonphysical part of this set. Only positive volumes enter the motion. At $tau=1/r$ the threshold is $B exp s=g$. Thus both actual traces belong to $cal(C)$ for every compression, while $X_M (y)=(1/r,s_-(y))$ lies strictly outside.

#{
  set text(size:9.6pt)
  let X(u)=53pt+656pt*(u - .46)
  let Y(v)=135pt-78pt*v
  let seg(a,b,col,width)=place(top+left,line(start:a,end:b,stroke:width+col))
  let txt(u,v,s,col)=place(top+left,dx:X(u),dy:Y(v),text(fill:col,s))
  let threshold(u)=2*calc.pow(1-u,3)/(u*u)
  box(width:100%,height:170pt)[
    #txt(.403,1.71,[$B exp s$],ink)
    #for (v,s) in ((0,[0]),(.375,[3/8]),(1,[1]),(1.375,[11/8])) {
      seg((X(.46),Y(v)),(X(1),Y(v)),rule,.5pt)
      txt(.414,v+.067,s,grey)
    }
    #for (u,s) in ((.5,[1/2]),(.75,[3/4]),(1,[1])) {
      seg((X(u),Y(0)),(X(u),Y(1.50)),rule,.5pt)
      txt(u - .008,-.075,s,grey)
    }
    #for i in range(140) {
      let u=.46+.54*i/140
      let v=.46+.54*(i+1)/140
      seg((X(u),Y(threshold(u))),(X(v),Y(threshold(v))),teal,1.3pt)
    }
    #seg((X(.50),Y(.375)),(X(1),Y(.375)),rust,1.3pt)
    #seg((X(.50),Y(.375)),(X(.50),Y(1.375)),rust,1.3pt)
    #for (u,v,col) in ((.50,.375,rust),(.50,1.375,ink),(1,.375,ink),(.50,1,teal)) {
      place(top+left,dx:X(u)-3pt,dy:Y(v)-3pt,circle(radius:3pt,fill:col))
    }
    #txt(.513,1.57,[Downstream],ink)
    #txt(.524,1.11,[Anchor],teal)
    #txt(.615,.99,[#strong[Calibrated region] $cal(C)$],teal)
    #txt(.785,.66,[Isentropic comparison],rust)
    #txt(.468,.24,[Skipped state],rust)
    #txt(.918,.24,[Upstream],ink)
    #txt(.666,-.26,[Specific volume $tau$],ink)
  ]
}
#caption[Figure 2.][The specimen at $y=ln 32$. The ordinate is the nominal temperature coordinate, which need not equal the true temperature outside $cal(C)$. The red segments show the two energy differences used for accounting. The motion jumps directly between the black points.]

#lead[Proposition 6. Material dependence.][Each such $G$ is admissible simultaneously for all compressive Mach numbers, speeds and wave profiles. With $Delta G=G-U_0$, its rates are
$ W_G=W_0+m Delta G(X_M (y)), quad H_G=H_0-m Delta G(X_M (y)). $]

#proof[Take $m$ times the energy difference from upstream to $X_M$ at fixed entropy, then from $X_M$ to downstream at fixed volume. Both are positive by the derivative signs. Agreement near the endpoints preserves their values and derivatives, all weak rows, the axial symbol and the motion. The changes at the intermediate state have opposite signs. Their sum is always $cal(I)$.]

The calibration set is an assumption about the available material information. It contains more than the two observed traces at one compression. Even with this extra knowledge, the value at the skipped state can vary. Fixing the entire equation of state would remove this particular ambiguity.

#linebreak-section(10)[Which readings determine another?]

A sensor is a nonnegative, measurable, locally bounded function $phi$ of compact support in space-time. Its pointwise values on the front matter. Push the measure $m phi(t,D t,y,z) dif t dif y dif z$ forward by $(t,y,z) mapsto X_M (y)$, obtaining $mu_phi$. This finite measure is diffuse in entropy. The preimage of a singleton has at most one $y$, by strict monotonicity. Thus it has zero measure. A gauge subtracts two such sensor readings. For its signed measure $nu=mu_(phi_1)-mu_(phi_2)$, the change of heat from nominal is
$ -integral Delta G dif nu. $

A campaign may inspect the germ of $G$ at a chosen thermodynamic point, or choose a shock, waves and gauge for one scalar heat trial. The germ records the function up to equality on some neighborhood. Each choice may depend on earlier answers. Each path ends in finitely many steps, with no common bound on depth required. Use the actual path under $U_0$. Equality of transcripts means agreement on just these trials and germs, by induction on the decision tree.

#lead[Theorem 7. Identification at the nominal transcript.][Remove $cal(C)$ and the inspected points from $tau>0$ to obtain the open region $O$. A target gauge at $M$ is determined among compatible laws exactly when its signed measure restricted to $O$ belongs to the real span of the restricted trial measures at this same $M$. A point heat is determined exactly when its skipped point was inspected.]

#proof[The integral formula proves sufficiency for gauges. Necessity uses linear functionals on smooth compactly supported perturbations in $O$. If the target vanished on the joint kernel of the trial functionals, it would factor through their finite-dimensional image and hence be a linear combination. Testing on smooth functions separates finite signed measures on the open set. Thus failure of the span test gives a perturbation preserving the readings and changing the target.

Other tested Mach numbers have distinct volumes $1/r$. A smooth cutoff localizes the perturbation to the target volume with value one there and vanishes on all other tested columns. Small multiples preserve the strict material inequalities by compact support. Germs are unchanged. Point evaluations introduce Dirac masses, linearly independent at distinct uninspected states modulo diffuse measures. The same argument allows arbitrary sufficiently small simultaneous offsets at finitely many such points. Inspection fixes the value directly.]

For $Omega!=0$, this is exactly the criterion for $H_("PV")$ to be right for every compatible law. Even a campaign measuring many bands exactly can miss an uninspected point.

For example, knowing the heat over $[0,2]$ and over $[0,1]$ determines that over $[1,2]$ by subtraction. The shared endpoint carries no mass. Even together they leave the density at $y=1$ undetermined.

#slot[Full material scans.][A separate unsheared experiment allows point germs and scans of all germs along a fixed volume, with no heat trials. A positive-width band is identified exactly when the volume $1/r$ was scanned. Otherwise a localized perturbation avoids every scanned volume and inspected point. For distinct target compressions, one scan per volume is necessary and sufficient.]

#linebreak-section(11)[Counting trials and bounding unavoidable error]

Take a finite list of distinct incident Mach numbers. At each, select $n_i$ pairwise disjoint closed transverse bands of positive length. Use unit windows in $t,z$, so a band $[a,b]$ reports $integral_a^b H_G (y) dif y$.

#lead[Corollary 8. Exact trial cost.][The least number of scalar heat trials on the nominal path determining every requested band is $sum_i n_i$, even with adaptive choices and any finite number of germ inspections.]

#proof[Each band contributes a nonzero measure on its own entropy interval. Removing finitely many inspected points removes no mass. At each Mach number the remaining band measures are independent by disjointness, so Theorem 7 requires at least $n_i$ trials there. Summation gives the lower bound. Direct measurement of each target attains it, with arbitrary waves and no inspections.]

== A single pair of laws for an interval of compressions

#lead[Theorem 9. Indistinguishable materials.][Given any campaign and $1<=l<u$, there exist a nondegenerate closed interval $I subset (l,u)$, a number $delta>0$ and two compatible laws $G_±$ with the nominal transcript. For every $M in I$ and every $y$,
$ H_(G_±)=H_0 ∓ m delta, quad W_(G_±)=W_0 ± m delta. $
All derivatives of positive order of both laws at $X_M (y)$ agree with the nominal ones. The pair is shared by all waves and speeds.]

#proof[Choose $I$ away from the finite list of trial and inspection volumes, using strict monotonicity of $1/r$ in $M$. Over $I$, include in the skipped set even the limits $f=1/4,1/2$. The resulting compact set lies strictly outside $cal(C)$ in the physical domain. Take a smooth compactly supported function there, equal to one near that compact set and zero near all tested columns. Adding and subtracting $delta$ times this function preserves admissibility for sufficiently small $delta$. The constant offset has zero derivatives locally. Apply Proposition 6 and replay the nominal choices.]

For any returned number $z$ the worst absolute point error for this pair is exactly
$ max_± abs(z-H_(G_±))=abs(z-H_0)+m delta>3c delta. $
For a band, multiply both $H_0$ and $m delta$ on the right by $b-a$. The unique optimal point estimate for this pair is $H_0$, hence the potential-vorticity estimate where defined. The pair gives a lower bound for the entire class. The size of $delta$ depends on the campaign and interval. No universal positive resolution limit follows.

#lead[Why derivatives can fail.][On the skipped states the two laws differ by a constant. A germ inspection there would see the constant. A thermometer reads a derivative and cannot see it locally. Section 12 instead samples a path from these states to a point where the energy is calibrated.]

#linebreak-section(12)[One temperature table for the entire front]

Fix the compression. Suppose that one can prepare material at volume $1/r$ and prescribed entropy and measure $G_s$ there. These are additional material tests. Write
$ s_*=ln(g/B), quad e(s)=G(1/r,s)/g, quad T(s)=e'(s)=frac(G_s (1/r,s),g). $
Calibration gives $T(s_*)=1$. Strict convexity and the temperature sign give $0<T(s)<1$ below $s_*$. Let $h(y)=frac(H_G (y),H_0)$. Since $s_-=s_*+ln f$,
$ h(y)=f(y)+e(s_*)-e(s_-)>1/4. $
Indeed the step from $s_*$ to $s_+$ is calibrated and contributes exactly $f$ to $h$. The uncalibrated part has length at most $ln 4$ in entropy.

The identity does not require the energy value at the skipped point as input. The derivative samples below enclose the energy increment, using the known location of a calibration anchor. Only the temperature is uncertain. The parameters, entropy coordinates and front profile are assumed known.

== A clipped quadrature rule

Take $n$ readings at the interior grid sites
$ Delta=frac(ln 4,n+1), quad s_i=s_*-ln 4+i Delta, quad 1<=i<=n. $
Use normalized readings $p_i$ with $abs(p_i-T(s_i))<=eta$, $eta>=0$. Pad the table with $p_0=0$ and $p_(n+1)=1$. Zero is a lower bound at the first node. It requires no measurement. At each $y$ use the same readings, changing only the integration lengths,
$ u_i=max(s_-,s_i), quad d_i=u_(i+1)-u_i,
   quad hat(h)(y)=f(y)+sum_(i=0)^n d_i frac(p_i+p_(i+1),2). $

#lead[Theorem 10. Point error.][For every admissible material and every $y$, put $hat(H)=H_0 hat(h)$ and $beta=Delta/2+eta ln 4$. Then
$ abs(hat(H)-H_G)<=H_0 beta, quad abs(hat(H)-H_G)<4 beta H_G. $
The estimate $cal(I)-hat(H)$ has the same absolute error for work.]

#proof[Let $p_i^0$ denote the padded exact readings. Increasing temperature implies
$ d_i p_i^0 <= e(u_(i+1))-e(u_i) <= d_i p_(i+1)^0. $
This also holds for the partly covered cell, since its original left endpoint is below the integration start. The midpoint error is at most $d_i (p_(i+1)^0-p_i^0)/2$. Each length is at most $Delta$, so telescoping gives $Delta/2$. Measurement errors add at most $eta sum_i d_i<=eta ln 4$. Use $h>1/4$ for the relative result and Proposition 6 for work.]

#caption[Example.][At the nominal state of Figure 2, with $n=3$, the readings are $sqrt(2)/4$, $1/2$, $sqrt(2)/2$. The four lengths are $0$, $ln(4/3)$, $Delta$, $Delta$. Direct substitution gives $hat(H) approx 5.014$ versus 5, within the absolute allowance $frac(5 ln 4,8) approx 0.866$. The decimals illustrate the formula.]

#slot[If only one location matters.][A grid tailored to $y$ can instead divide the interval $[s_-,s_*]$ into $n+1$ equal parts of length $d$. The corresponding midpoint calculation gives the sharper absolute bound $H_0 d (1/2+n eta)$. Its interior measurements depend on $y$.]

#linebreak-section(13)[All transverse bands from the same readings]

For $a<b$ let $H_(a b)=integral_a^b H_G (y) dif y$. On $N+1$ equal subintervals of $[a,b]$, use the composite trapezoidal rule on the point estimates $hat(H)$ from Section 12. Denote the result by $Z$. No further temperatures are required.

#lead[Theorem 11. Band error.][Let $B_(n N)=beta+frac(1/4+ln 2,2(N+1))$. Then
$ abs(Z-H_(a b))<(b-a)H_0 B_(n N), quad abs(Z-H_(a b))<4 B_(n N) H_(a b). $
For integrated work, $(b-a) cal(I)-Z$ has the same absolute error. These bounds hold simultaneously for all positive widths and every pair of waves at this compression.]

#proof[The function $h$ need not be monotone. However $V(y)=h(y)-2f(y)$ controls its increments. For $a<=b$, put $d=f(a)-f(b)$ and $j=e(s_-(a))-e(s_-(b))$. Then $d,j>=0$, so
$ abs(h(b)-h(a))=abs(j-d)<=j+d=V(b)-V(a). $
Moreover $d<1/4$ and $j<=s_-(a)-s_-(b)<ln 2$ because $T<=1$ on this path. On any grid cell the distance of $h$ from the mean of its endpoint values is at most half the increase of $V$ there. Integrate and telescope. This is the bounded variation estimate behind the trapezoidal rule #head[\[7\]]. Theorem 10 contributes at most $(b-a) H_0 beta$ through the nonnegative quadrature weights. Finally $H_(a b)>(b-a)H_0/4$.]

== Sufficient counts for a requested relative error

Take $N=n$. At normalized error $eta$ and requested tolerance $epsilon>4 eta ln 4$, it suffices to use
$ n>=ceil(frac(2(ln 4+1/4+ln 2),epsilon-4 eta ln 4)). $

#tbl((1.45fr,1fr,1fr,1.3fr,1.25fr),
  [Error per reading], [Readings], [Cells in $y$], [Point bound], [Band bound],
  [$0$], [466], [467], [0.5938%], [0.9977%],
  [$g/1000$], [1,047], [1,048], [0.8191%], [0.9991%],
)
#caption[Table 5.][Percentages shown rounded upward to four decimals. Lean proves the strict bound of less than 1% in both rows for every point and band, using $ln 2<52/75$. The argument gives sufficient counts without proving optimality.]

To verify the rule, combine the two terms of the error bound,
$ 4 B_(n n)=frac(2(ln 4+1/4+ln 2),n+1)+4 eta ln 4. $
The extra one in the denominator makes the result strict at the displayed threshold. In the second row, the temperature term alone accounts for about 0.555% of the heat. Increasing the number of spatial cells cannot reduce this term.

== What the guarantee assumes

A sensor at each of the prescribed states may err in either direction. Errors need not be independent or unbiased. Reusing the table at many positions introduces no extra cumulative factor, because the spatial weights add up to the width of the band. A different compression generally requires a different table.

The absolute temperature tolerance scales with $g$, which vanishes cubically as $M$ approaches one. A fixed instrumental resolution therefore poses a practical limit in weak shocks. The theorem assumes exact grid placement and real arithmetic.

#linebreak-section(14)[Verification and scope of the evidence]

The proof uses Lean 4.19.0 and the pinned mathlib revision in the repository. From `research/`, install the Python package `typst==0.15.2` and use the following commands.

```sh
python3 -B verify.py diffuse --keep
python3 -B check_records.py
python3 -B typeset.py diffuse
```

The first command compiles the dependency closure and replays the proofs. The second checks the saved records against the source tree. The last typesets this paper with embedded fonts.

The entry module is `ImpactDiffuseFrontShear`. In `records/diffuse/` the file `claims.tsv` maps statements to declarations checked with `#print axioms`. The receipt `audit.txt` includes the source fingerprint. The 130 modules with prefix `ImpactDiffuseFront` contain 782 named declarations under this check. Including dependencies, the audit and kernel replay agree on 382 modules and 4,994 theorems, including generated declarations. Of these, 2,969 have source checks. The axiom set is `propext`, `Classical.choice` and `Quot.sound`.

#tbl((1.4fr,2.6fr),
  [Result], [Selected declarations in the shear namespace],
  [Motion and waves], [`crossing_once`, `all_mach`, `passing_front`],
  [Current and history], [`passage_law`, `box_source`, `reconstruct`],
  [Observations], [`detector_iff`, `proxy_iff`, `campaign_bound`],
  [Thermal uncertainty], [`indistinguishable_interval`, `point_risk`],
  [Calibration], [`table_all`, `one_percent_exact`, `one_percent_noisy`],
)

The formal statements concern an explicit solution family and an inverse problem over smooth potentials. They leave open interacting curved shocks, three-dimensional vortex structures, free interfaces, simultaneous solid–gas–liquid dynamics and error bounds for a discretized evolution. In particular the temperature guarantee does not bound numerical heating or solver error. The illustrations and explanatory text are outside the kernel check.

== References

#tight[
#ref(1)[C. Christoforou, M. Galanopoulou and A. E. Tzavaras (2018). #link("https://arxiv.org/pdf/1808.08382")[Measure-valued solutions for the equations of polyconvex adiabatic thermoelasticity]. Sections 1–2.]
#ref(2)[R. G. Plaza and F. Vallejo. #link("https://arxiv.org/pdf/2011.06140")[Stability of classical shock fronts for compressible hyperelastic materials of Hadamard type]. arXiv:2011.06140, version 2 (2022), Eq. (1.1) and Section 5.]
#ref(3)[M. Destrade and G. Saccomandi (2005). #link("https://arxiv.org/pdf/1304.6265")[Finite amplitude elastic waves propagating in compressible solids]. _Physical Review E_ 72, 016620, Section 4.1.]
#ref(4)[N. K.-R. Kevlahan (1997). #link("https://doi.org/10.1017/S0022112097005752")[The vorticity jump across a shock in a non-uniform flow]. _Journal of Fluid Mechanics_ 341, 371–384.]
#ref(5)[P. R. Bannon, J. Schmidli and C. Schär (2003). #link("https://journals.ametsoc.org/view/journals/atsc/60/23/1520-0469_2003_060_2917_opvfv_2.0.co_2.xml")[On potential vorticity flux vectors]. _Journal of the Atmospheric Sciences_ 60, 2917–2921.]
#ref(6)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/pdf/astro-ph/0305164#page=9")[Cosmological shock waves and their role in the large scale structure of the universe]. _Astrophysical Journal_ 593, 599–610, Eq. (3).]
#ref(7)[S. S. Dragomir. #link("https://rgmia.org/papers/v14/v14a14.pdf")[Approximating the Riemann–Stieltjes integral by a trapezoidal quadrature rule with applications]. RGMIA 14, article 14, Theorems 1–2.]
]
#mini[AI assisted research, implementation, proof development and writing. Priority has not been established.]
