#import "style.typ": *
#show: paper.with(
  id: "WP 24",
  title: "What five heat totals cannot reveal",
  short: "Shocks, shear and the limits of heat measurements",
  date: "29 December 2026",
)
#set text(size:11.9pt)
#set par(leading:7.7pt,spacing:10.4pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let theorem(title,body)=lead(title,body)
#label[Abstract] \
We construct three-dimensional fields with a gas shock, a sliding material interface, viscous shear in a fluid and an elastic solid, and drag between two further phases. Each of the five heat integrals is positive. Even their exact values, supplemented by finitely many exact shock heat readings and an arbitrarily accurate image, leave the central incident vorticity unbounded. In a second experiment, we compute the sharp error in the five integrals before and after one temperature reading. We prove both results in Lean, together with a thermal balance on moving graph domains. The same results hold with heat exchange connecting all phases when individual boundary heat fluxes can vary.

= 1#h(.65em)A shock that conceals shear

In the plane shear family of Section 4 set $gamma=M=2$, with $M$ the normal Mach number relative to the shock. At transverse coordinate $y$, take upstream sound speed $a(y)>0$, pressure $1/2$ and density $1/a(y)^2$. Shock heating per unit area and time is $H(y)=a(y)/2$, while incident vorticity is $omega_3(y)=-2a'(y)$. The conductive heat flux at this shock is zero. Values and slopes answer different questions.

#{
  set text(size:9.6pt)
  let X(u)=35pt+397pt*u
  let Y(v)=84pt-780pt*(v - .50)
  let curve(y)=.5+.06*calc.sin(8*calc.pi*y*1rad)
  box(width:100%,height:166pt)[
    #place(top+left,head[Shock heating per unit area])
    #place(top+left,dx:214pt,text(fill:teal,weight:"bold")[Uniform flow])
    #place(top+left,dx:314pt,text(fill:rust,weight:"bold")[Sheared flow])
    #for (v,s) in ((.44,[0.44]),(.50,[0.50]),(.56,[0.56])){
      place(top+left,dx:4pt,dy:Y(v)-5pt,text(fill:grey,s))
      place(top+left,line(start:(X(0),Y(v)),end:(X(1),Y(v)),stroke:.5pt+rule))
    }
    #for (y,s) in ((0,[0]),(.25,[¼]),(.50,[½]),(.75,[¾]),(1,[1])){
      place(top+left,dx:X(y)-3pt,dy:137pt,text(fill:grey,s))
      place(top+left,line(start:(X(y),23pt),end:(X(y),135pt),stroke:.5pt+rule))
    }
    #place(top+left,line(start:(X(0),Y(.5)),end:(X(1),Y(.5)),stroke:1.65pt+teal))
    #for i in range(240) {
      let y=i/240
      let z=(i+1)/240
      place(top+left,line(start:(X(y),Y(curve(y))),end:(X(z),Y(curve(z))),stroke:1.65pt+rust))
    }
    #for i in range(5){
      place(top+left,dx:X(i/4)-3pt,dy:Y(.5)-3pt,circle(radius:3pt,fill:ink))
    }
    #place(top+left,dx:164pt,dy:152pt,text(fill:grey)[Transverse coordinate $y$])
  ]
}
#caption[Figure 1.][The five stations agree. The heating integrals both equal $1/2$. At the central station the incident vorticities are $0$ and $-1.92 pi$. The illustrative profile is $a=1+0.12 sin(8 pi y)$. Section 6 treats arbitrary finite station sets.]

#theorem[Main result.][Fix any $gamma>1$, $M>1$, any finite set of transverse stations, a tolerance $epsilon>0$ and any signed vorticity $Omega$. There is a solution in the family of Section 5 matching all five heat integrals of a flat profile, matching its shock heat at the stations and the midpoint, and differing in shock heat by less than $epsilon$ everywhere. Its upstream vorticity at the midpoint is $Omega$.]

#tbl((1.55fr,1.6fr,1.1fr),
  [Known data], [Unknown], [Sharp result],
  [Five heats and point samples], [Midpoint vorticity], [Unbounded],
  [Aggregate currents, Section 7], [Five heat integrals], [$r-l$],
  [Same and one thermometer], [Five heat integrals], [$min(r-l,2 delta/t)$],
)
#mini[This is an inverse problem for explicit solutions. General evolution from arbitrary data, shock selection, interface regularity and priority of discovery remain outside the claim.]

#linebreak-section(2)[From the field equations to thermal energy]

Let $z=(t,x)$ with $x in RR^3$. Each member of a finite population has density $rho>0$, velocity $v$, pressure $p$, specific thermal energy $e$, temperature $theta$, heat flux $q$ and a transported matrix $F$. Set $G=nabla v$, $D=(G+G^T)/2$, $K=abs(v)^2/2$. For a differentiable specific energy $W(F)$ with gradient $P$, choose the stress
$ sigma=-p I+rho P F^T + 2 mu D + zeta "tr"(G) I, quad mu,zeta >= 0. $
The viscous power $V=2 mu D:D+zeta ("tr" G)^2$ is nonnegative. Rigid spin makes no contribution. We use a material label to count $V$ separately in fluids and solids. A fluid can take $W=P=0$. An elastic example uses $W=G_0 norm(F^T F-I)^2/4$ with the Frobenius norm and $G_0>0$. It is objective and isotropic. For $F=I+t e_1 ⊗ e_2$, the determinant stays one and $W=G_0(2t^2+t^4)/4$.

== Conservative equations and transport

Use $cal(D)$ for the four-divergence of a current written as (density, spatial flux). Define the mass current $m=(rho,rho v)$, the thermal current $U=m e+(0,q)$ and
$ J_i=m v_i-(0,sigma_(i ast)), quad
 E=U + m (K+W) - (0,sigma^T v). $
Suppress the phase index in the system imposed on every smooth piece,
$ cal(D) m=0, quad cal(D) J_i=-f_i, quad cal(D) E=s, quad
 rho (partial_t+v dot nabla) F=rho G F. $
Here $f$ is positive resistance. In $(L_k a)_i=sum_j k_(i j)(a_i-a_j)$, the indices now label phases. With symmetric nonnegative weights $k,h$ we choose
$ f_i=(L_k v)_i, quad s_i= -(L_k abs(v)^2)_i/2 - (L_h theta)_i. $
The phase sums of resistance and energy exchange vanish. Thermal exchange moves energy between phases. The local drag heat is $d_i=sum_j k_(i j) abs(v_i-v_j)^2/2$.

#theorem[Theorem 1. Bulk identity.][For differentiable fields as in #mono[Regular] satisfying these equations, $cal(D) U_i=-p_i "tr" G_i+V_i+d_i-(L_h theta)_i$. The system supplies no separate equation for this thermal balance.]

#proof[Use $E=U+m(W-K)+sum_i v_i J_i$ with spatial indices. Apply the product rule in each of the four coordinate directions and use $P:(G F)=(P F^T):G$. This cancels stored elastic power. The graph identity $v_i dot f_i-(L_k abs(v)^2)_i/2=d_i$ gives the result. For inexact fields, add the signed term
$ R_E - v dot R_J + (K-W) R_m - P:R_F, $
where each residual is the left side minus the right side of its field equation, including the factor $rho$ in $R_F$.]

#slot[Volume compatibility.][Along differentiable material paths satisfying the transport law, $(dif slash dif t) det F="tr"(G) det F$. Combining this with continuity gives constancy of $rho det F$. The determinant identity does not divide by the determinant. Positive initial orientation propagates between endpoints of positive density under the stated path hypotheses.]

#mini[The general balance admits closures through supplied fields. A constitutive temperature law, volume fractions, deformation compatibility and a Clausius–Duhem theorem would require additional hypotheses. The determinant transport calculation concerns smooth material paths.]

#linebreak-section(3)[Curved moving charts and material surfaces]

Take a four-dimensional reference box. Move it by
$ X(z)=z+h(z) e_n, quad J=1+partial_n h>0, $
where $n$ is any spatial coordinate, time is unchanged and $h$ is $C^2$. Nonlinear dependence on the normal coordinate lets the two faces move independently. For a physical current $C$ define its pullback
$ tilde(C)_k = J C_k compose X - delta_(k n) sum_j partial_j h (C_j compose X). $
#slot[Local geometry.][The chain rule gives $cal(D) tilde(C) = J(cal(D) C) compose X$. Terms with second derivatives cancel by $partial_k partial_n h=partial_n partial_k h$. On a normal cap the pulled flux is $N dot C_("space")-partial_t h C_0$ evaluated at $X$, with $N=J e_n - nabla_x h$. Both traces must match a common position, $N=A nu$ and $partial_t h=A s$, with $A>0$, unit normal $nu$ and normal speed $s$.]

== Two laws on internal faces

Write $[g]=g_R-g_L$. Across an adiabatic inviscid gas front, mass, momentum and total energy satisfy the moving Rankine–Hugoniot relations for a single stiffened-gas law. Pressure in the trace data is $p+p_infinity>0$. Orient mass flux $j$ upstream to downstream. With $e_*$ the specific energy reached by isentropic compression to downstream density, use
$ C_s = j (e_* - e_"up"), quad H = j (e_"down" - e_*) >= 0. $
Then $C_s+H$ is the thermal flux jump with the given normal. Reversing orientation changes both normal and side order. The result uses the admissibility criterion in #mono[FrontHeat]. The split selects a specified thermodynamic path [1].

Across a material interface, $nu dot v_L=nu dot v_R=nu dot w=s$. Put $d=[v]$ and $tau=sigma nu$. The traction jump is $[tau]=gamma_s kappa nu$ with constant tension $gamma_s$ and curvature convention $kappa="div"_Gamma nu$. Tangential traction is $beta d$, $beta>=0$. Surface storage is $gamma_s ("div"_Gamma w_T+kappa s)$ and edge work is $gamma_s "div"_Gamma w_T$. Substituting into the moving total energy balance gives
$ nu dot [q]=[tau dot v]-gamma_s kappa s = beta abs(d)^2. $
Surface work cancels the reversible normal power. This law excludes phase change, surface mass, Marangoni stresses and surface viscosity.

#theorem[Theorem 2. Five contributions.][For a finite column of these charts, let $Delta U$ denote the change in integrated thermal energy, $Phi$ the integrated exterior thermal outflow, and $C$ the volume compression plus integrated $C_s$. Then
$ Delta U+Phi-C=Q_"shock"+Q_"drag"+Q_"fluid"+Q_"solid"+Q_"slip". $
All five terms on the right are nonnegative.]

#proof[Apply the box divergence theorem to the pulled thermal current summed over phases. Integrate each internal jump with weight $A$, then telescope adjacent caps. Unchanged traces contribute zero. #mono[Balance.aggregate] adds finitely many such balances.]

#mini[Traces are tied to the phase fields, including the stresses and heat fluxes. The gas template requires an inviscid stress and zero conductive flux there. The two friction terms live on separate measures. Applying both laws to the same unresolved slip would need a separate modeling justification.]

#linebreak-section(4)[An exact sheared shock at any incident Mach]

Let $gamma>1$, $M>1$ and $s in RR$. The front is $x_1=s t$. Write $y=x_2$ and choose any positive $C^2$ function $a$ on the real line. This is the upstream sound speed. Define the compression ratio and two pressures by
$ r=(gamma+1)M^2/((gamma-1)M^2+2), quad
p_- = 1/gamma, quad p_+ = p_- + (2(M^2-1))/(gamma+1). $

#tbl((1.25fr,1fr,1fr),
  [Ideal-gas field], [Upstream], [Downstream],
  [Density], [$1/a^2$], [$r/a^2$],
  [Velocity along $e_1$], [$s+M a$], [$s+M a/r$],
  [Other components], [Zero], [Zero],
  [Thermal energy per mass], [$p_- a^2/(gamma-1)$], [$p_+ a^2/(r(gamma-1))$],
  [Vorticity along $e_3$], [$-M a'$], [$-M a' slash r$],
)
#caption[Table 1.][The fields depend only on the transverse coordinate. The gas has zero viscosity, zero heat flux, unit heat capacity and no elastic energy. Each branch is continued smoothly to its side of the plane.]

#theorem[Theorem 3. Heat and curl.][These branches satisfy the bulk equations and the admissible shock law. Define
$ C_0 = M p_- (r^(gamma-1)-1)/(gamma-1), quad
A = M(p_+ /r - p_-)/(gamma-1)-C_0. $
Then $A>0$, $C_s=C_0 a(y)$ and $H=A a(y)$. Thus $a=H/A$ and $omega_(3,-)=-M partial_y H/A$.]

#proof[Each diagonal flux derivative vanishes. The pressure on either branch is constant. For velocity $s+b a$, the passive label $F=I+t b a' e_1 ⊗ e_2$ solves the transport equation on that branch. The moving mass flux is $M/a$ and the pressure jump balances the change of normal momentum. Substitution in the total energy flux gives equality. The density ratio is constant, so the isentropic energy increment scales as $a^2$. Multiplication by the mass flux gives the stated factor. Strict positivity follows from the pressure rise and shock admissibility. Differentiating the transverse profile gives the curl relation.]

== What changes with the observer?

The incident normal Mach number relative to the shock equals $M$ at every point. For any target $m>=0$ and specified $y_0$, choose $s=(m-M)a(y_0)$. The upstream laboratory Mach number there equals $m$. A single shift need not set the Mach number at every station. No subsonic compressive shock in its own frame follows from this freedom.

#slot[Example.][At $gamma=M=2$, $r=2$, $p_-=1/2$, $p_+=5/2$, $A=1/2$ and $C_0=1$. The downstream vorticity is half the upstream value. Vorticity jumps in nonuniform flow have a substantial literature [2]. Here we use the linked heat profile to study what can be inferred from measurements.]

#mini[This family describes transverse shear through a plane. It does not describe the evolution of a compact vortex hitting a curved front. The gas label $F$ carries no stress or energy across the discontinuity.]

#linebreak-section(5)[All five heat integrals are positive]

Consider $0<=t<=1$, $-1<=x_1<=1$, $0<=x_2,x_3<=1$. Two translated unit boxes meet at $x_1=0$. We use six labels in four groups. An exact direct sum lemma preserves all phase equations within each group and sets both exchange matrices to zero across groups. All fields use consistent nondimensional units.

#slot[One shocked gas.][Take the branches in Table 1 with $s=0$. Gas mass crosses the stationary plane. Its irreversible heat per area and time is $A a(x_2)$.]

#slot[One conducting fluid label with two traces.][Let $c=0$ on the left and $1$ on the right. Density, pressure, viscosity, conductivity and the interface resistance equal one. Set
$ v=(0,x_1+c,0), quad e=theta=2-x_1^2/2-c x_1, quad q=(x_1+c,0,0). $
Both normal total energy fluxes vanish. The heat flux jump and slip heat are one. The fluid also produces one unit of viscous heat per unit volume and time. The interface is impermeable for this label. Its two traces satisfy the material law in Section 3.]

#slot[Two relaxing fluids.][Give the phases opposite velocities $plus.minus exp(-t)e_1$, unit densities, $p=e=theta=1-exp(-2t)/2$ and pair resistance $1/2$. The two-phase drag heat rate is $2 exp(-2t)$ per unit volume. Equal temperatures make the interphase thermal exchange vanish.]

#slot[A fluid and a deforming solid.][Fix $B>0$ and choose $0<u<B$. Both phases have unit density and pressure, velocity $x_2 e_1$, zero heat flux and $F=I+t e_1 ⊗ e_2$. Their shear viscosities are $u$ and $B-u$. Each has $e=theta=1+mu t$. The solid uses the stored energy of Section 2 with $G_0=1$. Equal velocities eliminate resistance work and the thermal exchange coefficient is zero. Pressure is a supplied field in these two materials.]

#theorem[Theorem 4. Exact coexistence.][The column is valid and its thermal balance closes with all five integrals strictly positive. If $a(y)+a(1-y)=2$, the vector of heats in Section 3 order is
$ Q(u) = (A, 2(1-exp(-2)), 2(1+u), 2(B-u), 1). $]

#proof[The phase equations, including the tensor transport equation, hold separately on each side. The two relaxing and two co-moving phases pass unchanged across the plane. Integrate the two constant viscous rates over volume two. For drag use the current with time component $1-exp(-2t)$ and zero spatial flux. Reflection of the unit face shows that the mean of $a$ is one. The front and material contact use the same normal with their respective mass fluxes.]

#tbl((1.2fr,1fr,1fr,1fr,1fr,1fr),
  [Allocation], [Shock], [Drag], [Fluid], [Solid], [Slip],
  [$u=1$], [$0.5$], [$1.72933$], [$4$], [$4$], [$1$],
  [$u=2$], [$0.5$], [$1.72933$], [$6$], [$2$], [$1$],
)
#caption[Example.][$B=3$, $gamma=M=2$. Both totals equal $11.22933$ to five decimals. Reversible compression is additional and is excluded from these totals.]

#mini[This is an exact superposition with two different laws on the same geometric plane. It tests positivity, assembly and observability. Section 5.1 adds thermal coupling. A gas pressure impulse driving the solid would require further mechanical coupling.]

#linebreak-section("5.1")[Connecting all phases by heat exchange]

A direct sum isolates the four groups. Can heat flow between them while the data in the inverse problems stay unchanged? Assume each phase can also carry an imposed energy flux in the third spatial direction. We give the flux explicitly.

#theorem[Theorem 4a. Connected solutions.][On both sides of the plane, choose the same constant symmetric matrix $K$ with nonnegative entries. Increase the heat exchange coefficients by $x_1^2 K$ and define
$ w_i = x_1^2 sum_j K_(i j) (theta_i - theta_j), quad q_i' = q_i - x_3 w_i e_3. $
All other phase fields stay fixed. These fields satisfy the system, the traces and the five-term balance. Every entry of the integrated balance and every aggregate current in Section 7 stays unchanged. For strictly positive entries of $K$, every phase has a nonzero transfer with some other phase wherever $x_1 != 0$ and $t>=0$.]

#proof[The temperatures are differentiable on both extensions and independent of $x_3$. The change in total energy divergence for label $i$ equals $-partial_3 (x_3 w_i)=-w_i$. The phase energy source changes by exactly that amount. The other equations are unchanged. On $x_1=0$ the added flux vanishes, so the original trace laws apply. Symmetry gives $sum_i w_i=0$ by swapping the indices, preserving both summed currents pointwise. The five rates stay fixed. Finally the solid is strictly warmer than either relaxing phase at every forward time. Each phase differs in temperature from at least one of those two temperature levels.]

== A transfer invisible even to all thermometers

Let $s$ stand for the solid and $c$ for one relaxing phase. At a chosen point off the plane at forward time, prescribe any positive power per volume $P$ from $s$ to $c$. Take all entries
$ K_(i j) = P/(x_1^2 (theta_s - theta_c)) $
using the values at that point. This single constant matrix realizes $P$ there. Changing $P$ preserves the entire collection of phase temperature profiles. A pairwise transfer redistributes energy. Its magnitude is not another term to add to the five irreversible heat integrals.

#slot[Zero net gain with nonzero transfer.][Set $gamma=M=2$, $t=0$, $x=(-1/2,1/4,1)$, all entries of $K$ to one and $a(y)=1+sin(2 pi y)/2$. In Section 5 order the temperatures are $(9/8,15/8,1/2,1/2,1,1)$. The solid is at the mean temperature, so $w_s=0$. It still sends $1/8$ per unit time and volume to each relaxing phase. A zero net source need not imply inactive exchange.]

#slot[Relation to code verification.][Choudhary and colleagues [9] use manufactured solutions to test multiphase solvers. Here we choose an extra flux to keep the conservation equations exact under a change in exchange rates. The resulting fields could serve as verification data. We have not measured an order of convergence for them.]

#mini[The correction to the third component is $-w_i$ on $x_3=1$ and zero on $x_3=0$. The construction requires no Fourier law for the additional flux. It does not establish nonuniqueness for fixed phase boundary data, or a mechanical impact transferring momentum between all four groups. Sections 6 and 7 hold for every fixed $K$ under these conditions.]

#linebreak-section(6)[An undetectable change of vorticity]

Fix the coefficients of Sections 5 and 5.1, including $u$ and $K$. The observer knows all five heat integrals and measures $H$ on any finite set $S$ of transverse stations. An image of the entire shock heat field is also available with a uniform positive tolerance $epsilon$. We compare to the flat profile $a=1$. The image can equal the flat image everywhere.

#theorem[Theorem 5. Indistinguishable measurements.][For each real $Omega$ the data above are consistent with incident vorticity $Omega$ at $y_*=1/2$. We may require exact agreement of heat values also at $y_*$. No finite error bound for this vorticity component follows from these measurements on this class.]

== Proof by a reflected perturbation

Let $T=S union {y_*} union {1-y ∣ y in S}$, a finite set closed under reflection. Choose a positive $eta<=min(1,epsilon/A)$. Define
$ P(y)=product_(z in T without {y_*}) (y-z), quad
 b(y)=k(y-y_*)P(y), quad g(y)=1+eta b(y)/(1+b(y)^2). $
The empty product equals one. The midpoint is removed before forming the product, so $P(y_*)!=0$. Then $g=1$ on $T$, $abs(g-1)<eta$ everywhere and $g'(y_*)=eta k P(y_*)$. Choose $k$ to make this derivative $-Omega/M$. Now take
$ a(y)=1+(g(y)-g(1-y))/2. $
This smooth positive profile has the same midpoint derivative as $g$, equals one on $T$ and satisfies $abs(a-1)<eta$ on the entire line. Its reflected sum equals two. On the unit face the change of variables sending all three parameters to their complements preserves volume. Hence the integrated shock heat is unchanged and Theorem 4 gives equality of every entry of $Q$.

Finally $abs(H-A)=A abs(a-1)<epsilon$ and $-M a'(y_*)=Omega$. Arbitrary choices of $Omega$ prove the obstruction for any estimator, linear or nonlinear. #h(.3em)$square.stroked.small$

== What could restore stability?

Ramm and Smirnova [8] study the stability of differentiation with noisy data. An exact differentiable heat profile gives the recovery formula in Theorem 3. The proof above exploits the absence of a common bound on the derivatives of the sound-speed profiles. A regularity bound, a sensor resolving a derivative, or direct velocity data changes the information available. Theorem 5 does not address those experiments.

#slot[A concrete sampling pattern.][Choose $a(y)=1+alpha sin(8 pi n y)$ with integer $n>=1$ and $0<alpha<1$. Every quarter-point station sees $H=A$, while the midpoint vorticity is $-8 pi n M alpha$. Fixing a sufficiently small amplitude and increasing $n$ leaves the entire image in tolerance. The polynomial construction above removes the restriction to quarter points.]

#lead[Two distinct observations.][In this experiment the unknown is the transverse profile and the heat totals are given. In Section 7 the profile is fixed, two of the heat totals are unknown and the observer sees aggregate conservation currents. Equating these data sets would give an invalid inference.]

#linebreak-section(7)[What one thermometer determines]

In this experiment $a$, $M$, $gamma$, $B$ and $K$ are fixed. Only $u in [l,r]$ is unknown, with $0<l<=r<B$. The observer receives, on both sides at every space-time point, the combined thermal, total energy and momentum currents, the individual mass currents, velocities and deformations, and the drag rate. The surface compression, shock heat and slip heat fields are also given. No phase thermometer, individual shear stress or viscosity measurement is included.

#theorem[Theorem 6. Sharp recovery on actual solutions.][For the maximum absolute component error in the five heat integrals, the minimax radius is $r-l$. A measurement $Y$ of the co-moving fluid temperature at $0<t<=1$, with absolute error at most $delta>=0$, changes the sharp radius to
$ R(t,delta)=min(r-l,(2 delta)/t). $
An estimator attaining this bound returns the heat vector of an admissible solution in the same family.]

#proof[Each co-moving phase produces its own constant viscous rate. Summed stresses and energy currents depend only on $B$. The full record above therefore agrees for every $u$. Only two entries of $Q$ vary, namely $2(1+u)$ and $2(B-u)$. Their slopes are $+2$ and $-2$. The endpoint observations coincide, forcing error at least $r-l$. The midpoint attains it.

With thermometry, $abs(Y-(1+u t))<=delta$. The feasible interval for $u$ has endpoints
$ L=max(l,(Y-delta-1)/t), quad U=min(r,(Y+delta-1)/t). $
Reject inconsistent data if $L>U$. For consistent data choose $(L+U)/2$. Either changing component then incurs error at most $U-L<=R$. For the converse, set $d=R$ and $Y=1+(l+d/2)t$. Both $u=l$ and $u=l+d$ can give this reading. Their integrated fluid heats differ by $2d$, which proves optimality even among unrestricted estimators.]

#{
  set text(size:9.6pt)
  let X(t)=35pt+390pt*t
  let Y(v)=120pt-94pt*v
  box(width:100%,height:151pt)[
    #place(top+left,head[Worst component error])
    #place(top+left,dx:240pt,text(fill:rust)[No probe])
    #place(top+left,dx:326pt,text(fill:teal)[One probe])
    #for (v,s) in ((0,[0]),(.5,[0.5]),(1,[1])){
      place(top+left,dx:7pt,dy:Y(v)-5pt,text(fill:grey,s))
      place(top+left,line(start:(X(0),Y(v)),end:(X(1),Y(v)),stroke:.5pt+rule))
    }
    #for (t,s) in ((0,[0]),(.2,[0.2]),(.5,[0.5]),(1,[1])){
      place(top+left,dx:X(t)-4pt,dy:125pt,text(fill:grey,s))
    }
    #place(top+left,line(start:(X(0),Y(1)),end:(X(1),Y(1)),stroke:1.55pt+rust))
    #place(top+left,line(start:(X(0),Y(1)),end:(X(.2),Y(1)),stroke:1.8pt+teal))
    #for i in range(20,100) {
      place(top+left,line(start:(X(i/100),Y(20/i)),end:(X((i+1)/100),Y(20/(i+1))),stroke:1.8pt+teal))
    }
    #place(top+left,dx:197pt,dy:137pt,text(fill:grey)[Probe time $t$])
  ]
}
#caption[Figure 2.][$B=3$, $l=1$, $r=2$ and $delta=0.1$. The probe becomes useful after $t=0.2$. At $t=1$ the worst error is $0.2$. The horizontal segment at zero uses the no-information limit. These are integrated quantities over volume two. Local rate errors in #mono[Shear.noisy_minimax] have a different normalization.]

#linebreak-section(8)[A separate obstruction at a slipping interface]

What if a measurement includes each side’s normal total energy flux? Suppose we also know both densities, specific internal energies, velocities, normal stresses, the normal and surface velocity, tension, curvature and tangential divergence. The slip coefficient and individual conductive fluxes are unknown. Let $d=v_R-v_L$.

#theorem[Theorem 7. A trace ambiguity.][For any admissible contact with this record, if $beta in [l,r] subset.eq [0,infinity)$, exactly the interval $[l abs(d)^2,r abs(d)^2]$ of slip heating is attainable under the local law. With nonzero slip and unrestricted nonnegative resistance, every nonnegative heat is possible.]

#proof[Choose a new resistance $b>=0$. Write $Delta=b-beta$. On both sides replace the stress and heat flux by
$ sigma' = sigma + Delta(d ⊗ nu + nu ⊗ d), quad
q'=q+Delta (d dot v) nu. $
The velocities have equal normal components. The traction correction is tangential and identical on both sides. Its power is exactly the conductive correction to normal energy flux, so every recorded value stays fixed. The new jump of heat flux is $b abs(d)^2$. The endpoint values force worst error at least $(r-l) abs(d)^2/2$, attained by their midpoint.]

== Realization by conducting layers

A local trace construction alone leaves the bulk equations open. The following separate example satisfies the bulk equations. Use $y=x_2$, normal $e_2$, velocity $(y+c,0,0)$ for $c=0,1$ and unit density and pressure. Let $k$ be conductivity, and choose $mu=beta=k alpha$. Set
$ theta=e=T-alpha (y^2/2+c y), quad q=(0,beta(y+c),0). $
The viscous power is $beta$ on each side, Fourier’s law holds and the normal total energy flux is zero. At $y=0$ the relative slip is one. The traction work jump equals $beta$ and the material interface satisfies its total balance.

#slot[Conductivity unknown.][Take $T=2$ and $alpha=1$. Throughout $abs(y)<=1$ temperatures remain positive. Even the two full profiles of density, pressure, temperature, thermal energy, velocity, deformation and normal total energy flux agree as $beta$ varies. Any finite proposed radius can fail. Conductivity, viscosity and interface resistance vary together. Shear traction and conductive heat flux are unobserved.]

#slot[Conductivity fixed.][Take $k=1$, $alpha=beta$ and $3r<2T$. Now the temperature profiles can differ away from the surface. For the interface record alone, the sharp worst error on the interval $[l,r]$ remains $(r-l)/2$.]

#slot[A useful extra measurement.][With nonzero slip, measuring tangential traction determines the resistance by projection onto the slip direction. Measuring both normal conductive fluxes gives the heat directly. These additional observations break the invariance used in the proof.]

#mini[No nonuniqueness with prescribed coefficients or prescribed individual stresses is asserted. The stress perturbation at an arbitrary contact need not be realizable by an arbitrary constitutive law.]

#linebreak-section(9)[Five physical terms and three signed differences]

We now compare one valid column with the existing KASUMI finite-volume comparison problem. Fix one mesh, one time sequence, one semi-discrete operator with its boundary rule, and one discrete initial state. Write $D_q,D_v,D_z$ for the thermal increments of a continuous-time semi-discrete trajectory, a converged implicit trajectory and a stopped trajectory. The three discrete trajectories share initial data. Their endpoint times coincide with those of the column.

#theorem[Theorem 8. Eight entries.][Under #mono[Valid] and #mono[CompareFV.Trial] we have
$ D_z + Phi - C = sum_(i=1)^5 Q_i + S + T + I, $
$ S=D_q-Delta U, quad T=D_v-D_q, quad I=D_z-D_v. $
The last three entries can have either sign. In particular $I$ equals the stopped residual work precisely when the change in integrated source quadrature plus time loss vanishes.]

#proof[Group the four nonshock rates in the second slot of the earlier #mono[Slab.Book]. Theorem 2 gives its closure. The continuous-time finite-volume equations integrate to $D_q$. For a discrete history $x$, write $P(x)$ for the summed source quadrature, $L(x)$ for the time loss and $R(x)$ for residual work. The discrete path identity gives
$ D_v=P(v)+L(v), quad D_z=P(z)+L(z)+R(z). $
Hence $I=R(z)+D$, where $D=P(z)-P(v)+L(z)-L(v)$. Substitution and ungrouping the four rates yield the claim.]

== An error bound with a signed residual correction

Let $B_z=D_z+Phi-C$ and $rho_R=R(z)$. If certified bounds $abs(S)<=s$, $abs(T)<=t$ and $abs(D)<=d$ are available, then
$ abs(D_z-rho_R-Delta U)<=s+t+d. $
Each physical entry lies in $[0,B_z+s+t+d-rho_R]$. The three signed intervals are $[-s,s]$, $[-t,t]$ and $[rho_R-d,rho_R+d]$. Section 10 describes a reference-free calculation from these data. It gives a feasible estimate for all eight entries and a simultaneous upper bound in the maximum norm.

#lead[What remains to be supplied.][The proof assumes these three bounds, integrated exterior flux and reversible work. The trial record does not derive them from a stopped solve. A small algebraic residual alone cannot warrant a small error in the total heat.]

#slot[Reading the spatial term.][The comparison theorem aligns times. To interpret $S$ as spatial discretization error alone one must also align physical laws, domain, boundary data, initial projection and the thermal variable. Otherwise $S$ includes their discrepancies. The discrete stiffened-gas state has no separate solid stored-energy slot. A consistency or convergence proof for a discretization of this entire system remains open.]

#mini[For the comparison, the finite-volume trajectories obey the assumed positive mass, positive temperature and stiffened-gas energy conditions. Converged and stopped trajectories may have different states and face fluxes at the same nominal time. Their quadrature difference is retained.]

#linebreak-section(10)[Optimal recovery with intervals and an exact sum]

This part applies to any nonempty finite list of signed entries, including the eight in Section 9. The information is $a_i<=x_i<=b_i$ and $sum_i x_i=B$. Require ordered endpoints and $sum a_i<=B<=sum b_i$. Interpolating between the endpoint vectors with one scalar fills any such total. Applying this observation to the other coordinates gives the exact attainable interval of each component,
$ L_i=max(a_i,B-sum_j b_j+b_i), quad U_i=min(b_i,B-sum_j a_j+a_i). $
The compatible vector is unique exactly when $L=U$. Separate endpoint attainability suffices for the error formulas, even if the vector of all upper endpoints is infeasible.

#theorem[Theorem 9. Three minimax radii.][Put $w_i=U_i-L_i$, $n$ equal to the number of components, $d=B-sum L_i$, $e=sum U_i-B$, $c=min(d,e)$ and $R_0=max_i w_i/2$. The smallest worst component error for an unconstrained output is $R_0$. For a sum-preserving output it is $R_1=max(R_0,d/n,e/n)$. If the output must itself be feasible, it is
$ R_2=max(R_0, max_(k=1,...,n) (sum_(i=1)^k w_((i))-c)/k ), $
where $w_((1))>=dots>=w_((n))$. Entire ties may be grouped.]

#proof[For radius $R$ the simultaneous covering intervals for an estimate are $[U_i-R,L_i+R]$. They are nonempty exactly when $R>=R_0$. The test for filling the total gives $R_1$. Requiring feasibility also clips each interval to $[L_i,U_i]$. The new lower sum is $sum L_i+sum (w_i-R)_+$ and the new upper sum is $sum U_i-sum (w_i-R)_+$. Thus the sum of positive parts must be at most $c$. It is the maximum excess over all subsets. At fixed size the top widths maximize the excess. Testing the prefix ending at each distinct width suffices. Interpolation on the clipped intervals constructs an attaining output.]

#tbl((1.9fr,1fr,1fr,1fr), [Input], [Free], [Sum only], [Feasible],
  [Five entries in $[0,1]$, sum one], [$1/2$], [$4/5$], [$4/5$],
  [Same, first fixed to zero], [$1/2$], [$3/5$], [$3/4$],
  [Eight-entry fixture, sum $11/4$], [$1/2$], [$9/16$], [$4/5$],
)
#caption[Table 2.][In the second row the sum-only optimum can assign $-3/5$ to the known zero. For estimates required to satisfy the bounds and total, choose the feasible column. The third row uses #mono[examples/coupled.json].]

#slot[Scope of optimality.][The interval set may contain allocations with no PDE realization. Its radius is sharp for the stated information set and an upper bound for any compatible physical subset. Section 7 instead proves sharpness by actual fields. The Python implementation sorts in $O(n log n)$ rational operations and checks a supplied certificate in $O(n)$. Bit costs depend on input precision.]

#mini[The certificate reports the projected intervals, the center and a compatible allocation attaining the reported error. A diameter, aggregate sum or subset inequality certifies the lower bound. Independent checking requires no optimization or sorting.]

#slot[Checking the reported number in Lean.][#mono[examples/coupled_certificate.py] takes the original input and report, checks them, and emits a Lean file. It proves that the proposed centers attain their radii over all real allocations and that no smaller radii work. Compare the emitted endpoints, order and budget with the input. For Table 2, row 3, #mono[python3 -B verify_example.py coupled_certificate] checks the saved instance and dependencies in a separate replay.]

#linebreak-section(11)[Scope, precedents and open questions]

== Assumptions of the integrated balance

The balance uses one-sided smooth extensions to the closed tiles. At every point in the reference box we assume a twice continuously differentiable displacement with positive normal Jacobian. The thermal, mass, momentum and total energy current components, velocity and deformation entries must be differentiable at the physical point. The potential must satisfy the chain rule along differentiable paths. Weighted volume rates are integrable. The cap traces and all three surface contributions are integrable. The matching law holds almost everywhere in the three face parameters.

A column orders finitely many fitted graphs along one spatial direction. A different phase law can apply at each point of the face. The additive result permits several orientations, provided exterior fluxes are accounted for once. The code proves the balance in parameter coordinates. Physical coverage of a proposed mesh, consistency of supplied curvature with a particular shape, and additional forces or heat concentrated at triple lines require separate checks.

The general system permits input labels and general potentials. Positive temperature and thermodynamic closure require their own arguments. The shock in Section 4 uses the ideal-gas subset of the trace law. The solid and conducting fluid in Section 5 use separate constitutive choices. Section 5.1 adds intergroup thermal exchange with prescribed fluxes. We impose no shared volume-fraction constraint, phase change, fracture, elastic shock law or intergroup mechanical feedback.

== Relation to prior work

Schaal and Springel [1] use the excess over adiabatic compression to measure shock dissipation. Kevlahan [2] treats vorticity jumps for shocks in nonuniform flow, including curved shocks. The possibility of such jumps and the isentropic subtraction have clear precedents. Our question is how little the resulting heat measurements can determine, even within a smooth-branch exact solution class.

Roubíček [3,4] develops Eulerian finite-strain thermoviscoelasticity and fluid–solid interaction with higher-order viscosity. Bothe [5] derives sharp-interface balances in a richer thermodynamic setting. We do not import their existence or entropy results into the present model. Conditional set-membership estimation [6] provides context for imposing constraints on the estimator. The sorted-width expression specializes that problem to a box cut by a single hyperplane.

Klingenberg, Kreml, Mácha and Markfelder [7] show nonuniqueness of admissible solutions in a multidimensional full Euler Riemann setting with shocks. Our loss of information has another source. Explicit solutions or coefficients vary while selected readings remain fixed. Even uniqueness for a fully specified forward problem would not resolve that ambiguity.

#lead[Research claim.][The contribution proposed for review is the joint construction in Sections 5–7, its exact information bounds, and a machine-checked connection from differential balance to integrated quantities. We make no priority claim. The literature comparison is selective. A general existence, uniqueness or numerical convergence theorem for arbitrary three-dimensional shock and interface interactions is still missing.]

#linebreak-section(12)[Verification and reproduction]

The proof sources are in #mono[research/proofs/formal/]. Module names below omit the prefix #mono[Coupled]. The accompanying #mono[records/coupled/claims.tsv] lists all 384 new named declarations. From #mono[research/] run the following with the pinned environment in its README. The demo tests use Node.js.

#block(fill:tint,inset:9pt,width:100%)[
  #mono[python3 -B verify.py coupled #linebreak()
  python3 -B check_records.py #linebreak()
  python3 -B -m unittest examples.test_coupled examples.test_coupled_profile #linebreak()
  python3 examples/coupled_profile.py examples/coupled_profile.json #linebreak()
  python3 examples/coupled.py examples/coupled.json > report.json #linebreak()
  python3 examples/coupled.py examples/coupled.json --verify report.json]
]
#tbl((.58fr,1.5fr,2.25fr),
  [Section], [Modules], [Entry points],
  [2], [Bulk, Elastic], [#mono[residual, mixture_rate, mass_jac_constant]],
  [3], [Charts, Seams, Contact], [#mono[piola, tile_balance, seam_balance, balance]],
  [4], [Front], [#mono[oriented, normal_mach, recover_vorticity]],
  [5], [Union, Relax, Turn, Examples], [#mono[system, solution, covariance, together]],
  [5.1], [Exchange], [#mono[active, hidden_transfer, invisible, minimax]],
  [5–6], [Coexist, Mirror], [#mono[all_positive, exact_five, invisible]],
  [7], [Shear, Coexist, Probe], [#mono[identical, attainable, minimax]],
  [8], [Contact, Slip], [#mono[attainable, no_finite_bound, fixed_conductivity]],
  [9], [Balance], [#mono[five, eight, certified, posterior]],
  [10], [Recovery], [#mono[unique_iff, feasible_optimal, prefix_exact]],
)
#caption[Table 3.][Lean 4.19.0 with pinned mathlib. The clean article closure contains 42 local modules, 610 named theorems and lemmas, and 1,276 theorem declarations in the kernel replay, including generated declarations. Both audits agree. Reported axioms are propext, Classical.choice and Quot.sound. The separate Table 2 instance adds six named results outside this count. The kernel does not verify the PDF, Python code or plot.]

== References
#tight[
#ref(1)[K. Schaal and V. Springel (2015). #link("https://arxiv.org/abs/1407.4117")[Shock finding on a moving-mesh: I. Shock statistics in non-radiative cosmological simulations]. MNRAS 446, 3992–4007.]
#ref(2)[N. K.-R. Kevlahan (1997). #link("https://doi.org/10.1017/S0022112097005752")[The vorticity jump across a shock in a non-uniform flow]. Journal of Fluid Mechanics 341.]
#ref(3)[T. Roubíček (2022). #link("https://arxiv.org/abs/2203.06080")[Thermodynamics of viscoelastic solids, its Eulerian formulation, and existence of weak solutions].]
#ref(4)[T. Roubíček (2022). #link("https://arxiv.org/abs/2205.10814")[Interaction of finitely-strained viscoelastic multipolar solids and fluids by an Eulerian approach].]
#ref(5)[D. Bothe (2020). #link("https://arxiv.org/abs/2010.05989")[Sharp-interface continuum thermodynamics of multicomponent fluid systems with interfacial mass].]
#ref(6)[V. Cerone, J.-B. Lasserre, D. Piga and D. Regruto (2014). #link("https://arxiv.org/abs/1408.0532")[A unified framework for solving a general class of conditional and robust set-membership estimation problems].]
#ref(7)[C. Klingenberg, O. Kreml, V. Mácha and S. Markfelder (2019). #link("https://arxiv.org/abs/1912.13074")[Shocks make the Riemann problem for the full Euler system in multiple space dimensions ill-posed].]
#ref(8)[A. G. Ramm and A. Smirnova (2003). #link("https://math.k-state.edu/~ramm/papers/441.pdf")[Stable numerical differentiation: When is it possible?] Journal of the Korean SIAM 7, 47–61.]
#ref(9)[A. Choudhary et al. (2016). #link("https://doi.org/10.1016/j.ijmultiphaseflow.2015.12.006")[Code verification for multiphase flows using the method of manufactured solutions]. International Journal of Multiphase Flow 80, 150–163.]
]
#mini[Working paper for review. AI assistance was used for mathematical development, implementation and writing. Proof receipts and the exact assumptions of the Lean declarations govern interpretation.]
