#import "style.typ": *
#show: paper.with(
  id: "WP 36",
  title: "Five readings for eight energy terms",
  short: "Cancellation and recovery in a stopped comparison cell",
  date: "30 December 2026",
)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let note(title,body)=block(above:8pt,below:8pt)[#head(title)#h(.4em)#body]

#label[Abstract] \
How much numerical heating can a vanishing net increment hide? We match an open finite-volume cell to an explicit three-dimensional flow with a shock crossing a curved interface and two shearing layers. The cell can return an exactly zero increment with three nonzero errors. Three stopped runs separate these errors. Two thermal integrals and three specially chosen runs recover all five physical heats and the errors on every grid. We determine the sharp small-noise cost and minimum adaptive reading count for this mixed experiment. Five thermal integrals alone give another solution. Lean verifies the identities, bounds and a conditional certificate for rational data.

= 1#h(.65em)A small sum with three large terms

In a short run, the sum of the absolute errors is about $9.27 times 10^(-4)$. Their sum with signs is #box[$1.08 times 10^(-21)$.] A test on the net increment would miss all three.

#{
  set text(size:9.6pt)
  let x0=231pt
  box(width:100%,height:102pt)[
    #for i in range(-2,3) {
      let x=x0 + i*77pt
      place(top+left,line(start:(x,4pt),end:(x,77pt),stroke:if i==0{.85pt+grey}else{.5pt+rule}))
      place(top+left,dx:x - 15pt,dy:82pt,box(width:30pt,align(center,text(fill:grey,str(2*i)))))
    }
    #for (i,b,name) in ((0,-4.58329,[Space]),(1,4.63508,[Time]),(2,-.05179,[Iteration])) {
      let y=12pt+i*26pt
      let c=if b < 0{rust}else{teal}
      place(top+left,dx:x0 + calc.min(0pt,b*38.5pt),dy:y - 5pt,rect(width:calc.abs(b)*38.5pt,height:12pt,fill:c))
      place(top+left,dx:if b < 0{x0 + 9pt}else{x0 - 89pt},dy:y - 3.7pt,
        box(width:80pt,align(if b < 0{left}else{right},text(fill:c,weight:"bold",name))))
    }
    #place(top+left,dx:412pt,dy:81pt,mini[$times 10^(-4)$])
  ]
}
#caption[Figure 1.][Signed errors for Case A in Section 13. The short orange bar is about $1/89$ of the green bar. Values come from the forward calculation. The observation uncertainty exceeds the tiny signed sum.]

#lead[Main result.][Let $p>0$ be the additional relative width of the second thermal aperture. Let $t$ bound each thermal error and $r$ each comparison error. For this mixed family of measurements the sharp worst-case absolute error over all eight entries is
$ max(t+2t/p, 2t/p+16r). $
The bound holds for all noise levels. Sharpness and the necessity of five readings hold for sufficiently small noise about any strict interior experiment, even with adaptive choices.]

The unknowns are shock, drag, liquid viscous, solid viscous and slip heat. The three signed errors compare successive approximations of one scalar increment. They belong to a specified comparison problem. The result gives no bound on the full state error of a general flow solver.

The inverse uses duration, grid labels, readings and their error budgets. It requires neither a solution on a finer mesh nor the heat sources themselves. The matching law, the measurement definition and the certified range of the family are essential prior information.

#tbl((1.5fr,1.35fr,1fr),[Readings], [Targets], [Uniform factor],
  [Three cell increments], [Three errors on one grid], [$3+64/(7 exp(1))$],
  [Two thermal, three cell], [All eight on every grid], [Mixed bound above],
  [Five thermal at $p=3$], [All eight on every grid], [$5/3$],
)
#caption[Table 1.][Sections 7–12 derive the protocols. The first row assumes that the iteration retains at most half of the initial residual. The first and last factors multiply a common absolute input error.]

#linebreak-section(2)[A moving three-phase experiment]

Write $chi=x-(M-N)t'$ for the axial coordinate at time $t'$. Take $M>=0$, $N>1$ and a gas exponent $gamma>1$. A planar shock at $chi=0$ cuts four layers in a slab $abs(z)<R/2$ of radius parameter $R>0$. A positive, continuously differentiable shape $g(y)$ sets the moving ends $abs(chi)<ell g(y)$, where $ell>0$. The reference shape is $g=1$. Use the following open layers, with traces taken separately on their boundaries.

#tbl((1fr,1.26fr,1.85fr),
  [Region], [Range of $y$], [Distinguishing feature],
  [Solid], [$(1,2)$], [Shear, compression and sliding],
  [Upper liquid], [$(0,1)$], [Two streams with relative drift],
  [Gas], [$(y_c (z),0)$], [Transverse velocity gradient],
  [Lower liquid], [$(-2-R,y_c (z))$], [Pressure shift across the arc],
)
#caption[Table 2.][The curved contact $y_c (z)=-1-sqrt(R^2-z^2)$ carries a pressure gap $sigma/R$ for tension $sigma>0$. Impose $sigma/R<1/gamma$ when requiring positive absolute pressure throughout.]

#note[Mach and vorticity.][The incident gas has pressure $1/gamma$, density $1/a(y)^2$ and axial velocity $M-N+N a(y)$ with $a>0$. At $y=-1/2$ take $a=1$ and $a'=-omega/N$. The laboratory Mach is $M$, the shock-relative normal Mach is $N$ and the signed axial-flow curl component is $omega$. Across the shock that component becomes $omega$ divided by the gas compression ratio. For a variation parameter $0<lambda<1$, set $d=omega/N$, $r_y=y+1/2$ and $K=(1+d^2)/(2lambda)$. The application takes
$ a(y)=1-(d r_y)/(1+K^2 r_y^2), quad
  abs(a(y)-1)<= abs(d)/(2K)<=lambda/2. $
Thus even an arbitrarily large prescribed vorticity is compatible with a strictly positive sound speed. The derivative follows by direct differentiation.]

For the two upper layers use a common stiffened gas law with reference density $rho_0>0$, pressure $1/gamma$, exponent $gamma_s>1$, pressure offset $p_infinity>=0$, specific heat $c_v>0$ and an arbitrary additive energy offset. The normal jump fits the gas pressure rise. Put $s=0$ in the upper liquid and $s=1$ in the solid. Their two streams have transverse velocities and dynamic viscosities
$ u_3^plus.minus = alpha (y^2/2+nu t') + s V plus.minus W exp(-t'), quad mu_s=rho(nu-s k t'). $
Here $alpha,nu,k,V,W>0$, the exchange parameter lies in $(0,1)$ and $0<T<=nu/k$. In the solid the deformation gradient has diagonal $(J,1,1)$ and shear entry $F_(32)=alpha t' y$, with $rho J=rho_0$. The elastic stress offsets the declining viscous traction.

#lead[Theorem 1.][For legal rational application parameters and each admissible solid shock heat rate $q$ of Section 3, the construction gives a coupled distributional solution with the prescribed station data, capillary balance, caloric agreement and stream and mixture entropy laws. On the full moving reference slab the net mass and total energy fluxes vanish. The net impulse has only a component along the $y$ axis, of value $4 ell R T (sigma/R)$.]

#proof[The constructed states solve the bulk laws on both sides of the front. Their normal traces satisfy the jump and contact laws. Integrating the phase currents cancels exchange terms in pairs and leaves the arc force in momentum. The thermal law is selected for each $q$. The full reinforced stability assertion in the application additionally requires its certified material setting.]

#note[Scope of the field statement.][The normal Mach is supersonic by construction, even if the upstream laboratory velocity vanishes at the station. The rotational degree of freedom is a transverse profile of axial velocity. The circular interface translates with the experiment. Neither its future shape nor an arbitrary initial vortex field is solved for. The pressure check in Table 2 is an extra condition beyond the rational application predicate.]

#linebreak-section(3)[What a heat measurement fixes]

Let $Phi_g$ denote the outward integral of the summed internal-energy current, with temporal faces included. Each phase contributes $(rho e, rho e bold(u)+bold(q)_"heat")$ in space-time. Let $W_g$ be the reversible work assigned by the caloric model. The thermal reading is $b_g=Phi_g-W_g$. For a shock, the reversible compression is subtracted at the chosen end density. The residual heat depends on the caloric law.

#lead[Proposition 2.][Write $x=(H,D,F,S,L)$ for the five integrated heats and $B=2 ell R (rho_- + rho_+)$, with $rho_-,rho_+$ the incident and transmitted upper-layer densities per stream. Put $u=sqrt(B) W$ and $C=B alpha^2$. Then
$ b_1=H+D+F+S+L, quad D=u^2 (1-exp(-2T)), $
$ F=C nu T/3, quad S=7 C (nu-k T/2)T/3, quad L=B nu alpha V T. $
All five are positive and $7F<=2S$, $S<7F$. The temporal contribution to $Phi_1$ vanishes.]

#proof[Integrate the drag power $2u^2 exp(-2t')$ and the viscous powers proportional to $y^2$ on the two unit layers. Their moments are $1/3$ and $7/3$. The slip power is the common shear traction times the velocity jump. The remaining term $H$ is supported on the shock. Matching both end sections gives equal initial and final internal energy.]

For clarity, write $h_g,h_l$ for the per-stream heat fluxes of the unit-profile gas and the fitted upper liquid. The pressure-shifted lower liquid shares the gas heat contribution. In the full-width application,
$ H=2T R (h_g integral_(-2-R)^0 a(y) dif y + h_l + q). $
For the solid let $Delta p$ be the pressure rise, $Z_s$ the mass flux, $Theta_+$ the downstream temperature and $Delta s$ the entropy jump of the fitted law. The application admits
$ 0<q<q_"cap"=min((Delta p)^2/(2 Z_s), Z_s Theta_+ Delta s). $
The selected rate is a fraction in $(0,1)$ of this ceiling. A change $Delta q$ adds $2T R Delta q$ to $H$ and subtracts the same quantity from $W_1$. The unchanged exterior flux alone therefore cannot determine $H$. Measuring or supplying the work is part of the protocol.

== A physical neighborhood for lower bounds

For the sharpness statements we use a separate interior family. In the rest frame the shock is stationary. Allow a common boost, $ell=1$ and any band $-R/2<=a<b<=R/2$, replacing $R$ in $B$ by $b-a$. Fitted upper material laws can differ, with solid exponent at most the liquid exponent. Require the strict pressure inequality of Table 2 and
$ 0<T<min(nu/k, J_0^2/(10 alpha), P_s/(10 rho_0 k alpha)), quad
J_0=(gamma_s-1)/(gamma_s+1), $
where $P_s$ is the upstream effective solid pressure.

#note[Proposition 3.][All sufficiently small perturbations of $x$ occur with unchanged central observations and integrated mass, impulse and energy fluxes in every band and frame. The pressure law, fitted material records, normal shock record and $nu$ remain fixed.]

#proof[Recover $alpha$ from $F$, then $k$ from $S$, $W$ from $D$ and $V$ from $L$. The explicit formulas above give continuous positive choices near the baseline. For example $alpha=sqrt(3F/(B nu T))$ and $k=2(nu T-3S/(7B alpha^2))/T^2$. The strict inequalities persist. A smooth multiplicative perturbation of the incident profile below $y=-1$ changes $H$ with positive slope while preserving the sampled germ. Varying $W$ alone in fact permits every $D>0$.]

#linebreak-section(4)[Matching an open cell to the slab]

Fix an integer $m>=1$ of equal subintervals per shear layer. We retain exact shock and slip contributions, integrate the prescribed shear spatially by the midpoint rule, and evolve one relative velocity. Thus $m$ controls a quadrature. The dynamic problem always has one cell. This choice isolates the effect of three approximation steps without having to solve for a moving front numerically.

== The spatial gap determines the port

Subtracting $H$ and $L$ from $b_1$ leaves the integral of
$ 2u^2 exp(-2t') + C (nu/3+7(nu-k t')/3). $
To replace the two shear moments, apply
$ 1/m sum_(i=0)^(m-1) (a+(i+1/2)/m)^2
= ((a+1)^3-a^3)/3 - 1/(12m^2) $
at $a=0$ and $a=1$. Indeed each midpoint misses the variance of a uniform interval of length $1/m$. With $kappa=C/(12m^2)$ the gap in the shear power is $kappa(2nu-k t')$. The required outgoing total power after crediting the sampled shear is therefore
$ R_m (t')=2u^2 exp(-2t')+kappa(2nu-k t'). $
Both the drag history and the shear gap in this prescribed loss come from the matched problem. A simulation that supplies only an arbitrary net energy change does not supply this port.

#lead[Proposition 4.][There is an admissible open finite-volume path with two unit masses, velocities $plus.minus w$, initial amplitude $w(0)=u$, equal per-stream energy loss $R_m/2$ per unit time and no mass or momentum loss to the exterior. Its total internal-energy increment at $T$ is
$ I_"semi"=-kappa(2nu T-k T^2/2). $]

#proof[Use reciprocal drag coefficient $1/2$. The momentum equations reduce to $w'=-w$. Let $a(t')$ be accumulated energy loss, $a'=R_m$, $a(0)=0$, and put $B_0=T(2u^2+2kappa nu)$. The per-stream total energy and temperature in a unit-volume ideal gas with $gamma=2$, $c_v=1$ are
$ E_"cell"=1+(B_0+u^2-a)/2, quad Theta=E_"cell"-w^2/2. $
The port never spends more than $B_0$, and $abs(w)<=u$, so $Theta>=1$. The internal power is $2w^2-R_m$. Substitution of $w=u exp(-t')$ cancels the first part of the drain, and integration gives the claim. With exact spatial moments the same construction gives zero increment, as on the reference slab.]

#note[Normalization.][The gas constant and reserve in the cell are auxiliary. Changing the energy origin leaves the increment unchanged. The amplitude $u=sqrt(B)W$ is chosen because the two unit masses then carry total relative kinetic energy $u^2=B W^2$. The matched loss uses the exact relative drag history even when the evolving cell lags it.]

== Which comparison is being made?

A discretization of the full field would move the shock, deform the solid and update the interface. The open cell instead tests what can be inferred after projecting the exact balance onto relative velocity and two shear moments. This projection keeps all five physical heat integrals in the final budget. Its prescribed exterior contribution is also why the errors below admit closed linear formulas in just three of those integrals.

#linebreak-section(5)[An exact decomposition at the stopping point]

Take $n>=1$ equal steps of size $h=T/n$ and an integer $j>=0$ of sweeps at each step. From the old value $w_i$ start at $v_0=w_i$ and update
$ v_(l+1)=v_l-((1+h)v_l-w_i)/(1+h)^2, quad w_(i+1)=v_j. $
The resolved step multiplies by $b=(1+h)^(-1)$. The residual is contracted by $h/(1+h)$ at each sweep, giving
$ epsilon=(h/(1+h))^j, quad theta=b+(1-b)epsilon, quad
w_(i+1)=theta w_i. $
At $j=0$ momentum freezes but the energy port continues to operate. Right endpoints give
$ a_n=h sum_(i=1)^n R_m (i h)=c D + kappa T(2nu-k(T+h)/2), quad c=c(h)=(2h)/(exp(2h)-1). $
The reserve of Proposition 4 still suffices. The observed stopped increment is $I=u^2(1-theta^(2n))-a_n$. Replacing $theta$ by $b$ gives $I_"res"$. Define
$ E=(1-b^(2n))/(1-exp(-2T)), quad G=(1-theta^(2n))/(1-exp(-2T)), quad A=E-c, quad J=G-E. $
For brevity use $f=1/m^2$ and $w=f/n$ below. Here $w$ is a quadrature weight.

#lead[Theorem 5.][For every such grid $d=(m,n,j)$ the spatial, time and iteration errors are
$ X &= I_"semi" &&= -f(F/4+S/28), \
  Y &= I_"res"-I_"semi" &&= A D + w(F/4-S/28), \
  Z &= I-I_"res" &&= J D. $
They satisfy $X<0$, $Y>0$, $Z<0$. In particular the measured balance is
$ b_1 + I=H+D+F+S+L+X+Y+Z. $]

#proof[Substitution leaves a time quadrature correction $kappa k T h/2=w(F/4-S/28)$. For the resolved step, each decrease of $w_i^2$ equals $(1+h/2)2h w_(i+1)^2$. Since $b>exp(-h)$, summation gives $(1+h/2)c<=E<1$. Also $1-c<=h$ by the exponential bound $(1-h)exp(2h)<=1+h$. Thus $h c/2<=A<min(h,1)$. Finally $b<theta<=1$ and convexity of $s mapsto s^(2n)$ give $0< -J<=epsilon E$. Apply Proposition 2.]

#note[Residual work.][Writing $r_i=(1+h)w_(i+1)-w_i$, the work of the unresolved equations sums to $sum_i -2 w_(i+1) r_i$. For any path $v$, define
$ Q(v)=sum_(i=0)^(n-1) ( h(2v_(i+1)^2-R_m ((i+1)h)) + (v_i-v_(i+1))^2 ). $
Expanding $w_i^2-w_(i+1)^2$ gives $Z=Q(w_"stop")-Q(w_"res")-2 sum_i w_(i+1) r_i$. The residual work equals $Z$ precisely when the two $Q$ values agree. The correction includes both the change of quadrature and the change in squared velocity jumps.]

#note[Propagation.][Let $L_d x=(x,X,Y,Z)$. Its exact maximum-norm operator bound is $max(1,A+2w/7)$. The time row can exceed one. Each row sum is attained on an unrestricted unit heat box by choosing the corresponding signs. For $h<=1$ this factor equals one. Indeed $(1-h/3)exp(2h/3)<=1+h/3$ implies $exp(2h)<=(1+h)^3<=1+7h$, hence $c>=2/7$ and $A+2w/7<=1$. In this step range, adding all three errors preserves the maximum distance between two heat vectors.]

#linebreak-section(6)[When can the three errors cancel?]

Put $g=G-c$ and $P=(f-w)F/4+(f+w)S/28$. Then $I=g D-P$ with $P>0$. One may change the drag amplitude without changing the other four heats in the interior family. This freedom gives a precise test for a blind spot in a net-increment check.

#lead[Theorem 6.][At every strict interior baseline, with $T,m,n,j$ fixed, an alternative experiment can satisfy $I=0$ exactly if and only if $g>0$. Two or more sweeps always suffice. With one step and one sweep this is possible precisely for $T>h_*$, where
$ 0.353092495<h_*<0.353092496. $
Holding the experiment fixed and doubling $m$ increases $I$ by $3P/4$. Two such spatial resolutions cannot both hide the cancellation.]

#proof[If $g>0$, set $D=P/g$ by Proposition 3. Otherwise $I<0$ for all positive drag. Changing $m$ to $2m$ divides $P$ by four. For fixed $h$, $g$ strictly increases with $j$. For $j>0$ it also increases with $n$ at fixed $h$, hence varying $T$. Indeed put $x=exp(-2h)<y=theta^2<1$. In the ratio $(1-y^n)/(1-x^n)$ the ratio of the two geometric sums increases as each newly appended term has a larger ratio $(y/x)^n$. The limit of $g$ is $1-c>0$.

It remains to test $n=1$. For $j=2$, use $exp(2h)>1+2h+2h^2$. The sufficient numerator $(1-theta^2)(1+2h+2h^2)-2h$ reduces to
$ (h^2(1+6h+16h^2+22h^3+16h^4+6h^5))/(1+h)^6 >0. $
For $j=1$, $g$ has the sign of $s(h)=(2+3h+2h^2)exp(2h)-2(1+h)^4$. The bound of Section 5 gives $s<0$ through $1/4$. Substituting the quadratic lower bound for the exponential in $s'$ gives $s'>0$ thereafter. Taylor bounds for the exponential with 15 terms certify opposite signs of the switch at the two endpoints. Continuity and strict increase finish the proof.]

#{
  set text(size:9.1pt)
  let x(h)=35pt+485pt*h
  let y(g)=94pt - 235pt*g
  let g(h,j)={
    let t=(1+h*calc.pow(h/(1+h),j))/(1+h)
    let a=calc.exp(2*h)
    ((1-t*t)*a - 2*h)/(a - 1)
  }
  box(width:100%,height:136pt)[
    #for v in (-.1,0,.1,.2,.3) {
      place(top+left,line(start:(x(0),y(v)),end:(x(.8),y(v)),stroke:if v==0{.9pt+grey}else{.45pt+rule}))
      place(top+left,dx:0pt,dy:y(v) - 4pt,box(width:28pt,align(right,text(fill:grey,str(v)))))
    }
    #for v in (0,.2,.4,.6,.8) {
      place(top+left,dx:x(v) - 11pt,dy:124pt,box(width:22pt,align(center,text(fill:grey,str(v)))))
    }
    #for (j,col) in ((1,rust),(2,teal)){
      for i in range(160){
        let a=if i==0{.0001}else{i/200}
        let b=(i+1)/200
        place(top+left,line(start:(x(a),y(g(a,j))),end:(x(b),y(g(b,j))),stroke:(paint:col,thickness:1.8pt,cap:"round")))
      }
    }
    #place(top+left,dx:x(.353092495) - 3.4pt,dy:y(0) - 3.4pt,circle(radius:3.4pt,fill:rust,stroke:.5pt+white))
    #place(top+left,dx:x(.35) - 17pt,dy:y(0) + 8pt,text(fill:rust)[$h_*$])
    #place(top+left,dx:x(.48),dy:7pt,head[Two sweeps])
    #place(top+left,dx:x(.6),dy:82pt,text(weight:"bold",fill:rust)[One sweep])
    #place(top+left,dx:18pt,dy:4pt,head[$g$])
    #place(top+left,dx:437pt,dy:122pt,head[$h$])
  ]
}
#caption[Figure 2.][The net drag coefficient for one step. Each point with $g>0$ permits exact physical cancellation at a suitable drag. The root enclosure comes from verified inequalities, independent of the drawing.]

#note[Example.][At $m=n=j=h=1$ the net drag coefficient is about $0.19294$. For any strict interior experiment at $T=1$, the spatial price is $P=S/14$. Choose $W=sqrt(S/(14g B(1-exp(-2))))$. The increment is now exactly zero. A repeat with $m=2$ gives $3S/56$. Since the time error cancels both negative errors on the original grid, the sum of absolute errors there equals $2Y>0$.]

This test uses two runs at the same duration, with the same drive and time parameters. Simultaneously refining time and space changes the coefficient of drag. The fixed-time-step hypothesis matters for the predicted sign of the difference.

#linebreak-section(7)[Three stopped runs isolate the errors]

Take $j>=1$ on the target grid. For all three runs keep $T$ and the experiment fixed. Use only final internal-energy increments, without initial amplitude or thermal measurements. Define $U_0=F/4+S/28$ and $U_1=F/4-S/28$ for this section.

#tbl((1fr,1fr,2fr), [Reading], [Grid], [Exact increment],
  [$y_0$ target], [$(m,n,j)$], [$(G-c)D-f U_0+w U_1$],
  [$y_1$ frozen], [$(m,n,0)$], [$-c D-f U_0+w U_1$],
  [$y_2$ half step], [$(m,2n,0)$], [$-c(h/2)D-f U_0+w U_1/2$],
)
#caption[Table 3.][Zero sweeps hold the relative velocity fixed. The right-endpoint energy loss is still applied. Dropping the port on either frozen run would invalidate these equations.]

#lead[Theorem 7.][Let $P_h=2c(h/2)-c(h)=c(h)exp(h)$. The following decoder is exact for ideal observations. Its three outputs sum to $y_0$ for arbitrary real observations.
$ hat(D)=(y_0-y_1)/G, quad hat(X)=2y_2-y_1+P_h hat(D), $
$ hat(Y)=2(y_1-y_2)+(E-P_h)hat(D), quad hat(Z)=(G-E)hat(D). $]

#proof[Since $j>0$, $theta<1$ and $G>0$. Subtraction of the first two rows isolates drag. Twice the last row minus the second cancels the layer time correction. Factor $exp(2h)-1$ to obtain the identity for $P_h$. The remaining relations follow by substitution. Adding the last three expressions gives $y_1+G hat(D)=y_0$ identically.]

== Worst-case bounds for unequal input errors

Let $rho=P_h/G$, $eta=E/G$ and $delta=eta-rho$. If the three measurement errors have absolute bounds $d_l>=0$, the exact linear map from perturbations of the readings to perturbations of $(X,Y,Z)$ has matrix
$ A_3=mat(rho,-1-rho,2; delta,2-delta,-2; 1-eta,eta-1,0). $
Thus row $i$ incurs at most $sum_l abs((A_3)_(i l)) d_l$. This is the support of a rectangular set of errors. It makes no assumption of statistical independence or zero mean.

#note[Proposition 8.][For each fixed target and strict interior baseline, these three radii are simultaneously optimal worst-case guarantees for sufficiently small $d_l$, even among nonlinear decoders.]

#proof[From ideal data recover $D$, then $U_0=-X/f$ and $U_1=(Y-A D)/w$. Thus $F=2(U_0+U_1)$ and $S=14(U_0-U_1)$. This continuous inverse and Proposition 3 allow any sufficiently small triple perturbation. Keep $H$ fixed and adjust $L$ to keep the total heat fixed. For each row take opposite box vertices in the signs of that row. Both experiments can give the same center, so some error is at least the asserted radius on that coordinate.]

#note[Adding two thermal readings.][If $b_1$ and $b_(1+p)$ from the *same* experiment are supplied as well, the formulas in Section 9 for $Q,H,L$ complete a five-reading inverse on this fixed grid. The full linear map of readings to heats is bijective. Thus a neighborhood of physical heats maps to a neighborhood of all five readings, which justifies holding both thermal readings fixed above. The same opposite-vertex argument gives exact small-noise coordinate radii for the resulting eight outputs.]

The five-reading variant in this paragraph uses the target, frozen and half-step runs in Table 3. The mixed protocol in the application uses a different set of three runs, designed in Section 9 to avoid amplification when the target grid changes.

#linebreak-section(8)[The worst amplification has a finite peak]

Equal budgets $d_l<=r$ simplify the three radii. The exact multipliers of $r$ are
$ k_X=3+2rho, quad k_Y=2+abs(eta-rho)+abs(2-eta+rho), quad
 k_Z=2(eta-1). $
These formulas hold for every positive sweep count, including a badly under-resolved solve. Conditioning is a separate question from the algebraic invertibility of the measurements.

#lead[Theorem 9.][If $epsilon<=(1/2)$, each of the three error estimates changes by at most
$ K r, quad K=3+64/(7 exp(1)) approx 6.363469. $
This is the smallest constant uniform over these step sizes, step counts and sweep counts for the decoder of Theorem 7. The spatial row attains equality when $h=n=j=1$.]

#proof[The convexity estimate in Theorem 5 gives $G>=E(1-epsilon)$, so $1<eta<=2$. For fixed $h$, Theorem 6 shows that $G$ is smallest at $n=j=1$. Therefore
$ 0<rho <= R(h)=(2(1+h)^4 exp(-h))/(2+3h+2h^2), $
$ R'(h)=(2(1+h)^3 exp(-h)(1-h)(3+3h+2h^2))/(2+3h+2h^2)^2. $
The maximum occurs at $h=1$ with $R(1)=32/(7 exp(1))$. If $rho<=eta$, $k_Y=4$. Otherwise $k_Y=4+2(rho-eta)<=2+2rho$. Also $k_Z<=2$. Equality for $k_X$ follows at the claimed point, where $epsilon=1/2$, by input perturbations $(r,-r,r)$.]

== A sufficient stopping rule

For $j>=h$, Bernoulli's inequality gives $(1+1/h)^j>=1+j/h>=2$, hence $epsilon<=1/2$. Units of time here are the relaxation time of the comparison cell. The rule is sufficient. Exact per-row bounds remain available when it fails.

#tbl((.6fr,.6fr,.85fr,1fr,1fr,1fr),
  [$h$], [$j$], [$epsilon$], [$k_X$], [$k_Y$], [$k_Z$],
  [0.25],[1],[0.2000],[5.6454],[4.1997],[0.4457],
  [1],[1],[0.5000],[6.3635],[4.0000],[1.4286],
  [4],[1],[0.8000],[3.9954],[5.5263],[4.5217],
  [8],[1],[0.8889],[3.0572],[10.4623],[8.5195],
  [8],[8],[0.3897],[3.0136],[4.0000],[0.4983],
)
#caption[Table 4.][One step with different sweep counts. Values are rounded for display. At $h=4$ one sweep misses the sufficient test yet retains moderate conditioning. At $h=8$ the same sweep count loses the uniform ceiling.]

With $n=j=1$ and $h$ tending to infinity, $1-theta=h/(1+h)^2$ tends to zero, so $G$ tends to zero while $E$ tends to one. In particular $k_Z$ is unbounded without a restriction on the residual. Decoding the physical heats by the last paragraph of Section 7 also introduces divisions by $f$ and $w$. The next design avoids that second sensitivity.

#note[How to use the bound.][If all three readings have uncertainty $10^(-6)$ and $h=n=j=1$, the spatial radius is about $6.36 times 10^(-6)$. Improving only the third reading reduces this radius at twice the reduction in the third budget. It leaves the iteration radius unchanged, because the iteration row has last coefficient zero. For unequal budgets use the matrix of Section 7 directly.]

#linebreak-section(9)[Five measurements independent of the target]

Suppose the apparatus can read the thermal flux with unit half-width and with enlarged half-width $1+p$ in units of $ell$. Take $p>0$. Write $Q=D+F+S+L$. The shock crosses each section once while the other sources scale with the width. The first two observations are therefore
$ y_0=b_1=H+Q, quad y_1=b_(1+p)=H+(1+p)Q. $
Both readings include the corresponding reversible-work correction. Their difference isolates the integrated contribution of the two shear layers and their interface.

== Choosing the three cell increments

The design below uses a single panel in each material and depends only on $T$. The last step count and sweep count are written $N'$ and $j'$ to distinguish them from the target grid and the shock Mach number.

#tbl((1.1fr,1.58fr,1.62fr),
  [Increment], [$0<T<=7/4$], [$T>7/4$],
  [$q_1$ run], [$(1,1,5 ceil(T))$], [$(1,1,5 ceil(T))$],
  [$q_0$ hold], [$(1,1,0)$], [$(1,1,0)$],
  [$q_2$ replay], [$(1,64,2)$], [$(1,max(8,ceil(2T)),0)$],
)
#caption[Table 5.][The triples specify panels per layer, time steps and sweeps per step. At equality $T=7/4$ the short branch is used. All three observations have the original duration.]

Use $B_1$ for the net drag coefficient $G-c$ of the run, $c_1=c(T)$ for the hold, and $z$ for the net coefficient of the replay. Define
$ U=(1-1/N')/4, quad V'=(1+1/N')/28, quad R=B_1+c_1. $
Theorem 5 then gives the measurement equations
$ q_1=B_1 D-S/14, quad q_0=-c_1 D-S/14, quad q_2=z D-U F-V' S. $

#lead[Proposition 10.][This schedule has an exact inverse for all $T,p>0$. In order of computation,
$ D=(q_1-q_0)/R, quad S=-14(q_0+c_1 D), quad F=(z D-q_2-V' S)/U, $
$ Q=(y_1-y_0)/p, quad H=y_0-Q, quad L=Q-D-F-S. $
Apply $L_d$ of Section 5 to the recovered vector for any requested grid $d$.]

#proof[The first two increments cancel the solid heat in their difference, with $R=G>0$ for the run. Also $N'>1$ gives $U>0$. Elimination yields the formulas. The absolute determinant of the five-row system is $p R U/14$.]

#note[Why change grids?][One step makes the liquid coefficient vanish exactly. That isolates the solid and drag in the first two increments. The replay restores a nonzero liquid coefficient. The small- and large-duration branches are chosen to control the recovered slip as well as each individual shear term.]

For example $T=4$ gives $(1,1,20)$, $(1,1,0)$ and $(1,8,0)$. The replay costs no momentum iterations. Even if the target uses just one step and one sweep, these three increments plus the two thermal readings recover the target's iteration error through $J D$. This does not require an accurately converged target solve.

#linebreak-section(10)[A uniform error bound for the mixed design]

#lead[Theorem 11.][For $T,p>0$ let the two thermal errors be at most $t>=0$ in absolute value, and the three increment errors at most $r>=0$. Proposition 10 then bounds every coordinate on every grid by
$ cal(B)(p,t,r)=max(t+2t/p,2t/p+16r). $
The bound is independent of the physical drive, target grid and residual fraction.]

#note[Lemma 11a.][The coefficients in Section 9 have $B_1,c_1>=0$, $R>=1/4$, $U>V'>=0$ and $2U+14V'=1$. For $a=14(U-V')$, they also satisfy
$ -a B_1 <= U+z <= a c_1, quad 1+14V'+(2 abs(z))/R<=16U. $]

#proof[Five blocks of $ceil(T)$ sweeps leave $epsilon<=1/32$. Two sweeps suffice for $B_1>0$. For $T<=1$ use $c_1>=2/7$ from Section 5. For $T>=t_0>0$ the one-step run has
$ R=G >= 1-((1+t_0/32)/(1+t_0))^2. $
Take $t_0=1$ to obtain $R>=1/4$ throughout, and $t_0=7/4$ to obtain $R>=17/20$ in the long branch.

For $T<=7/4$, Section 6 gives $z>0$ and Section 5 gives $z<=T/64<=7/256$. Also $c_1>=1/10$. Indeed apply the rational exponential bound in Section 5 at $T/8$ to get $exp(T/4)<=1+8T/25$. Square three times, replacing each coefficient $y$ in $1+y T$ by $2y+7y^2/4$. This gives $exp(2T)<=1+20T$. Substitution of $N'=64$ proves the two inequalities.

For $T>7/4$ the replay step $h'=T/N'$ lies between $7/32$ and $1/2$. Since $1-h'<=c(h')<=1/(1+h')$, the frozen replay has $-32/39<=z<=-1/2$. Also $c_1<=4/11$, $B_1>=2/5$, $7/32<=U<=1/4$, $V'<=9/224$ and $a>=5/2$. Thus $2 abs(z)/R<=31/16$, which supplies the last inequality. The other conditions follow immediately.]

== Where the factor sixteen comes from

#proof[For Theorem 11 denote input errors by $e_1,e_0,e_2$ on the three increments and output errors by $Delta$. Direct inversion gives $abs(Delta D)<=2r/R<=8r$. The solid error is $-14(c_1 e_1+B_1 e_0)/R$, of magnitude at most $14r$. Lemma 11a then gives $abs(Delta F)<=16r$. The sum needs a separate estimate,
$ U(Delta D+Delta F+Delta S)=(U+z)Delta D+(U-V')Delta S-e_2. $
By Lemma 11a the first two terms are $-a$ times a convex combination,
$ -a(lambda e_1+(1-lambda)e_0), quad lambda=(a c_1-(U+z))/(a R) in [0,1]. $
Thus the magnitude after division by $U$ is at most $(a+1)r/U=16r$. Combining with $abs(Delta Q)<=2t/p$ gives both heat bounds in the maximum. Theorem 5 now bounds the errors in $(X,Y,Z)$ by $(9/2,25/2,8)r$, respectively. All three are covered by the same ceiling.]

== Allocating a measurement budget

For a requested maximum error $tau$ this sufficient condition on the thermal and increment budgets can be read directly from the theorem,
$ t <= (p tau)/(p+2), quad r <= (tau-2t/p)/16. $
For instance, at $p=3$ and $tau=10^(-6)$ one may allow $t=6 times 10^(-7)$ and $r=3.75 times 10^(-8)$. The two terms in the ceiling then agree.

The coupled estimate is material to this conclusion. Adding the three separate bounds on drag and viscosity gives $38r$ before allowing for thermal error in slip. Their combination costs only $16r$ because the same readings determine the three errors. This improvement uses a deterministic relation among the outputs and makes no assumption on covariances.

#linebreak-section(11)[Why extra grids cannot lower the error bound]

Fix an interior experiment, a band, $p>0$ and the class of alternatives in Proposition 3. A record contains the two thermal channels of Section 9 and a scalar increment for every $m,n>=1$, $j>=0$. A noise budget is an absolute bound per channel. A repeated query sees the same perturbed record. The loss is the maximum coordinate error on the requested grid, or its supremum over all grids when returning a complete family.

#lead[Theorem 12.][There is a $delta>0$ such that for $0<=t,r<=delta$, thermal budgets $t$ and any comparison budgets $e_d$ satisfying
$ r/m^2 <= e_d <= r, $
the least worst-case error is $cal(B)(p,t,r)$ with Table 5 and the two thermal readings, and also with the full countable record. For each requested grid the minimum adaptive reading budget attaining this error is five.]

#proof[Theorem 11 gives the upper bound. For the opposite inequality perturb the baseline $x$ in the direction
$ v=(t+2t/p, 0, 2r, 14r, -2t/p-16r). $
The two thermal readings respond by $t$ and $-t$. Every cell responds by $-r/m^2$ since the time correction $w(2r/4-14r/28)$ is zero, and drag is unchanged. By Proposition 3, $x+v$ and $x-v$ occur for sufficiently small budgets. The entire central record is admissible for both alternatives. Any decoder returns the same answer to that record. One of its two errors in the shock coordinate is at least $t+2t/p$, and one of its slip errors at least $2t/p+16r$. This argument works on any grid.

For the count bound, follow the noiseless central record through a deterministic decision tree. Each chosen scalar is a linear functional of $x$. If the budget is less than five, the functionals along this path have a nonzero common kernel. Normalize a kernel vector $z$ to maximum norm one. By Proposition 3 a fixed $lambda>0$ independent of the path permits both $x plus.minus lambda z$. The two alternatives give identical answers at every query on the path, hence the same branch choices and final answer. At least one heat coordinate forces loss $lambda$. Shrink $delta$ so that $cal(B)<lambda$. The five static queries already attain the bound.]

== A detail about early stopping

The Lean route used here pads unused positions after an early stop with the flat thermal channel. In that padded central list an injective route must contain both thermal types. Without the flat type the vector $(-(1+p),0,0,0,1)$ would be invisible. Without the wide type $(-1,0,0,0,1)$ would be invisible. This padded-list assertion is distinct from a log of actual queries. The count proof remains valid because padding never decreases rank. WP 40 treats the actual queries separately.

#note[Interpretation.][The factor sixteen is forced by a simultaneous change of the two viscous heats that affects every comparison grid in the same way after scaling. Finer grids cannot improve this guarantee within the stated budget interval. Smaller allowances on selected channels, extra measurements or known initial amplitude change the information model.]

#note[Size of the neighborhood.][If every heat change of maximum norm at most $lambda$ is possible locally, $t,r<=lambda/(17+2/p)$ suffice to place both alternatives inside that neighborhood and give $cal(B)<lambda$. The proof supplies existence of such a neighborhood at strict interior points. The software does not infer its radius from a table.]

This is a worst-case statement over experiments. A given table near a positivity constraint can admit much narrower conditional ranges. In particular the horizon $2S=7F$ is allowed by the upper bound, while the symmetric perturbation used for sharpness requires interior room.

#linebreak-section(12)[An alternative with five thermal measurements]

The third protocol dispenses with numerical runs at acquisition. For a mask $0<=a(y)<=1$, choose the shape $g=1+3a$. The corresponding observation is
$ b_g=b_1+3(M_D D+M_F F+M_S S+M_L L), $
$ M_D=1/2 integral_0^2 a(y) dif y, quad M_F=3 integral_0^1 a(y)y^2 dif y, quad
 M_S=3/7 integral_1^2 a(y)y^2 dif y, quad M_L=a(1). $
These weights follow by integrating the drag and shear powers across the slit and evaluating slip on the sliding contact. The shock remains entirely inside each shape.

#note[Construction.][Let $s_c$ be zero below $c-0.05$, one above $c+0.05$, and $3u^2-2u^3$ between them with $u=10(y-c+0.05)$. Each transition is continuously differentiable. The following five masks fit within the allowed width.]

#tbl((.74fr,2.1fr,.77fr,1fr,1.1fr,.48fr),
  [Name],[Mask $a$],[$M_D$],[$M_F$],[$M_S$],[$M_L$],
  [flat],[$0$],[$0$],[$0$],[$0$],[$0$],
  [wide],[$1$],[$1$],[$1$],[$1$],[$1$],
  [inner],[$1-s_(0.75)+s_(1.05)-s_(1.65)$],[$27/40$],[$423/1000$],[$16677/35000$],[$0$],
  [outer],[$s_(0.75)-s_(0.95)+s_(1.65)$],[$11/40$],[$2179/5000$],[$17527/35000$],[$0$],
  [lower],[$1-s_(0.95)$],[$19/40$],[$2147/2500$],[$0$],[$0$],
)
#caption[Table 6.][Exact normalized moments from the cubic transitions. The actual coefficient of drag is $1+3M_D$, with analogous formulas for the other three columns. The shock coefficient is one in each row.]

#{
  set text(size:9.5pt)
  let x(v)=67pt+174pt*v
  let y(i,g)=33pt+i*39pt - 23pt*g
  let s(c,t)={
    let u=calc.max(0,calc.min(1,10*(t - c + .05)))
    u*u*(3 - 2*u)
  }
  box(width:100%,height:137pt)[
    #for a in (0,.5,1,1.5,2) {
      place(top+left,line(start:(x(a),3pt),end:(x(a),117pt),stroke:if a==1{(paint:rust, thickness:.8pt,dash:"dashed")}else{.45pt+rule}))
      place(top+left,dx:x(a) - 14pt,dy:122pt,box(width:28pt,align(center,text(fill:grey,str(a)))))
    }
    #for (i,name,fun) in (
      (0,"inner",t=>1 - s(.75,t)+s(1.05,t) - s(1.65,t)),
      (1,"outer",t=>s(.75,t) - s(.95,t)+s(1.65,t)),
      (2,"lower",t=>1 - s(.95,t))){
      place(top+left,dx:7pt,dy:y(i,.5) - 3pt,head(name))
      for v in (0,1){
        place(top+left,dx:49pt,dy:y(i,v) - 3pt,mini(str(v)))
        place(top+left,line(start:(x(0),y(i,v)),end:(x(2),y(i,v)),stroke:.45pt+rule))
      }
      for k in range(200){
        let a=k/100
        let b=(k+1)/100
        place(top+left,line(start:(x(a),y(i,fun(a))),end:(x(b),y(i,fun(b))),stroke:(paint:teal,thickness:1.55pt,cap:"round")))
      }
    }
    #place(top+left,dx:438pt,dy:120pt,head[$y$])
  ]
}
#caption[Figure 3.][The nonconstant masks. All three vanish on the sliding contact at $y=1$ (dashed). The actual half-width there is still $ell$. Their excess over the flat measurement contains no slip contribution.]

#lead[Theorem 13.][Let $P$ be the five-by-five measurement matrix in Table 6 including the base reading. Then $P$ is invertible. If the five errors are bounded by $t$, applying $L_d P^(-1)$ to the readings incurs at most $5t/3$ per coordinate on every grid.]

#proof[Invert the rational matrix. For the five rows of $3P^(-1)$ the absolute row sums, in heat order, are
$ 5, quad 1864048/380943, quad 3965000/804213, quad 3101000/719559, quad 179150608/41014863. $
Each is at most five. The additional row for $D+F/4-S/28$ in this scaled inverse has sum $595786628/123044589<5$. Write $R=5t/3$. Spatial and iteration errors are immediately bounded by $R$. The time error is $A Delta D+w(Delta F/4-Delta S/28)$. Over the unit square $(A,w)$ its magnitude is bounded by the maximum at the four corners. The first five rows bound three corners. The additional combined row bounds the fourth.]

#note[Choosing a protocol.][At $p=3$ and equal thermal budgets the mixed bound also equals $5t/3$ when $16r<=t$. For noisier increments the five thermal readings offer a smaller uniform ceiling, provided the three shaped acquisitions are available with the same precision.]

#linebreak-section(13)[Two reproducible numerical experiments]

Both cases use $M=0.2$, $N=2$, $gamma=1.4$, $omega=2$ and variation $0.4$. The material parameters are $rho_0=2$, $gamma_s=3$, $p_infinity=2$, $c_v=1$ and energy offset zero. Take $alpha=k=V=1/2$, exchange $1/2$, $R=ell=1$, $sigma=1/2$, $q=q_"cap"/4$ and $p=3$. Durations, drifts and grids are as follows. Both are application cases under Theorem 1.

#tbl((1.3fr,1fr,.8fr,1.45fr,1fr,1fr),
  [Case],[$T$],[$nu$],[$W$],[Grid],[Material],
  [A · near zero],[0.05],[0.4],[0.40732357514069306],[$(4,8,2)$],[Unit],
  [B · long],[4],[2],[0.75],[$(1,1,1)$],[Certified],
)
#caption[Table 7.][Case A is at the stretch-time threshold of Section 3. Case B is at $T=nu/k$. Neither is used as a strict interior witness for the minimax lower bounds.]

#tbl((1.55fr,1.13fr,1.13fr,1.15fr),
  [Integrated energy], [Case A], [Case B], [A · mixed radius],
  [Shock $H$], [0.25148814], [20.11905112], [$1.667 times 10^(-10)$],
  [Drag $D$], [0.14114427], [5.02683661], [$2.048 times 10^(-12)$],
  [Liquid viscosity $F$], [0.01489933], [5.95973154], [$6.127 times 10^(-12)$],
  [Solid viscosity $S$], [0.10103607], [20.85906040], [$1.401 times 10^(-11)$],
  [Slip $L$], [0.04469799], [17.87919463], [$8.267 times 10^(-11)$],
  [Space $X$], [$-4.583290 times 10^(-4)$], [$-2.23489933$], [$6.449 times 10^(-14)$],
  [Time $Y$], [$+4.635080 times 10^(-4)$], [$+5.55885394$], [$2.217 times 10^(-14)$],
  [Iteration $Z$], [$-5.179070 times 10^(-6)$], [$-3.34698523$], [$7.512 times 10^(-17)$],
  [Stopped increment], [$1.078055 times 10^(-21)$], [$-0.02303062$], [See text],
)
#caption[Table 8.][The two case columns display the rounded forward budget. The last column rounds up the individual radii around the saved *inverse* centers in Case A. The printed forward values here are too short to serve as those centers or to reproduce the net increment by subtraction.]

#note[Case A.][The nominal thermal and increment allowances are $10^(-10)$ and $10^(-12)$ before formatting. All three protocols resolve the signs of the three errors. The direct increment is many orders of magnitude below its allowance, so its sign cannot be read reliably from the noisy increment. A separate calculation with 170-digit decimal precision updating each sweep and accumulating the port step by step gives $1.0780554914768496576 times 10^(-21)$, consistent with the interval calculation.]

#note[Case B.][Both nominal allowances are $10^(-9)$. The target retains $4/5$ of the initial residual. Applying the row bound of Theorem 7 and accounting for printed centers gives a maximum saved radius below $5.527 times 10^(-9)$ for the errors. For all eight entries the saved maxima are below $1.667 times 10^(-9)$ for the thermal decoder and $1.667 times 10^(-8)$ for the mixed decoder.]

The comparison uses synthetic, bounded measurements. No external thermal sensor, sampled visualization or industrial flow solver supplies these data. The long case illustrates both the schedule change and the distinction between the sufficient residual test and the exact grid-specific bound.

#note[Forward cross-check.][For both runs $Delta p=2(N^2-1)/(gamma+1)$. With $P_s=1/gamma+p_infinity$ and $K_s=gamma_s P_s+(gamma_s+1)Delta p/2$, the density ratio is $K_s/(K_s-Delta p)$. One can therefore compute $B$ independently of the inverse. Start with $w_0=sqrt(B)W$, accumulate $a_n$ by direct summation of $h R_m (i h)$ and subtract the final kinetic energy. For B this gives $-0.02303062410501782525$.]

The two generated Lean data files agree byte for byte with the two formal examples. Running all three inverse modes on both cases reproduced the stored centers and radii from their input tables. These checks exercise the transfer of measurements to the decoder independently of the algebraic proof.

#linebreak-section(14)[What the certificate establishes]

The application packages thirteen rational entries in three ordered groups. Each entry contains duration, grid or absence of a grid, center and nonnegative absolute radius. The same thermal channels occur in two protocols. Their repetition in the file is for verification of each protocol separately. One does not need to collect all thirteen readings to use an inverse.

#lead[Theorem 14.][Assume legal rational inputs and an accepted file. The declared grids, durations, residual regime and budget ceilings obey the prescribed plan. The forward balance and all ideal inverses hold at the selected solid shock heat rate and at every admissible rate. For each group separately, if every ideal reading lies inside its recorded interval, its exact real decoder at the recorded centers satisfies the corresponding bound.]

#proof[The deterministic checker evaluates the grid tags and budgets by rational arithmetic. It tests $j>0$ on the target and equality of the regime flag with $epsilon<=1/2$. Integer ceiling and the short-branch test agree with the real schedule. Matching the physical ledger and the open-cell trial yields Theorem 5 on every grid. The aperture and increment identities then identify the measured vectors with the maps used in Theorems 7, 11 and 13. The interval hypothesis, called #mono[Faithful], supplies the componentwise inequalities. Theorem 9 applies to the three-run group only when the flag is true.]

== Positive and negative controls

The Lean files #mono[ImpactSurveyCancellation] and #mono[ImpactSurveyLong] each prove legality, acceptance and the resulting certificate. The import root #mono[ImpactSurveyRejection] proves seven altered files fail. These tests exercise both branches of the checker.

#tbl((1.15fr,2.7fr),
  [Rejected change], [Reason],
  [Target $(4,7,2)$ in A], [The stored three-run labels require eight steps.],
  [One duration $1/10$ in A], [All readings must refer to the same $T=1/20$.],
  [Replay $(1,64,1)$ in A], [The short schedule requires two sweeps.],
  [Half-residual flag in B], [The retained fraction is $4/5$.],
  [Thermal limit $1/(6 times 10^9)$], [The stored thermal radii include formatting allowance.],
  [Mixed limit $1/(6 times 10^9)$], [The stored flat and wide budgets also include it.],
  [Negative target radius], [An interval radius cannot be negative.],
)
#caption[Table 9.][Every altered field except the flag concerns Case A. The two deceptively close ceiling failures use the actual recorded radii, which slightly exceed the nominal user allowances.]

#note[Trust boundary.][Acceptance alone places no restriction on how close a center is to the true signal. For example, translating a center while leaving its labels and radius unchanged cannot be detected by the plan checker. A sensor calibration or a forward enclosure must justify the interval hypothesis separately. For a different caloric rate the associated hypothesis changes as well.]

The file result is about exact real reconstruction of the specified rational centers. It excludes rounding incurred while displaying a recovered value. The implementation accounts for such rounding separately.

#note[Independent calibration.][An earlier scalar result in #mono[ImpactDesign] illustrates the distinction. For a fitted stiffened fluid, measure its secant modulus at pressure rises $d$ and $d'!=d$ with the first exact and absolute error $e$ on the second. The modulus is affine with slope $(gamma+1)/2$. Hence the inferred exponent has radius $2e/abs(d'-d)$. The heat uncertainty bound improves strictly over the one-shot bound precisely when twice this radius is smaller than the admissible exponent span. Such a calibration is outside the five-reading protocol and does not by itself fix the solid caloric extension.]

#linebreak-section(15)[Reproducing the calculations]

== Reading a table without the flow solution

From #mono[kasumi-cae/] use a Python environment prepared with the project requirements. For Case A the literal three-run table below is sufficient. Save it as #mono[stops.csv], with the header on its own line. Numeric fields are parsed as exact rationals, including decimal and exponential notation.

#block(fill:tint,inset:8pt,width:100%)[
#text(font:"DejaVu Sans Mono",size:8.3pt)[
channel,duration,layers,steps,sweeps,value,abs_error \
target,1/20,4,8,2,1.0780554914768496e-21,1.0000000000000002e-12 \
frozen,1/20,4,8,0,-0.1407213806633365,1.0000024316601194e-12 \
half,1/20,4,16,0,-0.14116153285653807,1.000002567335437e-12
]]
#block(fill:tint,inset:8pt,width:100%)[
#mono("python3 -B cae.py survey --table stops.csv --out run-A") \
#mono("python3 -B cae.py verify-survey run-A")
]
The reported maximum saved coordinate radius is below $5.007 times 10^(-12)$. For a mixed or thermal file supply the target separately, e.g. #mono("--layers 4 --steps 8 --sweeps 2"). The mixed order is flat, wide, run, hold, replay. Thermal names follow Table 6. Leave all three grid fields blank on thermal rows. The reader allows UTF-8 files up to 16 KiB, $10^(-14)<=T<=100$, target counts $1<=m,n<=10^6$ and $1<=j<=32$. Automatically scheduled probes may use other counts.

#note[Implementation.][#mono[arc_survey.py] constructs synthetic thermal values using the analytic moments and runs a separate forward cell calculation. #mono[survey_grid.py] evaluates powers by squaring and computes the difference of $theta^(2n)$ and $b^(2n)$ via a positive divided-difference polynomial. #mono[survey_inverse.py] applies the inverse to basis vectors, bounds the resulting rows and adds a printing allowance. #mono[survey_exchange.py] retries interval calculations at 224, 384, 640 and 896 bits as needed.]

#mono[survey_cone.py] tests joint compatibility with $H,D,7F-S,L>0$ and $2S-7F>=0$, dropping $H,L$ in the three-run case. Inner feasibility gives a reduced witness. Outer infeasibility excludes the record. A gap can remain undetermined. A witness here does not certify a full flow. The subsequent use of joint coordinate ranges in WP 40 is separate from the row bounds of this paper.

== Generating both test cases

#block(fill:tint,inset:8pt,width:100%)[
#mono("python3 -B cae.py run arc --preset 5 --out arc-A") \
#mono("python3 -B cae.py run arc --preset 6 --out arc-B") \
#mono("python3 -B cae.py verify arc-A") \
#mono("python3 -B cae.py verify arc-B")
]
Use fresh output directories. Each run exports #mono[arc-mixed.csv], #mono[arc-stops.csv] and #mono[arc-thermal.csv] plus #mono[arc-survey.lean]. The latter is produced by #mono[arc_survey_lean.py] after parsing the exported rational measurements. The standalone inversion reads a single CSV and can be repeated without the case parameters.

== Lean replay

From #mono[research/] set #mono[MATHLIB_PROJECT] to a Lean project with the mathlib checkout pinned by #mono[verify.py]. Use Lean 4.19.0. Run #mono[python3 -B verify.py survey] for a full replay or add #mono("--list") to inspect the dependency set and source digest only. Rebuild this paper with #mono[python3 -B typeset.py survey] and the pinned Python binding #mono[typst==0.15.2].

The supplied #mono[records/survey/audit.txt] reports 894 modules, 6,036 named source theorems and 10,350 theorem declarations including generated ones. Audit and kernel replay counts agree. The axiom list is #mono[propext], #mono[Quot.sound] and #mono[Classical.choice]. The counts include shared dependencies. #mono[records/survey/claims.tsv] maps 404 declarations in 95 modules to the results and checks here.

#linebreak-section(16)[Relation to earlier work and limitations]

#note[Physical and numerical dissipation.][Ryu et al. [1, Eq. 3] remove adiabatic compression when quantifying shock heating in gas. Here the solid heat also depends on the admissible caloric extension. Schranner et al. [2] estimate numerical dissipation in physical space from simulation data. Our measurements refer to a specified control volume and a separate matched comparison cell.]

#note[Decomposing numerical error.][Mani and Mavriplis [3] treat temporal and algebraic output errors in unsteady flow with adjoints. Di Pietro, Vohralík and Widmer [4] separate spatial, temporal, linearization and algebraic contributions for two-phase Darcy flow. Fidkowski [5, immediately after Eq. 14] discusses cancellation and absolute local contributions. Eça, Toxopeus and Kerkvliet [6] describe estimation from a series in residual norm. In the cell studied here, signed terms follow from telescoping three specific approximations. Their cancellation criterion and replay inverse depend on the resulting coefficients.]

#note[Recovery and verification.][The linear methods literature includes Bakhvalov's work on convex classes [7]. Ettehad and Foucart [8] study optimal recovery with observation errors. Our lower bounds use a local physical neighborhood and explicit pairs, without assuming global convexity of the flow family. Boldo et al. [9] verified a C wave-equation implementation including numerical errors. Our Lean result concerns mathematical models and a rational checking predicate. The Python implementation is independently tested and remains outside that proof.]

#note[Remaining question.][An extension to a general three-dimensional calculation would need a computable bound on the change in the eight-term map caused by front motion, arbitrary interfaces and unresolved modes. A drift in any of those degrees of freedom could look like one of the five heat signals. The present proof gives neither a stability estimate for that model discrepancy nor a convergence theorem for general multiphase discretizations.]

#note[Conclusion.][For these measurements, a small net increment carries little evidence of accuracy. The useful information is how that increment changes when a controlled part of the update is frozen. The sharp bound on the five-reading inverse is set by a specific pair of physically admissible experiments. Establishing that pair is crucial because a linear inverse alone says little about attainable physical uncertainty.]

== References

#tight[
#ref(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/pdf/astro-ph/0305164#page=9")[Cosmological shock waves and their role in the large-scale structure of the universe]. *Astrophysical Journal* 593, 599.]
#ref(2)[F. S. Schranner, J. A. Domaradzki, S. Hickel and N. A. Adams (2015). #link("https://doi.org/10.1016/j.compfluid.2015.02.011")[Assessing the numerical dissipation rate and viscosity in numerical simulations of fluid flows]. *Computers & Fluids* 114, 84–97.]
#ref(3)[K. Mani and D. J. Mavriplis (2010). #link("https://doi.org/10.1016/j.jcp.2009.09.034")[Error estimation and adaptation for functional outputs in time-dependent flow problems]. *Journal of Computational Physics* 229, 415–440.]
#ref(4)[D. A. Di Pietro, M. Vohralík and C. Widmer (2011). #link("https://doi.org/10.1007/978-3-642-20671-9_36")[An a posteriori error estimator for a finite volume discretization of the two-phase flow]. *Finite Volumes for Complex Applications VI*, 341–349.]
#ref(5)[K. J. Fidkowski (2017). #link("https://websites.umich.edu/kfid/MYPUBS/Fidkowski_2017_JCP.pdf#page=6")[Output-based space–time mesh optimization for unsteady flows using continuous-in-time adjoints]. #link("https://doi.org/10.1016/j.jcp.2017.04.005")[*Journal of Computational Physics*.]]
#ref(6)[L. Eça, S. L. Toxopeus and M. Kerkvliet (2026). #link("https://www.marin.nl/en/publications/a-practical-tool-for-the-estimation-of-iterative-errors-of-non-linear-simulations")[A practical tool for the estimation of iterative errors of non-linear simulations]. *VVUQ Symposium*, Nashville. MARIN conference abstract.]
#ref(7)[N. S. Bakhvalov (1971). #link("https://doi.org/10.1016/0041-5553(71)90017-6")[On the optimality of linear methods for operator approximation in convex classes of functions]. *USSR Computational Mathematics and Mathematical Physics* 11(4), 244–249.]
#ref(8)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery: Dealing with observation errors]. arXiv 2004.00192.]
#ref(9)[S. Boldo, F. Clément, J.-C. Filliâtre, M. Mayero, G. Melquiond and P. Weis (2013). #link("https://doi.org/10.1007/s10817-012-9255-4")[Wave equation numerical resolution: A comprehensive mechanized proof of a C program]. *Journal of Automated Reasoning* 50, 423–456.]
]
