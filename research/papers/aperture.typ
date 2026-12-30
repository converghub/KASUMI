#import "style.typ": *
#show: paper.with(
  id: "WP 31",
  title: "When five thermal windows suffice",
  short: "Minimax error and the stopping rule",
  date: "30 December 2026",
)
#set text(size:11.9pt)
#set par(leading:7.6pt, spacing:10pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let src(n,tag)=link(tag, "["+str(n)+"]")

#label[Abstract] \
For an explicit family of three-dimensional solid, gas and liquid flows, we ask when five scalar thermal balances can separate five heat integrals and three signed numerical differences as accurately as the whole set of admissible measurements. The answer depends on the terminal velocity of the numerical scheme. We give the minimax error, prove a strict condition for finite attainment even under adaptive sampling, and construct a single rational layout for every admissible history whenever this is possible. The lower bounds use pairs of physical solutions. We formalize the results in Lean.

= 1#h(.65em)One instrument for many stopping rules

A window has half-width between $1$ and $1+p$ and a continuously differentiable profile. An error of size $epsilon$ in each reading is allowed. The target comprises shock, drag, fluid viscosity, solid viscosity and slip heating, together with spatial, temporal and algebraic errors in an energy increment. We compare two specified discretizations. The first permits any normalized history staying inside the initial speed bound.

#{
  set text(size:9.4pt)
  let C=.4446641504314131
  let X(t)=34pt+390pt*(t - .20)/.25
  let Y(p)=141pt-19pt*(p - 2)
  let G(t)=calc.max(1., 1/((1+t)*(1+t)*(1-calc.exp(-2*t))))
  let curve(t)=2*G(t)/C - 2
  box(width:100%,height:174pt)[
    #place(top+left,dx:3pt,dy:0pt,head[Width budget $p$])
    #for s in (2,3,4,5,6,7,8){
      place(top+left,dx:15pt,dy:Y(s)-5pt,text(fill:grey,str(s)))
      place(top+left,line(start:(X(.20),Y(s)),end:(X(.45),Y(s)),stroke: .45pt+rule))
    }
    #for (x,l) in ((.2,"0.20"),(.25,"0.25"),(.30,"0.30"),(.35,"0.35"),(.40,"0.40"),(.45,"0.45")){
      place(top+left,line(start:(X(x),Y(8)),end:(X(x),Y(2)),stroke:.45pt+rule))
      place(top+left,dx:X(x)-9pt,dy:145pt,text(fill:grey,l))
    }
    #place(top+left,line(start:(X(.20),Y(3)),end:(X(.45),Y(3)),stroke:(paint:rust, thickness:1pt, dash:"dashed")))
    #for i in range(240) {
      let t=.2+.25*i/240
      let s=.2+.25*(i+1)/240
      place(top+left,line(start:(X(t),Y(curve(t))),end:(X(s),Y(curve(s))),stroke:1.75pt+teal))
    }
    #place(top+left,dx:X(.35)-3pt,dy:Y(3)-3pt,circle(radius:3pt,fill:rust))
    #place(top+left,dx:209pt,dy:51pt,head[One fixed set of five windows suffices])
    #place(top+left,dx:42pt,dy:106pt,text(fill:ink)[Some histories need infinite data])
    #place(top+left,dx:299pt,dy:103pt,text(fill:rust,weight:"bold")[$T=0.35$, $p=3$])
    #place(top+left,dx:146pt,dy:161pt,text(fill:grey)[Duration $T$ in relaxation times])
  ]
}
#caption[Figure 1.][A common layout attains the optimum strictly above the solid curve $p=2 G_"max" (T) slash C-2$ (Section 10). The dashed line fixes $p=3$. The curve is evaluated for display. All assertions of optimality assume sufficiently small positive noise and the interior conditions in Section 2.]

#lead[At the marked point][An instrument optimized for physical heat alone can miss the joint optimum. Another five windows achieve the exact worst error $5 epsilon slash 3$ on every normalized history. Section 11 distinguishes the two designs with rational tests.]

For a known history, let $G$ denote the largest absolute coefficient multiplying the drag heat in the target, including the drag entry itself. The unrestricted optimum is
$ epsilon max(1+2/p, (2 G)/(p C)), quad C=root(3,1/2)+root(3,9/2)-2. $
The strict boundary in Figure 1 arises because no single admissible window reaches the maximal drag contrast. As the boundary is approached from above the count of readings need never exceed five, but the required transitions can become very narrow.

#mini[The measurements are thermal balances including boundary transfer and work. All eight entries depend on the same five heat totals. This dependence is essential to the result.]

#linebreak-section(2)[Which thermal budget is being estimated?]

Use coordinates $(xi,y,z)$ attached to the flow pattern. A planar compressive front at $xi=0$ crosses a gas region and its neighboring materials. In $abs(z)<R/2$ the gas meets a liquid along the cylindrical contact $y=-1-sqrt(R^2-z^2)$ with tension $sigma>0$. Two layers on $0<y<1$ and $1<y<2$ slide at $y=1$, with a viscous fluid below and a deformable viscous solid above. The construction prescribes the interfaces. A constant velocity boost transports the pattern into the laboratory.

== The balance on a band

Fix $-R/2 <= a < b <= R/2$ and duration $T>0$. Use the reference volume $abs(xi)<1$, $-2-R<y<2$, $a<z<b$. Write $Delta U$ for its thermal storage change, $Phi$ for outward thermal transfer and $W_c$ for bulk and surface compression work. On the piecewise smooth solutions the mass, momentum, total energy and deformation laws and their interface conditions give
$ Delta U + Phi - W_c = H + D + F + S + L =: Q. $
The reference storage change vanishes for this stationary pattern. All five terms are strictly positive. Throughout, a heat denotes an integrated quantity.

#tbl((.34fr,1.55fr,2.35fr),
  [Term],[Origin],[What enters the integral],
  [$H$],[Compressive front],[Mass flux times the internal energy gain beyond isentropic compression to the outgoing density],
  [$D$],[Interphase drag],[Loss from relative motion within the layers],
  [$F$],[Fluid viscosity],[Viscous power in the lower shear layer],
  [$S$],[Solid viscosity],[Viscous power after accounting for reversible elastic storage],
  [$L$],[Slip],[Tangential resistance times relative speed at the sliding interface],
)
#caption[Table 1.][The cylindrical contact contributes mechanical traction and has zero intrinsic heating. The term $L$ lives on a separate surface. For the gas shock, the adiabatic subtraction is the one used by Ryu et al. #src(1,<r1>).]

== Interior assumptions for all sharp lower bounds

The gas exponent is $gamma>1$ and $sigma/R < 1/gamma$. The caloric exponent of the solid is at most that of the lower material. Write $P_s,rho_s,gamma_s$ for the upstream solid's effective pressure, density and exponent and $J_0=(gamma_s-1)/(gamma_s+1)$. For shear $alpha>0$, viscosity $nu>0$ and stiffness $k>0$, require
$ 0<T<min(nu/k, J_0^2/(10 alpha), P_s/(10 rho_s k alpha)). $
Take a positive $C^2$ profile $f(y)$ in the gas. The upstream density and normal speed relative to the front are $1/f^2$ and $N_s f$, with $N_s>1$. At the incoming pressure $1/gamma$ the sound speed is $f$. For zero speed of the shock in this frame the downstream density ratio and pressure rise are
$ r=((gamma+1) N_s^2)/((gamma-1) N_s^2+2), quad Delta P=(2(N_s^2-1))/(gamma+1). $
The postshock normal velocity is $N_s f slash r$. A tangential gradient of $f$ allows nonzero vorticity even though the shock is planar.

The pressure margin and duration bound above enter #mono[InteriorRun]. The material states must also fit the prescribed longitudinal jump. Section 11 gives nonempty instances for every choice of laboratory Mach number and duration.

#linebreak-section(3)[What one window measures]

Replace the axial extent by $abs(xi)<g(y)$ for a $C^1$ half-width $1 <= g <= 1+p$ everywhere, $p>0$. The instrument reports the net thermal balance less compression work for that moving volume. In particular, supplying the reading requires the work contribution. This observable is more demanding than a point temperature.

#lead[Proposition 1. Response law.][Write $x=(H,D,F,S,L)^top$. The window on the reference band returns $a(g) x$, where
$ a(g)=lr((1, 1/2 integral_0^2 g, 3 integral_0^1 y^2 g, 3/7 integral_1^2 y^2 g, g(1))). $
Integrals use $dif y$. A band $[a',b']$ inside the same allowed strip with $b'-a'<=b-a$ multiplies this row by $(b'-a')/(b-a)$. The calculation allows any common boost of the fields and window.]

#proof[The front remains inside every window and its contribution is independent of width. In each layer the volume weights for drag and viscous power are proportional to $1$ and $y^2$ respectively. Integrating over $xi$ multiplies each density by $2g(y)$. Divide by the corresponding reference integrals. Slip contributes the trace at $y=1$. The co-moving integral is invariant under a change of frame. The band length scales all five terms, including the front integral across the capillary contact.]

== Why the lower bounds use physical alternatives

An alternative retains the pressure parameters, longitudinal wave data, equations of state, viscosity, tension, geometry and time. It preserves the laboratory Mach, relative normal Mach and curl readings at the designated gas trace, and the net mass, momentum and energy transfers across every band. The incident profile and some drive parameters can change.

#lead[Lemma 2. Interior of the physical image.][Under Section 2 the possible heat vectors of these alternatives contain a neighborhood of the original $x$ in $RR^5$.]

#proof[With $B=2(b-a)(rho_-+rho_+)$ formed from the two longitudinal densities, relative speed scale $W>0$ and slip scale $V>0$, the remaining totals are
$ D=B W^2 (1-e^(-2T)), quad F=B alpha^2 nu T/3, $
$ S=7 B alpha^2 (nu T-k T^2/2)/3, quad L=B nu T alpha V. $
Solve locally for $W,alpha,k,V$ in this order. The strict inequalities persist by continuity. Vary the positive incident profile by a smooth multiplicative perturbation supported in $y <= -1$. The front integral moves affinely with positive slope, while the trace at $y=-1/2$ is unchanged. For a fixed band and duration the net mechanical transfers depend only on the capillary traction and frame. Thus these five changes are simultaneously possible.]

#slot[Fixed versus unknown data.][The alternatives can differ in their initial fields and drive parameters. For example, the stiffness is a drive parameter here. Fixing it as additional prior data would constrain $S/F$ and invalidate this argument for a full five-dimensional neighborhood. The matching net transfers are integrals. The construction allows the local fields to differ.]

#linebreak-section(4)[The target depends on how the solver stops]

A closed comparison cell carries two unit masses with opposite velocities of magnitude $u=sqrt(B)W$ initially. The positive velocity decays as $u e^(-t)$. At speed $q$ the internal energy change is $u^2-q^2$. Take $N>=1$ equal steps of length $h=T/N$ and let
$ d_T=1-e^(-2T), quad b_N=(1+h)^(-N), quad D=u^2 d_T. $
Backward Euler gives terminal speed $u b_N$. The reported path has signed velocities $u w_i$, where $w_0=1$ and $abs(w_i)<=1$ for $0<=i<=N$. The decoder knows $T$, $N$ and the terminal factor $s=w_N$. No monotonicity or residual tolerance is required.

== Three signed differences from one heat

Compare successively the physical storage change, the continuous-time cell change, the solved backward Euler change and the reported change. They are
$ 0, quad D, quad u^2 (1-b_N^2), quad u^2 (1-s^2). $
Taking adjacent differences yields the spatial, temporal and algebraic components
$ X=D, quad Y=tau D, quad Z=zeta D, quad
 tau=(e^(-2T)-b_N^2)/d_T, quad zeta=(b_N^2-s^2)/d_T. $
Thus the numerical balance reads $u^2 (1-s^2)+Phi-W_c=Q+X+Y+Z$. This comparator omits the physical outflow when solving for the cell. Its spatial term need not decay under time refinement. Section 12 analyzes a separate open-cell discretization with layer quadrature. Splits by time, space and iteration also occur in adjoint error analysis #src(2,<r2>).

For $T>0$ one has $e^(-T)<b_N<1$, so $-1<tau<0$. If $b_N<=abs(s)<=1$, then $abs(tau)+abs(zeta)<=1$. An iteration that reduces the kinetic energy below the implicit value can instead give $zeta>1$. Thus the same measurement error in drag can induce a larger error in the algebraic term.

== Loss and information

Let $P x=(H,D,F,S,L,X,Y,Z)^top$ and $G=max(1,abs(tau),abs(zeta))$. Take the maximum absolute error in these eight entries. For each allowed window, band and frame there is one reported scalar within $epsilon$ of its exact value. Repeating a query returns the same scalar. We minimize the worst error over all physical alternatives and allowed reports. A finite survey is deterministic and can choose its next window from earlier answers.

#lead[Theorem 3. Sharp error and finite attainment.][For each interior run, reference band and $p>0$ there is $delta>0$ such that, for $0<epsilon<delta$, simultaneously for every $N$ and admissible $w$, the least unrestricted radius is
$ R_"opt" = epsilon max(1+2/p,(2G)/(p C)). $
Countably many views suffice. A budget of $ell$ views attains it exactly if and only if $ell>=5$ and $p>2 G slash C - 2$. Five fixed views approach it arbitrarily closely for each history, even at equality.]

#mini[The noise threshold depends on the physical neighborhood. Upper bounds for the displayed decoders hold for arbitrary nonnegative noise. The algebraic difference includes every effect of replacing the solved path by the reported one.]

#linebreak-section(5)[Two directions force the minimax radius]

Let $x_0$ be the heat vector of the original run. By Lemma 2 all sufficiently small displacements in any prescribed direction are admissible. To force an error, choose two opposite displacements and give the same central answers to both. If every queried response changes by at most $epsilon$, a common estimate must err on one state by at least half the target separation.

== The shock and slip direction

For $v_H=(1+2/p,0,0,0,-2/p)^top$, the response $1+2/p-2g(1)/p$ lies between $-1$ and $1$. Shorter bands can only decrease its magnitude. The alternatives $x_0 plus.minus epsilon v_H$ force a shock error of at least $(1+2/p) epsilon$, even when the entire family of readings is available.

== The drag direction

On either layer $[u,v]$ choose the unique interior point $d$ with $2 d^3=u^3+v^3$. These points are $d_1=root(3,1/2)$ and $d_2=root(3,9/2)$. The weight $q_d (y)=1/2-y^2 slash (2 d^2)$ changes sign there. The sign of this weight annihilates the quadratic moment. We obtain
$ integral_u^v "sgn"(d-y)y^2 dif y=0, quad integral_u^v abs(q_d (y)) dif y=d-(u+v)/2. $
#{
  set text(size:9pt)
  let X(t)=27pt+194pt*t
  let Y(s)=48pt-61pt*s
  box(width:100%,height:91pt)[
    #for s in (-.25,0,.25,.5){
      place(top+left,line(start:(X(0),Y(s)),end:(X(2),Y(s)),stroke:(if s==0 { .9pt+grey } else {.42pt+rule})))
    }
    #for (s,a) in ((0,"0"),(.793700526,"0.794"),(1,"1"),(1.650963624,"1.651"),(2,"2")){
      place(top+left,line(start:(X(s),Y(.55)),end:(X(s),Y(-.35)),stroke:.42pt+rule))
      place(top+left,dx:X(s)-6pt,dy:73pt,text(fill:grey,a))
    }
    #for (u,d) in ((0,.793700526),(1,1.650963624)){
      let v(t)=.5-.5*t*t/(d*d)
      for i in range(110){
        let x=u+i/110
        let z=u+(i+1)/110
        place(top+left,line(start:(X(x),Y(v(x))),end:(X(z),Y(v(z))),stroke:1.45pt+(if v(x)>0 {teal} else {rust})))
      }
      place(top+left,dx:X(d)-2.3pt,dy:Y(0)-2.3pt,circle(radius:2.3pt,fill:ink))
    }
    #place(top+left,dx:90pt,dy:4pt,head[Fluid])
    #place(top+left,dx:282pt,dy:4pt,head[Solid])
    #place(top+left,dx:3pt,dy:13pt,text(fill:grey)[0.5])
    #place(top+left,dx:11pt,dy:43pt,text(fill:grey)[0])
    #place(top+left,dx:431pt,dy:72pt,text(fill:grey)[$y$])
  ]
}
#caption[Figure 2.][The two weights $q_(d_i)$ on their respective layers. The dots mark the changes of sign. Matching either sign pattern at full contrast would require a jump in the window width.]

Put $A=-1 slash (6d_1^2)$, $B'=-7 slash (6d_2^2)$ and $v_D=(-(1+p/2)(1+A+B'),1,A,B',0)^top$. Then
$ a(g) v_D = sum_(i=1)^2 integral_(i-1)^i (g(y)-1-p/2) q_(d_i) (y) dif y. $
Its absolute value is bounded by $p C slash 2$ with $C=d_1+d_2-2$. In fact each admissible $g$ gives a strict inequality. Equality would force opposite extreme widths on the two open sides of each cut, which violates continuity. With $v=2v_D slash (p C)$ the alternatives $x_0 plus.minus epsilon v$ force an error of at least $2 G epsilon slash (p C)$ in a target entry attaining gain $G$.

#lead[Why adaptivity cannot remove the strict gap.][Follow any finite decision tree using the exact central answers. The maximum absolute response to $v$ on this path is strictly below one. Replace $epsilon$ in the two displacements by a slightly larger number, still inside Lemma 2 and within the noise budget on those rows. For each state keep the central answers there and report its own truth elsewhere. Both states produce the same path. Thus every finite strategy incurs strictly more than $2G epsilon slash (p C)$ for small positive noise.]

#mini[The sign cancellation is a one-moment instance of the principle behind the Hobby-Rice theorem #src(3,<r3>). The finite-path argument is related to the bounded-noise lower bound in Plaskota and Siedlecki #src(4,<r4>).]

#linebreak-section(6)[How the lower bounds are reached]

Consider the following limiting responses on the full reference band. The first two come from physical windows with constant half-widths $1$ and $1+p$. Write the readings as $r_0,dots,r_4$ in this order.
$ r_0=Q, quad r_1=Q+p(D+F+S+L), $
$ r_2=Q+p/2 ((1+C)D+F+S), quad r_3=Q+p/2 ((1-C)D+F+S), $
$ r_4=Q+p(D/2+F). $
Within each layer the third window is wide below the cut $d_i$ and the fourth is wide above it. Both are narrow at $y=1$. The last row uses a wide lower layer and a narrow upper layer with the same narrow seam. These idealizations describe limits of smooth windows, as constructed in Section 7.

== Countable upper bound

Invert the displayed equations. With $k_0=1 slash (2C)$ the inverse is $M_0/p$ where
$ M_0=mat(
 p+1,-1,0,0,0;
 0,0,2 k_0,-2 k_0,0;
 -1,0,-k_0,k_0,1;
 -1,0,1-k_0,1+k_0,-1;
 1,1,-1,-1,0
). $
The absolute row sums before division are $p+2,2/C,2+1/C,2+1/C,4$. Since $0<C<1/2$, the drag row dominates the last two distributed rows and the slip row. Taking account of $X,Y,Z$ changes the largest possible sum to $max(p+2,2 G slash C)$.

For each reading take the limit superior along a sequence of physical windows whose exact responses approach the corresponding $r_i$. The reported sequence can oscillate, yet its limit superior is within $epsilon$ of $r_i$. The five resulting numbers give the upper bound in Theorem 3. This construction uses the whole sequence of reports and makes no assertion about a stopping test for the limit superior.

#lead[A cancellation check.][Subtract $r_3$ from $r_2$ to obtain $p C D$. Thus the two signs of the difference realize the factor $2 slash (p C)$ under separate errors in the two limiting readings. A shared additive offset would disappear in this difference. The error model allows the signs to differ.]

== The exact number of queries

With fewer than five queries along the central path there is a common null vector of maximum norm one. Move in both directions by a fixed small radius inside the physical neighborhood. The answers can coincide even without noise, while one heat differs by twice that radius. The bound $G<=1/d_T$ permits a single small-noise threshold for all histories. Thus at least five queries are necessary. Section 5 also rules out every finite budget when $2G slash C >= p+2$. In the strict reverse regime the finite construction on the next two pages completes the proof of Theorem 3.

#linebreak-section(7)[A smooth instrument with three parameters]

Choose a transition width $Delta>0$ and centers $a_0,b_0$. Set $l=1-Delta/2$ and $u=1+Delta/2$. Each ramp $J_c$ goes from zero to one on $[c-Delta/2,c+Delta/2]$. Inside it use $3t^2-2t^3$ for $t=(y-c+Delta/2)/Delta$, and extend constantly outside. Require the ramps centered at $a_0,l,u,b_0$ to be ordered, with disjoint interiors inside $[0,2]$. The two constant windows and the following three masks give the instrument.

#{
  set text(size:9.7pt)
  let X(y)=192pt+116pt*y
  let Y(i,s)=26pt+39pt*i - 19pt*s
  let h=.10
  let J(c,y)={
    let t=calc.max(0.,calc.min(1.,(y - c + h/2)/h))
    3*t*t - 2*t*t*t
  }
  let M(i,y)=(
    1 - J(.75,y) + J(1.05,y) - J(1.65,y),
    J(.75,y) - J(.95,y) + J(1.65,y),
    1 - J(.95,y)
  ).at(i)
  box(width:100%,height:127pt)[
    #for i in range(3){
      for j in (0,1){
        place(top+left,line(start:(X(0),Y(i,j)),end:(X(2),Y(i,j)),stroke:.43pt+rule))
        place(top+left,dx:180pt,dy:Y(i,j)-5pt,text(fill:grey,str(j)))
      }
      for j in (0,1,2){
        place(top+left,line(start:(X(j),Y(i,1)),end:(X(j),Y(i,0)),stroke:.43pt+rule))
      }
      for k in range(180) {
        let y=k/90
        let z=(k+1)/90
        place(top+left,line(start:(X(y),Y(i,M(i,y))),end:(X(z),Y(i,M(i,z))),stroke:1.55pt+teal))
      }
      place(top+left,dx:X(1)-2.1pt,dy:Y(i,0)-2.1pt,circle(radius:2.1pt,fill:rust))
    }
    #for (i,d) in ((0,[$1-J_(a_0)+J_u-J_(b_0)$]),(1,[$J_(a_0)-J_l+J_(b_0)$]),(2,[$1-J_l$])){
      place(top+left,dx:3pt,dy:Y(i,.8),head[Mask #str(i+2)])
      place(top+left,dx:45pt,dy:Y(i,.8),d)
    }
    #for j in (0,1,2){place(top+left,dx:X(j)-2pt,dy:111pt,text(fill:grey,str(j)))}
    #place(top+left,dx:435pt,dy:111pt,text(fill:grey)[$y$])
  ]
}
#caption[Figure 3.][For each mask $m$, set $g=1+p m$. The two constant masks are 0 and 1. The curves show $Delta=1/10$, $a_0=3/4$ and $b_0=33/20$. All three red dots at the seam correspond to $g(1)=1$.]

Each ramp stays in $[0,1]$ and has derivative zero at both ends. Between successive transitions the masks take only zero or one, so the nonoverlap condition guarantees the cap even away from the seam. Explicitly it suffices to test
$ Delta/2 <= a_0 <= 1-3Delta/2, quad 1+3Delta/2 <= b_0 <= 2-Delta/2. $
The seam remains narrow while the two masks centered on the cuts sample nearly complementary portions of the layers. This distinction between a trace and distributed moments is needed in the limit.

== Computing the moments exactly

Write $q(c)=c^3+3 c Delta^2 slash 20$. For a complete ramp inside a layer the integrals of $1-J_c$ from zero to any point past its end, against $1$ and $3 y^2$, are $c$ and $q(c)$. Indeed the transition primitive for the $j$th power of the ramp coordinate is $3t^(j+3)/(j+3)-2t^(j+4)/(j+4)$. Expanding $y^2$ gives the moment formula. Subtract the baseline reading $r_0$ from each nonconstant reading and divide by $p$. The resulting three-vector equals $K(D,F,S)^top$, with
$ K=mat(
  (a_0+b_0-u)/2, q(a_0), (q(b_0)-q(u))/7;
  (l-a_0+2-b_0)/2, q(l)-q(a_0), (8-q(b_0))/7;
  l/2,q(l),0
). $

#lead[Proposition 4. Exact separation.][If $det K!=0$ the five readings recover the eight entries for any admissible history and any $p>0$. The same geometry serves every band after matching its length.]

#proof[Invert $K$. Set $H=((p+1) r_0-r_1)/p$ and $L=r_0-H-D-F-S$. Apply the three coefficients in Section 4. Every step is linear in the readings. This inverse also maps arbitrary vectors of five readings back to heat coordinates, though such coordinates can fail physical admissibility.]

#linebreak-section(8)[The price of a fixed layout]

Let $M/p$ denote the inverse in Proposition 4. For its three distributed rows, use each row $(a,b,c)$ of $K^(-1)$ to form $(-a-b-c,0,a,b,c)$ in $M$. The shock row is $(p+1,-1,0,0,0)$. Subtract these four rows from $(p,0,0,0,0)$ to get the slip row. Hence in $M$ only the shock row depends on $p$.

#lead[Theorem 5. Unequal error bars.][Write $A=(P M)/p$ for the eight-row decoder. For reading errors $abs(e_j)<=d_j$ the optimal componentwise guarantee for this instrument is
$ m_i=sum_(j=0)^4 abs(A_(i j)) d_j. $
The upper bound applies at every scale. Necessity holds for all sufficiently small $d_j>=0$ with one threshold for all histories and time grids of the given interior experiment.]

#proof[More generally, let the physical target be $A$ times the exact readings and suppose the range of exact readings contains a box of radii $d_j$ centered at $y_0$. The triangle inequality proves sufficiency. For target $i$ take the vertex $z_j=d_j "sgn"(A_(i j))$ with either sign for zero entries. The two exact data $y_0 plus.minus z$ can yield the same report $y_0$. Their $i$th targets differ by $2m_i$. This argument applies to every decoder. Lemma 2 and invertibility of the five-window response supply such a box, independently of the output path.]

The two bounds play different roles. The upper bound applies to every reported vector compatible with the specified error bars. The lower bound asserts that no algorithm can improve a coordinate uniformly over all compatible experiments. A particular reading near a physical boundary may permit a smaller conditional interval.

== Completing the finite construction

Let $U_i$ be the absolute row sums of $M$, let $U$ be the largest over $D,F,S,L$, and let $U_D$ be the drag sum. For equal errors the exact gain of this layout is
$ K_"fix" = max(p+2,U,G U_D)/p. $
Take $Delta$ to zero with $a_0,b_0$ tending to $d_1,d_2$. The determinant of $K$ tends to $-C/2$, and $M$ tends to $M_0$ from Section 6. Both $U$ and $U_D$ tend to $2/C$. Thus $K_"fix"$ tends to the unrestricted optimum divided by $epsilon$. If $2 G slash C < p+2$, then $G U<=p+2$ for sufficiently small transitions along this sequence. The shock row then sets the exact error, completing Theorem 3.

Conversely, the drag numerator satisfies $U_D>2/C$ for each admissible finite template. Apply the drag row of the inverse to the responses of $v_D$ from Section 5. It must return one. Since every response has absolute value strictly below $p C slash 2$, one has $1 < U_D C slash 2$. This also explains why the limiting matrix cannot be replaced by any exact finite minimizer at the tie.

#slot[Joint uncertainty.][For any joint set of perturbations $(e,f)$ in readings and additive output corrections, the feasible targets at report $y$ lie in $\{A(y-e)+f\}$ as $(e,f)$ varies over that set. Equality holds when every $y-e$ is within the attainable neighborhood. There is no need to replace a structured error set by its enclosing box.]

#linebreak-section(9)[An inverse that can be checked by hand]

Take $p=3$ and the broad ramps in Figure 3. The exact readings equal the following matrix applied to $x$. The entries are rational because the endpoints and the cubic coefficients are rational.
$ A_"obs"=mat(
 1,1,1,1,1;
 1,4,4,4,4;
 1,121/40,2269/1000,85031/35000,1;
 1,73/40,11537/5000,87581/35000,1;
 1,97/40,8941/2500,1,1
). $
Write $r=(r_0,dots,r_4)^top=A_"obs" x$. For example, $H=(4r_0-r_1)/3$, since only the shock escapes rescaling when the uniform width increases. For the drag term the exact cofactor calculation gives
$ D=(-686936 r_0+17708456 r_2-16849656 r_3-171864 r_4)/21713751. $
The coefficients sum to zero. When $x=(2,1,1,5,1)^top$, the five exact readings are
$ (10, 34, 143089/7000, 687539/35000, 70007/5000)^top. $
Substitution gives $D=1$. This is a check of the linear inverse. It does not assume that every synthetic test vector is generated by a particular physical run.

== Equal and unequal error bars

#tbl((.65fr,1.51fr,1fr,1fr,1.18fr),
  [Heat],[Exact $U_i$], [Equal], [Unequal], [Shared offset],
  [$H$],[$5$],[1.666667],[2.000000],[1],
  [$D$],[$1864048/380943$],[1.631082],[2.407072],[0],
  [$F$],[$3965000/804213$],[1.643429],[2.072627],[0],
  [$S$],[$3101000/719559$],[1.436528],[2.154792],[0],
  [$L$],[$179150608/41014863$],[1.455981],[2.160787],[0],
)
#caption[Table 2.][The last three columns give physical output radii in units of $epsilon$. The equal box has all radii $epsilon$. The unequal box has radii $epsilon (1,2,1,2,1)$. The last column uses one common offset of magnitude at most $epsilon$. Decimal entries are rounded to nearest for comparison.]

For the normalized comparison multiply the entry in the $D$ row in the relevant noise model by $1,abs(tau),abs(zeta)$ to get the three numerical radii. For equal errors and $G=1$ the sharp radius is $5 epsilon slash 3$. With the unequal box the largest error moves to drag. In the shared case, the offset vector is proportional to the first column of $A_"obs"$, so it changes only $H$. These three models have different feasible error sets. Replacing a genuinely shared offset by five unrelated error bars can overestimate the drag uncertainty substantially.

#lead[An adversarial perturbation.][For the unequal box, add $epsilon (-1,0,1,-2,-1)$ to the example readings. Its signs align with the drag coefficients. The change in the drag estimate equals
$ ((686936+17708456+2 dot 16849656+171864)/21713751) epsilon. $
Negating the perturbation reverses the error. For sufficiently small noise around any interior experiment the same directions give the two physical alternatives used in Theorem 5.]

#linebreak-section(10)[One geometry for every admissible history]

Fix $T$ and $p$. One would like to build the windows before selecting the time grid or the stopping rule. The decoder can use $N$ and $s$. The geometry must stay fixed.

#lead[Theorem 6. Common optimum.][For all histories together define
$ G_"max" (T)=max(1,1/((1+T)^2 (1-e^(-2T)))). $
For the same small positive noise regime as in Theorem 3, a finite budget $ell$ suffices to achieve the individual optimum on every history if and only if
$ ell>=5, quad p>2 G_"max" (T) slash C-2. $
The necessity holds even if the queries depend on the supplied history. Under the strict inequality one rational template of five windows achieves $(1+2/p) epsilon$ on all histories.]

#proof[If $abs(s)>=b_N$, Section 4 gives $G=1$. Otherwise $zeta>=0$ and $zeta<=b_N^2/d_T$. Bernoulli's inequality gives $(1+T/N)^N >= 1+T$, so the worst gain is achieved for one step with $s=0$. This admissible history also proves necessity by Theorem 3. For sufficiency, choose the first dyadic template satisfying
$ U-2<= A(p,G_"max" (T)), quad A(p,g)=(p+2)/g-2. $
The next section specifies the dyadic sequence. The right side exceeds $2/C-2$ strictly and $U$ tends to $2/C$. Therefore the choice exists, and $G U<=p+2$ for all histories. Apply Theorem 5 and the shock lower bound.]

== Certifying a shared layout with rational arithmetic

For rational $T,p>0$ choose an integer $m>=1$, separate from $N$. The bound $e^(-T)<(1+T/m)^(-m)$ yields the computable majorant
$ E_m=max(1,1/((1+T)^2 (1-(1+T/m)^(-2m)))). $
Use $A(p,E_m)$ as the available budget for $U-2$. A successful test certifies the common layout immediately. As $m$ grows, $E_m$ tends to $G_"max" (T)$. Thus all sufficiently fine tests succeed exactly when the strict inequality in Theorem 6 holds. One unsuccessful test alone is inconclusive.

#slot[A simple sufficient condition.][Since $e^(-T)<=1/(1+T)$, the worst gain is at most $max(1,1/(T(2+T)))$. If $T(2+T)>=1$, the gain is one on all paths. The broad design at $p=3$ then works without any history restriction.]

#tbl((1fr,1fr,1.45fr,1.45fr),
  [Duration $T$],[$G_"max"$],[Critical $p$],[Worst $R_"opt" slash epsilon$ at $p=3$],
  [0.20],[2.106420],[7.474206],[3.158069],
  [0.30],[1.311461],[3.898659],[1.966220],
  [0.35],[1.089950],[2.902352],[1.666667],
  [0.40],[1.000000],[2.497777],[1.666667],
)
#caption[Table 3.][Read the strict boundary at full precision using Theorem 6. The worst history realizes the displayed maximum of the unrestricted error. The equal last two entries hide different gains. The values here and in Figure 1 are illustrative evaluations.]

#linebreak-section(11)[An exact search and a failed design]

For a rational budget $q$ on $U-2$ test the strict inequality $q>2/C-2$ before searching. It has an exact rational decision. For $q>0$ set $z=2+2/(q+2)$. Then
$ q>2/C-2 quad arrow.l.r quad 4(z^3-5)^3 < 243 z^3. $
Indeed $z<d_1+d_2$ is equivalent to $z^3-5<3d_1 d_2 z$ by factoring the difference at $d_1+d_2$. The other factor is positive for $z>0$. Cubing preserves the sign test. This yields the bracket $2.497776576<=2/C-2<2.497776577$.

For accepted $q$, start each center at zero. At level $i=0,1,dots$ add $2^(-i)$ if the cube of the new center is at most $1/2$ or $9/2$ for the respective layer. After $k$ levels take $Delta=2^(-k)$. Test the ramp ordering, nonzero determinant and $U-2<=q$. Both centers lie within $2 Delta$ of their limits. The determinant limit and Section 8 guarantee termination. The first passing index is minimal in this sequence.

#tbl((1.25fr,1.04fr,1.33fr,1.18fr),
  [Budget $q$],[First $k$],[Transition width],[Rounded $U$],
  [$3$],[4],[$1/16$],[4.821273],
  [$5/2$],[12],[$1/4096$],[4.499521],
  [$2.498$],[16],[$1/65536$],[4.497972],
  [$A(3,E_8)$ at $T=7/20$],[10],[$1/1024$],[4.503533],
)
#caption[Table 4.][The first three tests use $G=1$. The final row covers all paths. The indices are kernel-checked. The rounded values illustrate the rational row tests.]

#lead[Example 7. An optimum lost by stopping.][At $T=7/20$, $p=3$, one step with $s=0$ gives $G approx 1.089950$. The broad template of Section 9 has $G U_D slash 3 approx 1.777798 > 5/3$. No decoder using these windows attains $5 epsilon slash 3$ for small positive noise. With $m=8$ the shared test selects $k=10$ and centers $203/256,845/512$. It certifies the optimum $5 epsilon slash 3$ even for this path.]

A rational inequality proves the failure. From $exp(-7/40)>=33/40$,
$ G U_D >= (1864048 slash 380943)/((1+7/20)^2 (1-(33/40)^4)) > 5. $
For the successful layout the rational reserve is $A(3,E_8) approx 2.519529$, which exceeds $U-2 approx 2.503533$. At $m=4$ the reserve is only $2.454458$, below the threshold. Increasing the precision of the certificate changes neither the physical duration nor the chosen numerical history.

== Existence across Mach numbers

For every positive duration, positive radius and density, gas exponent $gamma>1$, incoming normal Mach $N_s>1$, laboratory Mach $M>=0$ and signed incident curl $omega$, one can select a drive, frame, profile and tension $sigma=R/(2 gamma)$ realizing the hypotheses. The speed and curl readings apply at $y=-1/2$. The downstream curl is $omega/r$ with $r$ from Section 2. The construction allows the drive to depend on the duration. If $M=0$ the normal Mach relative to the moving front is still supersonic.

#linebreak-section(12)[A second comparator with physical outflow]

An open cell uses the same mass pair, with an imposed energy outflow
$ 2 u^2 e^(-2t) + (B alpha^2)/(12 m^2) (2 nu - k t). $
Here $m>=1$ is now the number of midpoint panels per shear layer. The first term uses an exact relaxation law. The second accounts for the midpoint deficit of the two quadratic profiles. On a unit interval the midpoint approximation to the integral of $y^2$ is low by $1 slash (12m^2)$. Time stepping uses right endpoint outflow quadrature.

For $n>=1$ equal time steps let $h=T/n$, $beta=1/(1+h)$. At each step start with the old speed $q$ and iterate $v arrow.r v-((1+h)v-q)/(1+h)^2$ a total of $j>=0$ times. The $j$ sweeps together multiply $q$ by $theta_j=(1+h lambda_j)/(1+h)$, where $lambda_j=(h/(1+h))^j$. Put
$ B_n=(1-beta^(2n))/d_T, quad A_j=(1-theta_j^(2n))/d_T, quad c_h=(2h)/(e^(2h)-1). $

#lead[Proposition 8. Open-cell errors.][The three signed differences are
$ X=-(F/4+S/28)/m^2, quad Y=(B_n-c_h)D+(F/4-S/28)/(n m^2), $
$ Z=(A_j-B_n)D. $
The measured internal energy increment of this cell is $X+Y+Z$. The complete balance adds $Phi-W_c$ on the left and the five physical heats on the right.]

#proof[Write $kappa=B alpha^2 slash (12m^2)$. The continuous cell releases kinetic energy $D$, offset by the exponential outflow. The remaining storage change is $-kappa (2 nu T-k T^2/2)=X$. The solved path releases $B_n D$ and the stopped path $A_j D$. The right rectangle rule for the exponential sums to $c_h D$, while the linear outflow integral falls by $kappa k T h/2=(F/4-S/28)/(n m^2)$. Taking the differences yields the formulas.]

== Signs and cancellation

The inequalities $0<B_n-c_h<min(h,1)$ and $-lambda_j < A_j-B_n<0$ hold for positive time steps. The shear laws give $7F/2<S<7F$ in the interior. Thus $X<0$, $Y>0$, $Z<0$ for finite $j$. The spatial term has changed sign relative to Section 4. Write
$ X+Y+Z=(A_j-c_h) D - ((n-1) F/4 + (n+1) S/28)/(n m^2). $
The subtracted term is strictly positive. The drive allows arbitrary $W>0$ at fixed $H,F,S,L$, hence every $D>0$. Cancellation is possible exactly when $A_j>c_h$. This holds for every grid once $j>=2$ (see #mono[Port.two_suffice]).

#lead[Cancellation in one step.][Set $T=7/20$, $m=n=1$ and $j=2$. Here $A_2>c_h$. For any interior reference experiment keep $H,F,S,L$ fixed and set $D=S slash (14(A_2-c_h))$ by changing the drift speed. The new solution has $X+Y+Z=0$. For the illustrative ratio $S=5F$, the three terms in units of $F$ are approximately
$ (-0.428571, quad +0.548828, quad -0.120256). $
Their sum vanishes exactly before rounding. Varying the drift is essential. The example does not assert cancellation for all physical inputs.]

#mini[This is a model with a matched outflow, a single cell and layer quadrature. The cost of obtaining the outflow law and the error of a full shock-capturing mesh remain separate questions.]

#linebreak-section(13)[Transferring the sharp radius to the open cell]

The open-cell target retains the five heats exactly. It therefore inherits a lower bound for estimating those heats. An upper bound in the opposite direction depends on the errors created when the three additional coordinates are formed.

#lead[Theorem 9. Transfer by an isometry.][In the interior experiment the unknown-amplitude, globally capped observation model has the small-noise lower bound
$ R_0=epsilon max(1+2/p,2/(p C)) $
for every $m,n>=1$ and finite $j>=0$. If
$ B_n-c_h+2/(7 n m^2)<=1, $
the least radius is $R_0$. It is attained with at most $ell$ queries exactly when $ell>=5$ and $p>2/C-2$. One noise threshold works uniformly on this set of grids. In particular the condition holds when $h<=1$.]

#proof[The first five coordinates pass through unchanged. In the final three coordinates the absolute row sums of the map from heats to errors are, in order,
$ 2/(7m^2), quad B_n-c_h+2/(7 n m^2), quad abs(A_j-B_n). $
The last is less than one by Section 12. Thus on the specified set the whole map is an isometry for the maximum norm. The normalized target with $G=1$ has the same property. One can discard the last three coordinates and compute their replacements from the first five. On a finite survey this changes only the output at each leaf. Passing from the open cell to the normalized target never increases the error bound. The converse follows under the displayed inequality. Apply Theorem 3. Finally, $h<=1$ gives $c_h>=2/7$, and $B_n<1$ yields the sufficient condition.]

== Known amplitude is a different experiment

If $u$ is supplied exactly, $D=u^2 d_T$ is known. The comparison in #mono[Port.joint] then permits any positive $C^1$ width with the bound $1<=g(1)<=1+p$ imposed only at the seam. The least small-noise radius on the same grids is $(1+2/p) epsilon$ in this expanded class. For noiseless data, every grid needs exactly four queries with this prior, versus five without it, even in the expanded class.

== Combining the two parts of the calculation

For a fixed invertible thermal instrument one can multiply the open-cell map by $M/p$ from Section 8. In particular the time row to use in Theorem 5's box argument is
$ 1/p ((B_n-c_h)M_D + 1/(n m^2)(M_F/4-M_S/28)). $
Take absolute values after combining the rows. Bounding each contribution separately before summation may discard a cancellation. This application uses the general #mono[Port.sharp_box] argument. Its range hypothesis follows from Lemma 2 and the invertible thermal observation law.

#slot[What the grid test decides.][Failure of the isometry test means an arbitrary heat error vector can be amplified. It does not imply a worse optimum over thermal windows. A designed inverse may avoid the offending directions. The companion paper WP 37 addresses the unrestricted open-cell grid problem by changing the window design.]

#linebreak-section(14)[Relation to earlier work]

#slot[Optimal recovery.][Ettehad and Foucart #src(5,<r5>) derive linear recovery rules with a reproduction constraint and a noise penalty. The absolute row sums here are the box-noise case. The substantive issue is whether physically feasible data contain the opposite perturbations that make this penalty necessary. Lemma 2 supplies them in a neighborhood even with the mechanical transfers and trace observations fixed.]

#slot[Finite support.][For observable linear systems with compact delay intervals, Baranowski #src(6,<r6>) separates exact from minimax state reconstruction. At most $d^2$ samples attain the full-history optimum for the maximum norm in the stated $d$-dimensional setting. Here the smooth-window rows miss a supporting face. Were the row set compact, the continuous absolute response to the drag direction would attain its supremum. Section 5 gives a strict gap at every row, while Section 6 approaches equality.]

#slot[Nonattainment.][Filmus, Moran and Nesterova #src(7,<r7>) show positive excess error at finite adaptive budgets for an adversarial Euclidean reconstruction problem in fixed dimension at least two. Here the infimum at five queries already agrees with the unrestricted optimum. In one regime every finite strategy still misses it. Privat, Trélat and Zuazua #src(8,<r8>) give a sharp attainment condition for observation subsets in a wave equation. Their geometry and modal observability objective differ from the present width constraint and integrated thermal targets.]

#slot[Thermal sensing.][Aarset and Nguyen #src(9,<r9>) optimize final-time sensor placement for a heat-source inverse problem by minimizing the trace of posterior covariance. Here the measurements integrate a moving thermal balance and the loss is a deterministic maximum over eight entries. The fixed noise budget does not price transition width, acquisition time, area or calibration. A design with narrow ramps can be mathematically optimal and impractical.]

== References

#block[
#set text(size:10.2pt)
#set par(leading:5.1pt,spacing:6pt)
#ref(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/pdf/astro-ph/0305164#page=9")[Cosmological shock waves and their role in the large scale structure of the universe]. Eq. (3).] <r1>
#ref(2)[J. H. Chaudhry, D. Estep and S. Tavener (2022). #link("https://arxiv.org/pdf/2111.00606v2#page=14")[A posteriori error analysis for a space-time parallel discretization of parabolic partial differential equations]. Theorem 3, Eqs. (55)-(56).] <r2>
#ref(3)[O. Lazarev and E. H. Lieb (2014 preprint version). #link("https://arxiv.org/pdf/1205.5059v3#page=1")[A smooth, complex generalization of the Hobby-Rice theorem]. Introduction and Theorem 1.1.] <r3>
#ref(4)[L. Plaskota and P. Siedlecki (2023). #link("https://arxiv.org/pdf/2303.16328v1#page=5")[Worst case tractability of linear problems in the presence of noise: Linear information]. Section 3.] <r4>
#ref(5)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/pdf/2004.00192v1#page=10")[Instances of computational optimal recovery: Dealing with observation errors]. Theorem 4.] <r5>
#ref(6)[J. Baranowski (2026). #link("https://arxiv.org/pdf/2610.26326v1#page=4")[Beyond observability: Sharp sample bounds for minimax state reconstruction]. Preprint, Proposition 1 and Theorem 1.] <r6>
#ref(7)[Y. Filmus, S. Moran and E. Nesterova (2026). #link("https://proceedings.mlr.press/v336/filmus26a.html")[Optimal reconstruction from linear queries]. PMLR 336, 2428-2476, Main Theorems 1 and 2.] <r7>
#ref(8)[Y. Privat, E. Trélat and E. Zuazua (2013). #link("https://paginaspersonales.deusto.es/enrique.zuazua/documentos_public/archivos/publicaciones/optimobswave.pdf#page=5")[Optimal observation of the one-dimensional wave equation]. Theorem 1 and Corollary 1.] <r8>
#ref(9)[C. Aarset and T. T. N. Nguyen. #link("https://www.ddm.org/DD29/proceedings/ID17_pages.pdf#page=1")[FEM-based A-optimal sensor placement for heat source inversion from final time measurement]. DD29 proceedings, Sections 1 and 2.] <r9>
#ref(10)[S. Boldo et al. (2012 research report). #link("https://arxiv.org/pdf/1212.6641v3#page=19")[Trusting computations: A mechanized proof from partial differential equations to actual program]. Theorems 4.1, 5.1, 5.2 and Section 6.] <r10>
]

#linebreak-section(15)[Formal scope and reproduction]

#slot[Reading the proofs.][The formal development is in #mono[research/proofs/formal]. Names below omit the common #mono[Impact] prefix and the #mono[.lean] extension. The declaration index #mono[records/aperture/claims.tsv] maps paper results to exact source names. Each source carries explicit axiom queries.]

#tbl((1.02fr,1.56fr,1.68fr),
  [Paper result],[Module],[Declaration],
  [Proposition 1],[CylinderRimResponse],[shape_response],
  [Lemma 2],[CylinderRimPhysical],[physical_interior],
  [Section 4],[CylinderRimFactor],[solver_book],
  [Theorem 3],[LensExactPhase],[all_paths, finite_all_paths],
  [Sections 5 and 6],[LensExactObstruction],[finite_gap, insufficient],
  [Section 6],[LensExactCountable],[countable_upper],
  [Proposition 4],[LensExactPhysical],[exact_eight],
  [Theorem 5],[LensExactLocal],[sharp_box],
  [Section 8],[LensExactImage],[exact_images],
  [Section 9],[LensExact],[broad_inverse, broad_costs],
  [Theorem 6],[LensExactCommon],[common_iff, common_phase],
  [Section 10],[LensExactShared],[shared_complete],
  [Example 7],[LensExact],[shared_example, broad_failure],
  [Section 11],[LensExactMach],[arbitrary_mach],
  [Proposition 8],[PortBand, PortOutput],[band_lift, read_sum],
  [Theorem 9],[PortPrice],[joint, lower_all_steps],
  [General box rule],[PortBox],[sharp_box],
)
#caption[Table 5.][The three entry modules are #mono[ImpactLensExact], #mono[ImpactPortPrice] and #mono[ImpactPortBox]. They share a physical and mathematical foundation.]

== Independent replay

From #mono[research] use Python 3.10 or later, Lean 4.19.0 and the pinned mathlib project. Fetch the dependency cache once. Omit that step when #mono[MATHLIB_PROJECT] already points at a matching checkout.
#block(inset:8pt,fill:tint,width:100%)[
#mono[(cd proofs && lake update && lake exe cache get)] \
#mono[python3 -B verify.py aperture --list] \
#mono[python3 -B verify.py aperture]
]
The archived audit covers 618 local modules, 4,530 named axiom queries and 7,795 theorem declarations including generated declarations. The final count is reproduced by the kernel replay. The allowed proof axioms are #mono[propext], #mono[Classical.choice] and #mono[Quot.sound]. Shared declarations count toward several papers.

#slot[Boundaries.][The proof covers real-valued laws and the indicated rational decisions. A whole floating-point pipeline would need additional analysis, as exemplified by Boldo et al. #src(10,<r10>). The decimal illustrations, prose and literature comparison are outside the kernel. The construction does not prove existence or uniqueness for arbitrary shock, vortex, free-interface and deformable-solid data. Priority of discovery remains open.]

#mini[Preprint for review. AI assistance was used in the mathematical development, formalization and writing.]
