#import "style.typ": *
#show: paper.with(
  id: "WP 37",
  title: "When five thermal slits attain the sharp error bound",
  short: "Optimal recovery of five heats and three numerical errors",
  date: "30 December 2026",
)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let note(name,body)=block(above:8pt,below:8pt)[#head(name)#h(.4em)#body]
#let C = 4.49777657600596
#let pc = C - 2
#label[Abstract] \
We determine how accurately a moving control volume can distinguish shock, drag, liquid viscosity, solid viscosity and slip heating. Its axial half-width varies between $1$ and $1+p$. For a family of three-dimensional weak solutions, we give the exact worst-case error at sufficiently small positive noise. Without an initial drag measurement, five $C^1$ slits attain this error precisely above a critical width. At or below it, five slits approach the optimum arbitrarily closely, yet every finite adaptive procedure misses it. Exact initial amplitude makes four slits optimal for every $p>0$. One reconstruction also bounds three signed numerical errors on every grid of a matched comparison model. We prove the results in Lean.

= 1#h(.65em)The price of an unknown initial amplitude

Each scalar reading has absolute error at most $epsilon$. The target consists of eight energies and the loss is the largest absolute error among them. Put
$ d_1 = root(3,1/2), quad d_2 = root(3,9/2), quad Delta = d_1 + d_2 - 2, quad p_* = 2/Delta - 2. $
#lead[Theorem 1.][For each interior experiment of Sections 2–4 and $p>0$, there is a $delta>0$ independent of the grid. For $0 <= epsilon <= delta$ the least uniform error equals $K epsilon$, for one grid or all grids together. The table gives exact finite attainment conditions for $0 < epsilon < delta$.]
#tbl((1.15fr,1.65fr,1.4fr),
  [Initial amplitude $U$], [Sharp factor $K$], [Finite budget $l$ suffices iff],
  [Unknown], [$max(1+2/p, 2/(p Delta))$], [$p>p_*$ and $l>=5$],
  [Known exactly], [$1+2/p$], [$l>=4$],
)
#{
  set text(size:9.3pt)
  let X(p)=27pt + (p - 1)*94pt
  let Y(k)=108pt - (k - 1)*24pt
  box(width:100%,height:135pt)[
    #for n in range(1,6){
      place(top+left,dx:10pt,dy:Y(n)-4pt,text(fill:grey,str(n)))
      place(top+left,line(start:(X(1),Y(n)),end:(X(5),Y(n)),stroke:.48pt+rule))
      place(top+left,dx:X(n)-2pt,dy:114pt,text(fill:grey,str(n)))
    }
    #place(top+left,dx:7pt,dy:-5pt,head[$K$])
    #place(top+left,dx:421pt,dy:114pt,head[$p$])
    #place(top+left,line(start:(X(pc),Y(5)),end:(X(pc),Y(1)),stroke:(paint:grey,thickness:.7pt,dash:"dashed")))
    #place(top+left,dx:X(pc)+5pt,dy:8pt,head[$p_* approx 2.49778$])
    #for (f,start,stop,col) in (
      (p=>1+2/p,1,5,teal),(p=>C/p,1,pc,rust)){
      for i in range(180){
        let a=start+(stop - start)*i/180
        let b=start+(stop - start)*(i+1)/180
        place(top+left,line(start:(X(a),Y(f(a))),end:(X(b),Y(f(b))),stroke:(thickness:1.8pt,paint:col,cap:"round")))
      }
    }
    #place(top+left,dx:51pt,dy:27pt,text(fill:rust,weight:"bold")[Unknown $U$])
    #place(top+left,dx:43pt,dy:94pt,head[Known $U$])
    #place(top+left,dx:264pt,dy:56pt,head[Same factor for both])
    #place(top+left,dx:X(pc)-3.4pt,dy:Y(C/pc)-3.4pt,circle(radius:3.4pt,stroke:1.1pt+rust,fill:white))
  ]
}
#caption[Figure 1.][The curves meet at $p_*$. The open circle marks the loss of finite attainment for unknown $U$ at equality. Absolute bounds hold for a prescribed family of heat measurements and numerical comparisons. No reference flow solution enters either decoder.]

#note[Two examples.][If $p=1$, the best factors are about $4.498$ and $3$. With $p=3$, both are $5/3$. Initial calibration still saves one reading. At $p=p_*$, calibration changes whether a finite optimum exists even though the error factors agree.]

The proof has two parts. We first extract the exact measurement law and a physical neighborhood of admissible perturbations. We then construct a common set of slits whose inverse controls a sixth linear combination of the five heats. This extra condition prevents a loss of accuracy on coarse grids.

#linebreak-section(2)[A shock crossing a curved material interface]

#note[Experiment.][In coordinates $(X,y,z)$ moving at velocity $v$, put a shock at $X=0$ and restrict to $abs(z)<R/2$. The liquid below $y=-1-sqrt(R^2-z^2)$ meets gas above it. Gas meets another liquid at $y=0$. A deforming solid slides on the latter at $y=1$ and extends to $y=2$. All lengths are scaled by the layer thickness. The shock cuts each region.]

Take gas exponent $gamma>1$, incoming shock-relative normal Mach $N>1$, radius $R>0$, surface tension $sigma>0$ and $sigma/R < 1/gamma$. The last condition keeps absolute pressure positive on the low-pressure side of the curved interface. The upper liquid and solid in the existence construction share a stiffened equation of state with initial density $rho_0>0$, exponent $gamma_s>1$, and pressure offset $p_infinity >= 0$. Their initial pressure is $1/gamma$. More generally the recovery argument allows distinct fitted material laws with solid exponent no greater than the liquid exponent and a common longitudinal shock record.

For shear $alpha$, viscosity parameter $nu$, stiffness $k$, slip $V$ and drift $W$, all strictly positive, the upper layers carry two streams with exchange parameter $0<xi<1$. Put $s=0$ in the liquid and $s=1$ in the solid. Their third velocity components and dynamic viscosities are
$ u_3^plus.minus = alpha (y^2/2+nu t)+s V plus.minus W exp(-t), quad mu_s = rho (nu-s k t). $
Here $rho$ is the layer density on either side of the wave. Elastic traction grows as solid viscous traction falls. The deformation gradient has diagonal $(J,1,1)$ and entry $F_(32)=alpha t y$ in one-based indices, with $rho J=rho_0$. Let $J_0=(gamma_s-1)/(gamma_s+1)$ and $P_s=1/gamma+p_infinity$ for the common law. Use a strict observation horizon
$ 0<T<T_* = min(nu/k, J_0^2/(10 alpha), P_s/(10 rho_0 k alpha)). $

#lead[Theorem 2.][Prescribe the laboratory Mach $M>=0$, transverse boost $(v_y,v_z)$ and signed incident gas vorticity $omega$ at $y=-1/2$. This family realizes them together with $N$ and the recovery statements exactly when $M=0$ implies $v_y=v_z=0$. A single realization works for every interior time, band and $p>0$.]

#proof[Choose sound speed $u>0$ and the axial boost to satisfy
$ M^2 u^2 = (N u+v_X)^2+v_y^2+v_z^2. $
For $M>0$, first enlarge $u$ to dominate the transverse speed after multiplication by $M$. For $M=0$ use $v_X=-N u$ once the transverse components vanish. A positive $C^2$ profile $A$ takes value $u$ at the sample and any prescribed finite list of heights, stays within any prescribed positive tolerance of $u$, and has $A'(-1/2)=-omega/N$. The downstream curl equals $omega$ divided by the gas compression ratio. The branch and interface laws below complete the construction.]

The term “all Mach” concerns the incident laboratory reading. In every case the compressive wave remains supersonic in the incoming normal frame.

== Where the curvature enters

The transverse velocity gives surface power per projected area
$ sigma/R (v_y - z/sqrt(R^2-z^2) v_z). $
A localized test detects nonzero power somewhere on the arc exactly when $(v_y,v_z)!=(0,0)$. This power is part of mechanical accounting. Keeping the frame fixed or changing it cannot create a sixth independently adjustable heat source. The gas vorticity in this experiment comes from shear, with no assumption of a localized vortex core.

#linebreak-section(3)[From weak balance to a scalar slit reading]

Use $u$ for stream velocity in this section. For each smooth branch write $E=e+Psi(F)+abs(u)^2/2$ for specific total energy, $q$ for conductive heat flux, $bold(T)$ for Cauchy stress and $(f,s)$ for resistance and energy exchange. With $D_t=partial_t + u dot nabla$, the branch equations are
$ partial_t rho + nabla dot (rho u) &= 0, & D_t F &= (nabla u) F, \
  partial_t (rho u) + nabla dot (rho u ⊗ u - bold(T)) &= -f, \
  partial_t (rho E) + nabla dot (rho E u + q - bold(T)^top u) &= s. $
The stress contains pressure, stored-energy stress $rho (partial_F Psi) F^top$ and Newtonian viscous stress. The resistance force uses a symmetric nonnegative coefficient on each pair of streams. Its sign convention is $f_i=sum_j r_(i j)(u_i-u_j)$. The total energy exchanges sum to zero. Subtracting kinetic and stored energy rates, then summing over streams, leaves pressure work, viscous dissipation and $sum_(i,j) r_(i j) abs(u_i-u_j)^2/2$.

#note[Across the interfaces.][The construction checks the one-sided flux laws and the distributional balances with surface loads. The front contributes irreversible heat after subtracting the isentropic increment. Slip at $y=1$ contributes tangential traction times relative speed. The curved interface carries isotropic tension. The proof includes entropy inequalities for each stream and for the mixture, and positive second variation of the solid energy along nonzero rank-one deformation or entropy variations in the stated time window. It uses the particular heat fluxes of the constructed fields.]

Fix a transverse band $-R/2<=a<b<=R/2$. A slit is a positive $C^1$ half-width $g(y)$ defining the moving observation region
$ 0<t<T, quad -2-R<y<2, quad a<z<b, quad abs(X)<g(y). $
The reading is the net flux of the summed caloric space-time current $(rho e,rho e u+q)$ through the entire boundary, including temporal faces, less reversible work in that chamber. The error budget applies after this subtraction. The unit slit $g=1$ defines the five positive integrals $x=(H,D,F,S,L)$ for shock, drag, liquid viscosity, solid viscosity and slip. Hereafter $F$ denotes the liquid heat.

#lead[Lemma 3.][The slit returns the following linear functional of the unit-slit heats.
$ Lambda_g x = H + D/2 integral_0^2 g(y) dif y + 3 F integral_0^1 g(y)y^2 dif y
  + (3S)/7 integral_1^2 g(y)y^2 dif y + g(1)L. $]

#proof[The weak balance on the cell gives the five source integrals. The shock at $X=0$ stays within every slit. The drag density is uniform in height across the two upper layers. Each viscosity term has height factor $y^2$ and slip is supported on $y=1$. Axial integration on the two sides multiplies these four terms by $g(y)$. Normalizing the three volume moments by their values for $g=1$ gives the coefficients displayed.]

An admissible scan may change frame and use any band $[a',b']$ in the core with $b'-a'<=b-a$. Its response is $(b'-a')/(b-a)$ times $Lambda_g x$. The apparatus integrates heat and work. A single point temperature does not supply this datum.

#{
  set text(size:9.4pt)
  box(width:100%,height:108pt)[
    #for (y,h,c,txt) in (
      (1,21,tint,[Deforming solid with two streams]),
      (22,21,rgb("#e2edfb"),[Liquid with two streams]),
      (43,33,rgb("#f9f3e8"),[Gas, sampled at $y=-1/2$]),
      (76,27,rgb("#e2edfb"),[Liquid below the capillary surface])){
      place(top+left,dx:46pt,dy:y*1pt,rect(stroke:none,fill:c,width:155pt,height:h*1pt))
      place(top+left,dx:218pt,dy:(y+h/2-4)*1pt,txt)
    }
    #for (y,txt) in ((1,[$2$]),(22,[$1$]),(43,[$0$]),(76,[$-1-R$])){
      place(top+left,dx:0pt,dy:y*1pt-4pt,text(fill:grey,txt))
      place(top+left,line(start:(40pt,y*1pt),end:(201pt,y*1pt),stroke:.55pt+grey))
    }
    #place(top+left,line(start:(46pt,22pt),end:(201pt,22pt),stroke:1.5pt+teal))
    #place(top+left,line(start:(123.5pt,1pt),end:(123.5pt,103pt),stroke:1.6pt+rust))
    #place(top+left,dx:120.5pt,dy:48.25pt,circle(radius:3pt,fill:rust))
    #place(top+left,dx:134pt,dy:49pt,text(fill:rust,weight:"bold")[Shock])
  ]
}
#caption[Figure 2.][Schematic section at $z=0$ in the moving frame. The green seam produces slip heat. The lower interface follows a circular arc as $z$ varies. The vertical shock intersects every layer.]

#linebreak-section(4)[What the admissible alternatives can change]

Let $rho_-$ and $rho_+$ denote the pre- and post-shock densities of the upper layers. Introduce a mass factor $B=2(b-a)(rho_-+rho_+)$ and initial amplitude $U=sqrt(B)W>0$. Direct integration of the smooth shear branches and the seam law gives
$ D &= (1-exp(-2T))U^2, & F &= B alpha^2 nu T/3, \
  S &= 7/3 B alpha^2 (nu T-k T^2/2), & L &= B nu T alpha V. $
Thus one exact amplitude determines the drag total. The exponentials come from the relative velocities $plus.minus W exp(-t)$ about their mean. The factor seven in $S$ comes from integrating $y^2$ between 1 and 2.

== Side information and local freedom

Fix the arc, observation window, gas parameters, longitudinal wave record, material laws and initial viscosity parameter. Alternatives satisfy the interior conditions and the equations of Section 3 with positive absolute pressure in every boosted frame. They agree on both Mach readings and curl traces at the sample height, for both streams and all times and spanwise positions. They also agree on net mass, three momentum and total energy fluxes at time horizon $T$ for every admissible band and every frame. The initial amplitude, when supplied, is that of the actual alternative.

#lead[Lemma 4.][At any interior center $x$, some $r>0$ makes every $x+t z$ with $abs(t)<=r$ and $norm(z)_infinity<=1$ the heat vector of a physical alternative. If $z_D=0$, the alternatives have the same $U$ as the center.]

#proof[From nearby positive totals solve
$ alpha = sqrt((3 F)/(B nu T)), quad k = 2/T^2 (nu T-(3 S)/(7 B alpha^2)), quad
  W = sqrt(D/(B(1-exp(-2T)))), quad V = L/(B nu T alpha). $
Continuity preserves positive stiffness and the strict time bounds. For the shock term multiply $A(y)$ by $1+s chi(y)$ with $s>-1$, where the smooth switch $chi$ equals zero above $-1$ and one below $-2$. This leaves a neighborhood of the sample unchanged. The front contribution depends affinely on $s$, with strictly positive slope from the region below $-2$. Hence $H$ varies independently in an open interval. The net mechanical fluxes depend only on the fixed arc and frame at the chosen horizon. The local parameter range therefore contains a closed box of positive radius. Positivity of $U$ yields the last assertion.]

#note[Meaning of local sharpness.][The decoder must be accurate on the entire class of alternatives. Only the lower bound needs the box. Its radius, and hence the usable small-noise interval, can shrink as the center approaches a physical boundary. The extra finite samples used to construct the center in Theorem 2 are not additional constraints on every alternative. Fixing all drive parameters or prescribing all initial and boundary data would change the inverse problem.]

== What a competitor may observe

With unknown $U$, every slit satisfies $1<=g(y)<=1+p$ at all heights. With exact $U$ we grant competitors a larger class of positive $C^1$ slits with this bound only at the seam $y=1$. The proposed four slits satisfy the global bound. For either class the noisy data are a function $Y$ of the scan $d$, with $abs(Y(d)-Y_"true"(d))<=epsilon$ for every $d$. Errors may be adversarial and correlated. A repeated scan has the same reading. The uniform bound must hold for every such function and every alternative. A finite procedure may adapt its next scan or stop at each node of a deterministic decision tree.

#linebreak-section(5)[The three signed errors in the same balance]

The comparison model evolves two opposite streams in one open finite-volume cell. A separate midpoint rule with $m>=1$ panels per layer integrates the shear terms. After removing powers shared by both descriptions, the imposed discharge rate is
$ 2 U^2 exp(-2t) + kappa (2 nu-k t), quad kappa = B alpha^2/(12 m^2). $
The first term matches exact drag power. The second is the midpoint deficit of the quadratic shear laws. This prescription is part of the comparison. It selects a specific way to attribute the errors.

For $n>=1$ uniform steps of size $h=T/n$, the reference discrete update is backward Euler on the relative mode. Starting from the previous value $u$, apply $j>=0$ residual sweeps to the trial value $w$, initially $u$,
$ w arrow.l w-((1+h) w-u)/(1+h)^2. $
The exact implicit and stopped step multipliers, respectively, are
$ b_0=1/(1+h), quad b_j'=(1+h r_j)/(1+h), quad r_j=(h/(1+h))^j. $
Normalize by $Q=1-exp(-2T)$. Define
$ c= (2h)/(exp(2h)-1), quad f=(1-b_0^(2n))/Q-c, quad g=(b_0^(2n)-(b_j')^(2n))/Q. $
Here $g$ is a scalar coefficient local to the comparison. At $j=0$ the stopped multiplier is one, so the relative mode never decays.

#lead[Proposition 5.][With $q=1/m^2$ and $lambda=q/n$, let $A_(m n j)$ append three entries to $x$,
$ E_X &=-q (F/4+S/28), \
  E_T &= f D + lambda (F/4-S/28), \
  E_I &= g D. $
The sum $H+D+F+S+L+E_X+E_T+E_I$ equals the stopped cell’s internal energy change plus the matched exterior caloric outflow minus reversible work. The last entries are spatial, time and incomplete-iteration errors in that order.]

#proof[The continuum drag release is $Q U^2$. Right-endpoint quadrature of its rate yields $c Q U^2$ by telescoping. The integrated midpoint deficit is $kappa (2 nu T-k T^2/2)$, and endpoint quadrature reduces it by $kappa k T h/2$. Substitution of Section 4 gives $-E_X$ and the shear part of $E_T$. The implicit release is $(1-b_0^(2n)) U^2$. Replacing the implicit update by the stopped update changes this release by $g D$, giving the last entry. The matching identities for the open cell cancel the shared fluxes.]

One has $0<f<min(h,1)$ and $-r_j<g<0$. In particular $E_X<0$, $0<E_T<=h D+lambda F/4$ and $-r_j D<E_I<0$ because $S<=7F$. These are bounds on the signed model errors themselves. Section 6 concerns the additional uncertainty when they are inferred from noisy measurements.

== A zero sum can conceal three errors

Vary $W$ alone. The other four heats stay fixed and $D$ ranges over all positive values. The errors sum to zero if and only if
$ (f+g)D = (q-lambda)F/4+(q+lambda) S/28. $
The right-hand side is strictly positive. A cancelling alternative therefore exists precisely when $f+g>0$, which always holds after at least two sweeps. No individual error then vanishes. Agreement of the total with the exact heat sum is insufficient evidence for accuracy of its parts.

#linebreak-section(6)[One extra row controls every grid]

Suppose that a decoder estimates $x$ with error $e$. Taking the errors of the five heats as independent intervals would give
$ abs(E_T (e)) <= (f+2 lambda/7) norm(e)_infinity. $
The coefficient can exceed one. At $m=n=1$, as $h$ grows, $f$ tends to one. For instance, at $h=2$ the coefficient is already about $1.117$. This obstruction arises even before any numerical rounding. Keeping the correlations between the heat estimates avoids it.

#lead[Lemma 6.][If $norm(e)_infinity<=R_0$ and
$ abs(C(e))<=R_0, quad C(e)=e_D + e_F/4 - e_S/28, $
then $norm(A_(m n j) e)_infinity<=R_0$ on every grid and for every $j>=0$.]

#proof[The space and iteration errors are bounded by $2 R_0/7$ and $R_0$ respectively. Put $b=e_F/4-e_S/28$. The time error $f e_D + lambda b$ interpolates the four corners of the unit square in $(f,lambda)$.
#tbl((1.15fr,1.1fr,1.1fr,1.5fr),
  [Coefficient pair], [Time error], [Bound], [Reason],
  [$(0,0)$], [$0$], [$0$], [Origin],
  [$(1,0)$], [$e_D$], [$R_0$], [Drag bound],
  [$(0,1)$], [$b$], [$2 R_0/7$], [Shear bounds],
  [$(1,1)$], [$C(e)$], [$R_0$], [Additional row],
)
Each corner lies in $[-R_0,R_0]$ and the square is their convex hull. There is no upper restriction on $h$ in this argument.]

== A test on the inverse alone

Let $M(p)/p$ be a left inverse of a five-slit instrument. The rows $M_i$ are indexed by heat type and the columns by reading. A perturbation $eta$ in the five readings gives $e=M(p) eta/p$. To attain amplification $K$ it suffices to check
$ norm(M_i)_1 <= p K quad ("all five rows"), quad
  norm(M_D+M_F/4-M_S/28)_1 <= p K. $
Indeed $abs(M_i dot eta)<=norm(M_i)_1 epsilon$, and the same estimate holds for the combined row. Apply Lemma 6 with $R_0=K epsilon$. We call these the six row tests. They are sufficient for every grid. A particular grid may need less.

With calibrated $U$, drag is exact. Then the combined row costs at most $2/7$ of the common heat bound and the extra test follows immediately. Without calibration it will determine the shape of our last slit.

#note[Lower bounds transfer in the other direction.][Every eight-coordinate estimate contains the five heat estimates as its first five coordinates. Discarding the last three can only reduce the maximum error. Thus any pair of alternatives that defeats a heat estimator also defeats an eight-coordinate estimator.]

== Interpreting a noisy report

For example, let $hat(E)_I$ be the reported iteration term. Then $abs(E_I)<=abs(hat(E)_I)+K epsilon$. A report with $hat(E)_I< -K epsilon$ also certifies a strictly negative contribution using only the error interval. Bounds of this kind apply to each signed component. A tolerance for their sum calls for a separate calculation, since summing three intervals may triple the radius.

#linebreak-section(7)[Two indistinguishable perturbations]

An estimator sees the entire response function, or just part of it. If two alternatives admit the same noisy response and differ by $2a$ in one coordinate, some error is at least $a$. We apply this fact to opposite perturbations of the center, using the box in Lemma 4.

== Shock and slip

Take $z=(1+2/p,0,0,0,-2/p)$. Then
$ Lambda_g z=1+2/p-2g(1)/p in [-1,1]. $
This holds even with only a seam bound. The alternatives $x plus.minus epsilon z$ have common amplitude and both admit the unperturbed data. Shorter bands attenuate the response further. The unavoidable shock error is $(1+2/p)epsilon$ in both protocols.

== Drag against two shear contributions

For unknown amplitude, set $a_1=-1/(6d_1^2)$, $a_2=-7/(6d_2^2)$, $c=1+p/2$, and
$ z=(-c(1+a_1+a_2),1,a_1,a_2,0). $
The shock entry centers the two integrals,
$ Lambda_g z=sum_(i=1)^2 integral_(i-1)^i (g(y)-c) w_i (y) dif y, quad
w_i (y)=1/2-y^2/(2d_i^2). $
On each interval $[u,v]=[i-1,i]$ the point $d_i$ bisects the $y^2$ moment since $2d_i^3=u^3+v^3$. Integrating separately on either side yields
$ integral_u^v abs(w_i (y)) dif y = d_i - (u+v)/2. $
The two variations add to $Delta$. The cap gives $abs(g-c)<=p/2$.

#lead[Lemma 7.][Every individual globally capped slit obeys $abs(Lambda_g z)< p Delta/2$. Consequently the worst-case drag error is at least $2 epsilon/(p Delta)$ even when the whole family of readings is available.]

#proof[Equality in the integral estimate requires $g-c$ to equal one of the two opposite extreme values on each open interval on either side of a sign change, reversing sign at the cut. Continuity makes this impossible. Scale the perturbation by $2/(p Delta)$ to get an absolute response strictly below one. Again the two alternatives admit the center data, and the drag coordinate separates them by twice the claimed amount.]

Choose $delta$ small enough that both perturbation pairs lie in the box. This choice uses no discretization parameters. Combining the two lower bounds gives the maximum in Theorem 1. Their equality is exactly $p=p_*$. The strict inequality for each slit also explains why an optimum using infinitely many readings may escape every finite procedure.

#{
  set text(size:9.3pt)
  let X(y)=29pt + 195pt*y
  let Y(w)=62pt-89pt*w
  box(width:100%,height:116pt)[
    #for (w,txt) in ((.5,[0.5]),(0,[0]),(-.3,[−0.3])){
      place(top+left,dx:1pt,dy:Y(w)-4pt,text(fill:grey,txt))
      place(top+left,line(start:(X(0),Y(w)),end:(X(2),Y(w)),stroke:if w==0 { .85pt+grey } else { .45pt+rule }))
    }
    #for (a,d,col,txt) in ((0,.7937005259841,teal,[$d_1$]),(1,1.6509636244473,rust,[$d_2$])){
      let w(y)=.5-y*y/(2*d*d)
      place(top+left,line(start:(X(d),12pt),end:(X(d),94pt),stroke:(paint:col,thickness:.65pt,dash:"dashed")))
      place(top+left,dx:X(d)-4pt,dy:0pt,text(fill:col,txt))
      for i in range(100){
        let A=a+i/100
        let B=a+(i+1)/100
        place(top+left,line(start:(X(A),Y(w(A))),end:(X(B),Y(w(B))),stroke:(thickness:1.6pt,paint:col,cap:"round")))
      }
    }
    #place(top+left,line(start:(X(1),Y(.5)),end:(X(1),94pt),stroke:.6pt+grey))
    #for y in range(3){place(top+left,dx:X(y)-3pt,dy:98pt,text(fill:grey,str(y)))}
    #place(top+left,dx:X(2)+12pt,dy:98pt,head[$y$])
    #place(top+left,dx:60pt,dy:43pt,head[Liquid])
    #place(top+left,dx:271pt,dy:22pt,text(fill:rust,weight:"bold")[Solid])
  ]
}
#caption[Figure 3.][The two residual weights change sign at the shear medians. Matching both signs exactly would require a discontinuous wall. The integral of the absolute values is $Delta approx 0.444664$.]

#linebreak-section(8)[Why an adaptive scan cannot lift the obstruction]

Let a procedure have at most $l$ scans. The choice at step $i$ may depend arbitrarily on the previous readings and, if supplied, on $U$. Both the decision and the terminal estimate may be nonlinear. Follow the path on the exact data of the chosen center. Only the scans on that path have to be made indistinguishable.

#lead[Proposition 8.][With unknown $U$, fewer than five scans incur a positive lower bound on error independent of the noise level and grid. With exact $U$, the same statement holds below four scans. Moreover, at $0<p<=p_*$ and sufficiently small positive noise, no finite number of scans attains the uncalibrated optimum.]

== The dimension bound

#proof[The finitely many responses on the center path are linear rows on the five heats by Lemma 3. If the procedure stops early, pad this list. When $l<5$ choose a common null vector $z$ with $norm(z)_infinity=1$. With calibration append the row $z_D=0$ and use $l<4$. The alternatives $x plus.minus r z$ from Lemma 4 give exactly the same readings on the path. In the calibrated case their amplitudes agree. Inductively, both runs take the same branches and produce one estimate. A component of $z$ has absolute value one, so at least one of the two errors is at least $r$. Choosing $delta$ smaller than $r/K$ precludes attainment for these budgets.]

== Strictness at the threshold

#proof[For unknown $U$ let $z$ be the unscaled drag direction of Lemma 7. Write $A_i$ for the rows including the band factors on the center path, and $k_D=2/(p Delta)$. Finiteness gives
$ a=max_i abs(A_i (k_D z))<1. $
For an empty path use $a=0$. Choose $1<t<=2$ with $t a<=1$. Shrink the common noise interval beforehand so that $2 delta k_D norm(z)_infinity <= r$. The two alternatives
$ x plus.minus epsilon t k_D z $
can both answer with the center reading on every queried scan. Extend their response functions off the path by their own exact data. This produces valid bounded-error functions even if a scan is repeated. Both runs reach the same leaf and the drag error on one of them is at least $epsilon t k_D$. For $p<=p_*$ we have $k_D=K$. The error therefore exceeds $K epsilon$ whenever $epsilon>0$.]

#note[Quantifiers.][The factor $t>1$ may depend on the path and the design. There is no common positive gap for all five-slit instruments. Section 12 gives five-slit designs with guaranteed errors arbitrarily close to the infimum. At zero noise an invertible five-slit device already recovers the heats exactly.]

== What remains to show

#tbl((1.5fr,1.35fr,1.5fr),
  [Available information], [Lower obstruction], [Construction needed],
  [Exact $U$, any $p$], [Shock and slip], [One quartet at $1+2/p$],
  [Unknown $U$, $p>p_*$], [Shock and slip], [One quintet at $1+2/p$],
  [Unknown $U$, $p<=p_*$], [Drag and shear], [A limiting decoder at $k_D$ and five slits for any larger factor],
)
#caption[Table 1.][Lower obstructions concern the largest error among the jointly requested coordinates. They need not give the best error if only a single different component is requested.]

#linebreak-section(9)[Four slits with one amplitude calibration]

With exact $U$, set $D=(1-exp(-2T))U^2$ before processing any scan. We need the two viscosity estimates to have comparable noise gains despite their different layer integrals. To achieve this, design the slits in the cumulative shear coordinates. Define the clamped cubic
$ P(t)=cases(0 & t<=0, 3 t^2-2 t^3 & 0<=t<=1, 1 & t>=1). $
Write $g=1+p q$, where $0<=q<=1$. Put $w=1+2/p$ and take
$ q_0=0, quad q_1=1, quad q_2=l, quad q_3=l+r, \
 l(y)=P(w(1-y^3)), quad r(y)=P(w(y^3-1)/7). $
Both masks vanish at the seam and have disjoint positive supports. The derivative of $P$ vanishes at each join, hence all four slits satisfy the global $C^1$ and width requirements.

#{
  set text(size:9.3pt)
  let X(y)=28pt + 196pt*y
  let Y(t)=78pt-59pt*t
  let P(t)=if t<=0 {0} else if t>=1 {1} else {3*t*t - 2*t*t*t}
  box(width:100%,height:100pt)[
    #for t in (0,1){
      place(top+left,dx:11pt,dy:Y(t)-4pt,text(fill:grey,str(t)))
      place(top+left,line(start:(X(0),Y(t)),end:(X(2),Y(t)),stroke:.5pt+rule))
    }
    #for (a,f,col) in ((0,y=>P(3*(1 - y*y*y)),teal),(1,y=>P(3*(y*y*y - 1)/7),rust)){
      for i in range(130){
        let u=a+i/130
        let v=a+(i+1)/130
        place(top+left,line(start:(X(u),Y(f(u))),end:(X(v),Y(f(v))),stroke:(thickness:1.8pt,paint:col,cap:"round")))
      }
    }
    #for y in range(3){place(top+left,dx:X(y)-3pt,dy:84pt,text(fill:grey,str(y)))}
    #place(top+left,dx:X(2)+12pt,dy:84pt,head[$y$])
    #place(top+left,dx:70pt,dy:42pt,head[Liquid mask $l$])
    #place(top+left,dx:330pt,dy:42pt,text(fill:rust,weight:"bold")[Solid mask $r$])
  ]
}
#caption[Figure 4.][Calibrated masks for $p=1$. Their integrated shear gains coincide. Their drag gains differ and are subtracted using the calibration.]

#lead[Proposition 9.][On every grid and at every noise level, the four slits recover all eight coordinates with worst-case error at most $w epsilon$.]

#proof[Set $a_l=integral_0^1 l(y) dif y/2$ and $a_r=integral_1^2 r(y) dif y/2$. Substituting $t=w(1-y^3)$ in the first layer and $t=w(y^3-1)/7$ in the second gives the same normalized shear moment $A=integral_0^w P(t) dif t/w=1-1/(2w)$. For full-band data $Y_i$ the inverse is
$ hat(H) &= ((1+p)Y_0-Y_1)/p, & hat(L) &= (Y_1-Y_0)/p-D-hat(F)-hat(S), \
  hat(F) &= ((Y_2-Y_0)/p-a_l D)/A, & hat(S) &= ((Y_3-Y_2)/p-a_r D)/A. $
The shock row has absolute coefficient sum $w$. The two viscosity rows have sum $2/(p A)<=w$. In the slip row the $Y_2$ terms cancel and the sum is also $2/(p A)$. Drag has no error. Lemma 6 completes the proof.]

Section 7 supplies sharpness even for competitors allowed arbitrary widths away from the seam. An uncertain amplitude calls for a separate error analysis.

== A direct check at unit excess width

Take $p=1$. Then $A=5/6$ and $w=3$. For errors $eta_0,...,eta_3$ the slip error is
$ eta_0/5+eta_1-6 eta_3/5. $
Its worst-case magnitude is $12 epsilon/5$, below the shock bound $3 epsilon$. The term $eta_2$ disappears from the slip estimate because the two shear gains coincide. Adding separate upper bounds for the two viscosity errors would miss this cancellation.

#linebreak-section(10)[Five continuously differentiable slits]

Keep $q_0=0$ and $q_1=1$. Three further masks must resolve the distributed heats $D,F,S$ while vanishing at the seam. Use a transition width $0<tau<=1/16$. For a cut $a$ write $P_a (y)=P((y-a)/tau+1/2)$ with the cubic of Section 9. Let $l=1-tau/2$, $u=1+tau/2$. Two cut positions $a_0,b_0$ satisfy
$ 0<=a_0-tau/2, quad a_0+tau/2<=1-tau, quad
  1+tau<=b_0-tau/2, quad b_0+tau/2<=2. $
With $I(a,b)=1-P_a+P_u-P_b$, define
$ q_2=I(a_0,b_0), quad q_3=P_(a_0)-P_l+P_(b_0), quad
q_4=I(1-3 tau/2,9/8). $
The disjoint ramp intervals keep $0<=q_i<=1$ everywhere. Their slopes are continuous. The fourth index denotes the fifth reading, since indexing begins at zero.

#{
  set text(size:9.4pt)
  let X(y)=44pt + 188pt*y
  let tau=.0625
  let P(a,y)={
    let t=(y - a)/tau+.5
    if t<=0 {0} else if t>=1 {1} else {3*t*t - 2*t*t*t}
  }
  let I(a,b,y)=1 - P(a,y) + P(1+tau/2,y) - P(b,y)
  box(width:100%,height:150pt)[
    #for y in (0,1,2){
      place(top+left,line(start:(X(y),5pt),end:(X(y),125pt),stroke:(paint:grey,thickness:.5pt,dash:"dashed")))
      place(top+left,dx:X(y)-2pt,dy:129pt,text(fill:grey,str(y)))
    }
    #place(top+left,dx:X(2)+11pt,dy:129pt,head[$y$])
    #for (i,f,col,txt) in (
      (0,y=>I(.75,1.625,y),teal,[$q_2$]),
      (1,y=>P(.75,y) - P(1 - tau/2,y)+P(1.625,y),grey,[$q_3$]),
      (2,y=>I(1 - 3*tau/2,1.125,y),rust,[$q_4$])){
      let Y(t)=36pt + 43pt*i - 27pt*t
      place(top+left,dx:11pt,dy:Y(.5)-4pt,text(fill:col,txt))
      place(top+left,line(start:(X(0),Y(0)),end:(X(2),Y(0)),stroke:.45pt+rule))
      for j in range(320){
        let a=j/160
        let b=(j+1)/160
        place(top+left,line(start:(X(a),Y(f(a))),end:(X(b),Y(f(b))),stroke:(thickness:1.6pt,paint:col,cap:"round")))
      }
    }
  ]
}
#caption[Figure 5.][Illustrative masks at $tau=1/16$, $a_0=3/4$, $b_0=13/8$, each on a zero-to-one scale. The short upper-layer interval of the last mask is essential to the six-row estimate used here. Certification of a given width requires the tests of Section 13.]

== Exact moments

Set $Z(c)=c^3+3c tau^2/20$. In the normalized contrast $(Y_i-Y_0)/p$ the noiseless coefficients of $(D,F,S)$ are
#tbl((.9fr,1.15fr,1.25fr,1.35fr),
  [Mask], [Drag], [Liquid], [Solid],
  [$I(a,b)$], [$(a+b-u)/2$], [$Z(a)$], [$(Z(b)-Z(u))/7$],
  [$q_3$], [$(l-a_0+2-b_0)/2$], [$Z(l)-Z(a_0)$], [$(8-Z(b_0))/7$],
  [$1-P_l$], [$l/2$], [$Z(l)$], [$0$],
)
#caption[Table 2.][The last row is a temporary mask for deriving the inverse. The actual instrument uses $q_4$ in its place.]

For example $3 integral_0^1 y^2 (1-P_a (y)) dif y=Z(a)$ when the ramp is internal. Integration by parts leaves the third moment of the ramp derivative. In standardized coordinates its density $6t(1-t)$ on $[0,1]$ is symmetric about $1/2$ with variance $1/20$. Expanding the cube gives the correction in $Z$.

== Why these cuts

As $tau$ tends to zero and $(a_0,b_0)$ tends to $(d_1,d_2)$, both $q_2$ and $q_3$ include half the weighted shear on each layer. Their drag coefficients tend to $(1+Delta)/2$ and $(1-Delta)/2$. Consequently the limiting difference $Y_2-Y_3$ equals $p Delta D$ on exact data. The two bounded errors in this difference yield exactly the drag amplification $2/(p Delta)$. At every positive width the exact moments above must replace this limiting identity. Treating a finite transition as a jump would introduce bias.

#linebreak-section(11)[Exchanging the last slit]

Temporarily take $q_4^0=1-P_l$. Let $G$ be the three-by-three matrix of Table 2, with the first row evaluated at $(a_0,b_0)$. For $det G!=0$ the following identities determine a scaled inverse $M(p)$ of the temporary instrument, so that $x=M(p)Y/p$ for exact readings.
$ (D,F,S)^top &= G^(-1) (Y_2-Y_0,Y_3-Y_0,Y_4-Y_0)^top / p, \
 H &= ((p+1)Y_0-Y_1)/p, quad L=(Y_1-Y_0)/p-D-F-S. $
Only $M_H=(p+1,-1,0,0,0)$ depends on $p$. Evaluation of this scaled matrix at $p=0$ below is an algebraic device. The actual width increment is strictly positive.

== Why the temporary mask can be inefficient

At the limiting cuts of Section 10 the temporary matrix $G$ has determinant $-Delta/2$. Write $k=1/(2 Delta)$. Its three inverse rows for distributed heat, scaled by $p$, are
$ M_D &= (0,0,2k,-2k,0), \
  M_F &= (-1,0,-k,k,1), \
  M_S &= (-1,0,1-k,1+k,-1). $
Each of these rows has norm at most $2/Delta$. Direct substitution gives
$ norm(M_D+M_F/4-M_S/28)_1 = 1/2 + 25/(14 Delta) approx 4.515872. $
This exceeds $2/Delta approx 4.497777$ since $Delta>3/7$. Thus the five separate heat tests can pass at the limiting drag cost while the additional test fails. This arithmetic comparison motivates the replacement. It does not exclude other constructions.

#lead[Lemma 11.][Let $a=(a_D,a_F,a_S)$ be the first row of Table 2 at $(1-3 tau/2,9/8)$ and $e_i$ a coordinate row. Define
$ r=e_0+a_D M_D+a_F M_F+a_S M_S. $
If $r_4!=0$, the scaled inverse for the five actual slits is
$ M'_i = M_i + (M_(i 4))/r_4 (e_4-r). $]

#proof[The replacement measurement on exact temporary data is $r Y$. Given the new data, the first four entries are unchanged. Solve the one linear equation for the missing temporary reading. Substituting it in $M_i Y$ gives the displayed update. It leaves the shock row unchanged. The pivot $r_4$ is independent of $p$.]

The added strip observes the bottom eighth of the upper layer in the limit. Its row tends to $(9/16,1,31/512)$ and $r_4$ tends to $481/512$. Both the temporary inverse and the update are therefore well defined for all sufficiently fine trials.

== The pivot and the drag signal

The last column of the limiting temporary inverse, restricted to $(D,F,S)$, is $(0,1,-1)^top$. Hence $r_4=1-31/512$ at the limit. The zero in the drag position means that the replacement leaves the limiting drag difference untouched. The shear rows change with opposite signs, and these changes affect the combined row. This separates two design objectives, preserving the best drag contrast and controlling its propagation into the numerical time error.

#linebreak-section(12)[A common certificate at the limiting cuts]

Let $M'_infinity (p)$ denote the limit of the updated matrix. Its four nonshock rows are independent of $p$. At the formal value $p=0$, multiplying the five rows by $Delta$ yields $N(Delta)$, where
$ 481 N(t) = mat(row-gap:#7pt,
  481 t,-481 t,0,0,0;
  0,0,481,-481,0;
  -450 t,0,-31 t-257,-31 t+257,512 t;
  -512 t,0,512 t-224,512 t+224,-512 t;
  481 t,481 t,-481 t,-481 t,0
). $
The two rational endpoints below suffice for the irrational $Delta$. Cubing rational bounds on the medians gives $0<Delta<=9/20$.

#tbl((1fr,.8fr,.8fr,1.16fr,1.12fr,.8fr,1.4fr),
 [Argument], [$H$], [$D$], [$F$], [$S$], [$L$], [Combined],
 [$0$], [$0$], [$2$], [$514/481$], [$448/481$], [$0$], [$1699/962$],
 [$9/20$], [$9/10$], [$2$], [$9469/4810$], [$4608/2405$], [$9/5$], [$38309/19240$],
)
#caption[Table 3.][Absolute row sums of $N(t)$ and of $N_D+N_F/4-N_S/28$. Every entry is at most two. The last column keeps the correlations needed by the time error.]

#lead[Proposition 12.][For $p>0$ the limiting inverse passes all six tests with
$ p K=max(p+2,2/Delta). $
For every $K'$ with $K'>=1+2/p$ and $K'>2/(p Delta)$ some finite five-slit instrument satisfies them with $p K'$.]

#proof[All six rows of $N(t)$ are affine in $t$. Their norms are convex, so Table 3 proves the estimate at $Delta$. Divide by $Delta$ and restore the shock row, whose norm is $p+2$. Along the trials in Section 13 the moments tend to their limiting values. The limiting determinant and pivot are nonzero. Continuity therefore gives the required strict margin for all nonshock rows and the combined row. The shock row already has its exact value.]

== Attaining the limit with countably many scans

Take the countable list of five-slit designs from a sufficiently late trial onward. For each of the five slots, form the limit superior of its noisy readings along that list. Exact signals converge by the moment formulas. Thus each limit superior is within $epsilon$ of the corresponding limiting signal, even when the noise oscillates. Apply $M'_infinity (p)/p$ once, then synthesize the eight outputs for every grid. Lemma 6 proves the simultaneous error bound.

#note[Completion of Theorem 1.][For $p>p_*$, set $K'=1+2/p$ in Proposition 12. For $p<=p_*$ use any $K'>K$ and the countable decoder at equality. Together with the calibrated quartet and Sections 7–8, this proves both the least error and the finite attainment conditions. No discontinuous slit is queried.]

== What the certificate buys

For applying the bound, the same slit data can be retained while $m,n,j$ change. The decoder first estimates five heats once. For each new grid only the coefficients in Proposition 5 change. If the grid is selected after seeing the data, the simultaneous guarantee still holds because it covers every grid for that very data function. The countable construction is a statement about full information. The next section gives a finite alternative with a specified tolerance.

#linebreak-section(13)[A terminating search over rational widths]

For rational $p>0$, test for exact finite attainment before selecting a device. With $z=2+2/(p+2)$ the test is
$ p>p_* quad <==> quad z<d_1+d_2 quad <==> quad 4(z^3-5)^3<243z^3. $
Indeed $v=d_1+d_2$ satisfies $v^3=5+3d_1 d_2 v$. Subtracting the cubics gives
$ z^3 -5 - 3d_1 d_2 z = (z-v) (z^2 + z v + v^2 -3 d_1 d_2). $
The second factor is positive for $z>0$. Cubing the remaining comparison preserves order and gives the test above because $(d_1 d_2)^3=9/4$.

#lead[Proposition 13.][If the strict test fails, the search rejects. If it succeeds, a first passing trial exists. The resulting five globally bounded $C^1$ slits and a rational inverse attain the sharp bound for every grid.]

== The trial at depth $s$

+ Set $tau=2^(-s)$. For each $m_0$ in $1/2,9/2$, start at $c=0$. At step $i=0,...,s-1$, compute $b=c+2^(-i)$. Update $c$ to $b$ if $b^3<=m_0$. The two final cuts $a_0,b_0$ lie at most $2 tau$ below their medians.
+ Check the inequalities of Section 10, $det G!=0$ and $r_4!=0$. Construct $M'(0)$ exactly. Check the absolute sums of its five rows and the combined row against $p+2$. The formal shock row at zero costs two, and the actual shock row costs $p+2$.
+ Return the least passing $s$. To obtain a finite design for any $p$ with a relaxed target, replace the row threshold by a rational $R_0>2/Delta$. The resulting error is at most $max(p+2,R_0)epsilon/p$.

#proof[The cuts converge by bisection. As the determinant and pivot have nonzero limits, the geometric tests eventually pass. Section 12 gives eventual success for every threshold strictly above $2/Delta$. Conversely, the drag row recovers unit drag from the direction of Lemma 7. Every reading on that direction has magnitude strictly less than $p Delta/2$. A finite inverse therefore has scaled drag cost strictly greater than $2/Delta$.]

#tbl((.84fr,1fr,1.2fr,1.4fr,1.55fr),
  [Depth $s$], [$a_0/(2 tau)$], [$b_0/(2 tau)$], [Width $p$], [Threshold $p+2$],
  [5],[12],[26],[2.789],[4.789],
  [12],[1625],[3381],[2.49942],[4.49942],
  [16],[26007],[54098],[2.49797],[4.49797],
  [34],[6817835603],[14181669547],[2.4977765767],[4.4977765767],
)
#caption[Table 4.][Passing trials verified by exact rational inequalities. The displayed depths serve as witnesses. The certified bracket is $2.497776576<=p_*<2.497776577$.]

The Lean search specifies the least witness by natural-number minimization. The predicates for a fixed trial are decidable and the example checks use kernel reduction. No claim is made about a compiled search engine, running time or the bit complexity of these trials.

== A finite guarantee below the critical width

The passing test at depth 12 also gives a concrete five-reading option at $p=1$. Only the shock row changes with $p$. Its new scaled cost is three and all other row sums are at most $4.49942$. Thus the guaranteed factor is within $0.001644$ of the unattained finite optimum. The transition width is $1/4096$ of a layer. This illustrates a design trade-off. Allowing larger slopes or accepting a larger error changes which trials are usable. A separately imposed slope cap is outside the present theorem.

#linebreak-section(14)[A worked example with relatively wide ramps]

At $p=3$ the shock cost leaves enough room to use the temporary last mask directly. This separate example uses $tau=1/10$, $a_0=3/4$, $b_0=33/20$ with $q_4^0=1-P_l$. The stricter $tau<=1/16$ condition secured the replacement mask in Section 10. The temporary design needs only its own ramp separations, which hold. Its contrast matrix is
$ 35000 G=mat(row-gap:#6pt,
  23625,14805,16677;
  9625,15253,17527;
  16625,30058,0
). $
#lead[Example 14.][The inverse of Section 11 for this temporary design has uniform amplification $5/3$ on all grids. The exact row sums below are for $M(3)$, before division by three.]

#tbl((1fr,1.6fr,1.2fr),
  [Row], [Absolute coefficient sum], [Approximation],
  [Shock], [$5$],[5.000],
  [Drag], [$1864048/380943$],[4.893],
  [Liquid viscosity], [$3965000/804213$],[4.930],
  [Solid viscosity], [$3101000/719559$],[4.310],
  [Slip], [$179150608/41014863$],[4.368],
  [Combined], [$595786628/123044589$],[4.842],
)
#caption[Table 5.][Exact entries control the bound. The shock row is active. The combined row stays below five, including on a one-step grid with zero sweeps.]

== Synthetic data for reproducing the arithmetic

For an algebraic check use $x=(1,2,3,14,5)$ in the order $(H,D,F,S,L)$. The noiseless readings are
$ Y=(25,97,264347/5000,258023/5000,22237/625). $
Indeed $Y_0=25$, $Y_1=25+3 dot 24$ and the three remaining readings are $25+3G(2,3,14)^top$ componentwise. Use $m=n=1$, $T=2$, $j=2$. Then $f approx 0.830844$, $g approx -0.290646$ and
$ (E_X,E_T,E_I) approx (-1.250000,1.911688,-0.581291). $
The numerical reading is about $25.080396$. Each signed term is appreciable despite their small sum. For an absolute reading tolerance of $0.03$, the recovery radius is $0.05$ per coordinate. For example, a reported iteration error of $-0.58$ gives the interval $[-0.63,-0.53]$ under the model.

This synthetic vector checks only the matrix and comparison arithmetic. We have not constructed a physical solution realizing these particular numbers. The device bound applies to the physical family by Lemma 3 and Proposition 5.

== A practical decision

At this width a fifth reading removes the need for exact initial amplitude without increasing the worst-case factor. An exact calibration saves the reading. At unit excess width calibration lowers the factor from approximately $4.498$ to $3$. Accuracy of the initial measurement matters more there. If reversible work must itself be estimated, the bound on the combined reading has to include that uncertainty before using the table.

#linebreak-section(15)[Relation to earlier work and scope]

== Physical setting

Schaal and Springel [1] measure shock heating beyond adiabatic compression. Here the subtraction is part of the prescribed front law, and the inverse problem uses an integrated thermal balance. Bothe [2] derives sharp-interface balance equations and entropy production with interfacial mass. Roubíček [3] studies Eulerian interaction of compressible viscoelastic fluids and solids using higher-order viscosity and no-slip contact in a quasistatic model. Our explicit construction includes tangential slip and a moving capillary interface. It makes its own constitutive choices and verifies them on a finite time interval.

== Information and design

Ettehad and Foucart [4, Theorem 4] give a dual-norm penalty for bounded measurement errors in scalar optimal recovery. The row sums in Section 6 are the corresponding elementary calculation for a prescribed linear inverse with sup-norm data error. Geometry also enters classical optimal design. Sagnol [5, Theorem 2.1] recalls Elfving’s signed convex hull characterization of $c$-optimality and develops extensions for multiple responses. Our cost is a deterministic worst-case error for one common physical layout with several target rows.

Plaskota and Siedlecki [6, §3] use the zero-response path in a bounded-noise problem. Our path runs through an interior physical response, so the perturbations on both sides represent actual coupled states. Baranowski [7, Theorem 1] shows that at most $n^2$ samples can match the continuous-history radius for an observable $n$-state linear system with a continuous scalar output on a compact delay interval. In the present problem the set of attainable rows misses a limiting support point. The strict drag bound and the limiting contrast in Section 10 exhibit this lack of closure explicitly.

Filmus, Moran and Nesterova [8] study reconstruction from approximate linear queries, including a limit as the query count increases. Their Euclidean loss and freely oriented unit queries yield a different dependence on the number of measurements. Here the width constraint and continuity of a physical mask make the finite error infimum unattainable even though five measurements can approach it. The rank-one update in Section 11 uses classical inverse adjustment algebra [9]. The object of interest is the choice of the replacement slit and its joint error bound.

#lead[Contribution for review.][An explicit physical neighborhood supplies the lower-bound alternatives. A common five-row inverse with a sixth norm test then realizes the sharp joint error on all comparison grids. The strict threshold, its equality case and the four-reading calibration result concern this particular observation class. This selective comparison establishes no priority claim.]

== Limits of transfer to engineering practice

The analysis assumes known geometry, time, slit profiles and error bounds after work subtraction. It permits arbitrarily steep $C^1$ ramps, evaluates moments exactly and makes no statistical independence assumption. There is no estimate for machining error, a noisy amplitude calibration, aliasing in the measurement of flux, or floating-point roundoff. Experimental use requires a separate bound or calibration for each of those effects.

The shock is planar in the moving frame, the circular arc is prescribed and the gas shear carries the vorticity. Evolving free boundaries of arbitrary topology, localized vortex impacts, arbitrary solid deformations and fracture lie outside this family. No existence or uniqueness assertion for general three-dimensional data follows. The numerical comparison models a specific drag update and shear quadrature. A new CFD scheme must justify its own relation between the physical heats and its numerical errors before these bounds can be used.

#linebreak-section(16)[Lean verification and references]

The article root is #mono[ImpactOptics] in #mono[research/proofs/formal/]. The main namespace is #mono[Kasumi.Impact.Port.Optics]. The table omits the common module prefix #mono[ImpactOptics]. The declaration map in #mono[records/optics/claims.tsv] links 250 proof checks to the paper, including supporting results from the imported weak-solution and inverse-problem modules.

#tbl((.72fr,1.6fr,2.35fr),
  [Section], [Module suffix], [Selected declarations],
  [1–4], [Scope, root, Minimax], [#mono[comparison, all_mach, minimax]],
  [5–6], [Scope, Corners, Rows], [#mono[per_grid, propagate, all_runs]],
  [7–9], [Dimension, Finite, Known], [#mono[known_dimension, phase, simultaneous_four]],
  [10–11], [Device, Exchange, Repair], [#mono[inverse, exact_update, restored]],
  [12], [Limit, Sequence, Experiment], [#mono[limit_safe, long_bound, simultaneous_long]],
  [13], [Search, Checks], [#mono[first_valid, reject, very_fine, cutoff]],
  [14], [Broad], [#mono[combined_exact, broad_guard, all_broad]],
)
#caption[Table 6.][The 22 article modules contain 100 named proof checks. The full dependency closure has 656 local modules, 4,698 named checks and 8,120 theorem declarations counting generated declarations. The recorded audit and kernel replay agree. The axioms reported are propext, Quot.sound and Classical.choice.]

From #mono[research/] use Lean 4.19.0 and the mathlib revision pinned in #mono[proofs/lakefile.toml]. The first command fetches dependencies for a fresh checkout.

#block(inset:8pt,fill:tint,width:100%)[
  #mono("(cd proofs && lake update && lake exe cache get)") \
  #mono("python3 -B verify.py optics --list") \
  #mono("python3 -B verify.py optics") \
  #mono("python3 -B check_records.py") \
  #mono("python3 -B typeset.py optics")
]
#tight[The third command runs verification. The fourth checks saved fingerprints and names. Typesetting uses Typst 0.15.2. Lean checks the propositions in the named sources. The text, figures, extra arithmetic illustrations and literature assessment are outside the kernel.]

== References
#tight[
#ref(1)[K. Schaal and V. Springel (2015). #link("https://arxiv.org/abs/1407.4117")[Shock finding on a moving-mesh: I. Shock statistics in non-radiative cosmological simulations]. MNRAS 446, 3992–4007.]
#ref(2)[D. Bothe (2020). #link("https://arxiv.org/abs/2010.05989")[Sharp-interface continuum thermodynamics of multicomponent fluid systems with interfacial mass]. arXiv:2010.05989.]
#ref(3)[T. Roubíček (2022). #link("https://arxiv.org/abs/2205.10814")[Interaction of finitely-strained viscoelastic multipolar solids and fluids by an Eulerian approach]. arXiv:2205.10814.]
#ref(4)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/pdf/2004.00192v1#page=10")[Instances of computational optimal recovery: Dealing with observation errors]. arXiv:2004.00192, Theorem 4.]
#ref(5)[G. Sagnol (2010). #link("https://arxiv.org/pdf/0912.5467v3#page=6")[Computing optimal designs of multiresponse experiments reduces to second-order cone programming]. arXiv:0912.5467v3.]
#ref(6)[L. Plaskota and P. Siedlecki (2023). #link("https://arxiv.org/pdf/2303.16328v1#page=5")[Worst case tractability of linear problems in the presence of noise: Linear information]. arXiv:2303.16328, §3.]
#ref(7)[J. Baranowski (2026). #link("https://arxiv.org/pdf/2610.26326v1#page=5")[Beyond observability: Sharp sample bounds for minimax state reconstruction]. arXiv:2610.26326, Theorem 1.]
#ref(8)[Y. Filmus, S. Moran and E. Nesterova (2026). #link("https://proceedings.mlr.press/v336/filmus26a.html")[Optimal reconstruction from linear queries]. Proceedings of the 39th Conference on Learning Theory, PMLR 336, 2428–2476.]
#ref(9)[M. S. Bartlett (1951). #link("https://doi.org/10.1214/aoms/1177729698")[An inverse matrix adjustment arising in discriminant analysis]. Annals of Mathematical Statistics 22, 107–111.]
]
#mini[Preprint for review. AI assistance was used in mathematical development, implementation and writing.]
