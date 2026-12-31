#import "style.typ": *
#show: body => paper(
  id: "WP 29",
  title: "Shock heating and hidden stiffness in a three-dimensional gas–liquid–solid flow",
  short: "Weak balances, particle motion and material identification",
  date: "30 December 2026",
  {
    set text(size:11.9pt)
    set par(leading:8pt,spacing:10pt)
    show math.equation: set text(size:11.3pt)
    body
  }
)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4.6pt),..body))
#let sec = linebreak-section
#let code(body)=box[#mono[#body]]

#label[Abstract] \
How much can a complete shock record tell us about a deforming solid? We construct weak solutions with prescribed incident gas vorticity, a compressive front, capillarity, two sliding layers and five strictly positive heat integrals. The laboratory Mach number at a marked point can be any nonnegative real. We derive the weak equations and track material mass across the front. When the caloric law is unknown, even agreement near both observed states leaves a sharp open interval of possible shock heating. In a separate experiment, even exact heating and stress histories admit arbitrarily large transverse stiffness. We give conditions that restore identification. Lean checks these results on finite partitions by smooth graphs and on the explicit fields described below.

= 1#h(.65em)What passes through the front?

#{
  set text(size:9.6pt)
  let band(x,y,w,h,col)=place(top+left,dx:x,dy:y,rect(width:w,height:h,fill:col))
  let seg(a,b,col:rule,w:.65pt)=place(top+left,line(start:a,end:b,stroke:w+col))
  let mark(x,y,body,col:ink)=place(top+left,dx:x,dy:y,text(fill:col,body))
  let left=5pt
  let right=247pt
  box(width:100%,height:161pt)[
    #mark(left,0pt,head[Longitudinal section at fixed $z$])
    #mark(264pt,0pt,head[Section across the front])
    #for (x,w) in ((left,242pt),(264pt,180pt)) {
      band(x,19pt,w,27pt,rgb("#f7e7dc"))
      band(x,46pt,w,27pt,rgb("#d3ece6"))
      band(x,73pt,w,56pt,rgb("#eff4f9"))
      band(x,129pt,w,25pt,rgb("#d3ece6"))
      for y in (46pt,73pt,129pt) {if x==left or y < 129pt {seg((x,y),(x+w,y),col:teal)}}
    }
    #for j in range(90) {
      let Y(a)=129pt - 76pt*(1-calc.sqrt(1-calc.pow((a - 45)/90,2)))
      let x=264pt+2pt*j
      band(x,Y(j),2.1pt,130pt - Y(j),rgb("#d3ece6"))
      seg((x,Y(j)),(x+2pt,Y(j+1)),col:teal,w:1.2pt)
    }
    #seg((127pt,15pt),(127pt,159pt),w:1.8pt,col:rust)
    #mark(14pt,26pt,[Deforming solid])
    #mark(14pt,53pt,[Viscous liquid])
    #mark(14pt,81pt,[Sheared gas])
    #mark(14pt,136pt,[Lower liquid])
    #mark(136pt,26pt,[Slip speed $V$],col:rust)
    #mark(136pt,53pt,[Downstream])
    #mark(136pt,97pt,[$x=D_f t$],col:rust)
    #mark(14pt,108pt,[Upstream $arrow.r$])
    #mark(273pt,26pt,[$1<y<2$])
    #mark(273pt,53pt,[$0<y<1$])
    #mark(273pt,84pt,[$h(z)<y<0$])
    #mark(273pt,136pt,[Capillary contact above],col:teal)
  ]
}
#caption[Figure 1.][The shock (red) cuts all four regions. The transverse view shows the curved gas–liquid contact. Each region contains two streams. The drawing exaggerates the curvature.]

The front transmits a change of axial stretch. Slip drives heat at the upper contact. Opposed drifts decay by drag, and viscous dissipation persists in both upper layers. These mechanisms can share a small observation volume near the shock and slip interface. The capillary contact lies farther below.

#lead[Three questions.][Sections 2–5 ask which balances actually hold. Sections 6–9 exhibit the fields and follow particles. Sections 10–16 vary what is known about the material and derive the resulting uncertainty.]

#slot[Two distinct inverse problems.][In the first, the caloric law between measured states is unknown. In the second, even the five heats are supplied, but only first derivatives of the elastic law are observed along the loading history. The distinction decides which additional measurement can improve the answer.]

#sec(2)[From graph cuts to weak equations]
Write $X=(t,x,y,z)$ and $"Div"$ for four-dimensional divergence. A partition is a finite binary tree. At a node choose a slot $k$ and a $C^1$ function $h$ of the other three coordinates. With $s=hat(X)_k$ denoting those coordinates, write
$ ell(X)=X_k-h(s), quad X=chi(s) " on " ell=0, quad n=d ell. $
The minus child is selected on $ell<=0$, the plus child elsewhere. A leaf supplies a globally $C^1$ current $C$. Only the selected field is integrated. A bulk source $V$ per leaf and a face source $B$ per exposed pair of traces are measurable and bounded on compact sets of their respective parameter spaces.

#slot[Traces.][Restrict descendants to the *open* sides of the parent cut. At the parent, read the two limiting leaves by moving in the $plus.minus e_k$ directions. For a coincident child cut $ell'$ the side test uses $plus.minus partial_k ell'$ there. The resulting traces agree with the limits almost everywhere in $s$. Thus a descendant hidden on a coincident face contributes no second copy. Write $[C]=C^+ - C^-$. The unnormalized $n$ goes with $d s$ in graph coordinates.]

For $psi in C_c^1(A)$ on an open set $A$, the residual is
$ cal(R)(psi) = integral C dot nabla_X psi thin d X
  + integral V psi thin d X + sum_"faces" integral B (psi compose chi) thin d s. $
The integrals use the visible pieces. Closed supports of tests lie in $A$.

#lead[Theorem 2.][The residual vanishes for every test exactly when $"Div" C=V$ in the leaves and $n dot [C]=B$ on the faces, almost everywhere in the respective coordinates. If $A$ is a finite intersection of open graph sides with compact closure, then
$ sup_(abs(psi)<=1) abs(cal(R)(psi)) = integral_A abs(V-"Div" C) thin d X
  + sum_"faces" integral_(chi^(-1)(A)) abs(B-n dot [C]) thin d s . $
The supremum runs over the same interior tests.]

#proof[Integrate by parts at leaves and cut with smooth one-sided approximations. Slicing in slot $k$ gives the normal jump term. For uniqueness, test first inside each child, subtract their identified contributions and localize the remaining test on the parent graph. This argument iterates down a finite tree. For sharpness, approximate the signs of the discrepancies by bounded smooth tests. A shrinking strip reserves the parent graph for its own sign while the two open children exhaust their interiors. Compact masks inside $A$ recover the full variation by dominated convergence. The triangle inequality gives the reverse bound.]

#slot[Example of visibility.][Cut at $x=0$ and cut the positive child again at $x=0$. Let the three leaves, from left to right, carry constant axial fluxes $1,100,3$. The middle leaf is never approached through the open positive side. The single visible jump is $3-1=2$. With zero prescribed load and unit parameter area the variation is 2. Counting both formal jumps in absolute value would instead give $99+97=196$.]

The equality identifies a norm of equation failure. A bound on displacement or temperature error would also require stability of a solution map.

#sec(3)[The coupled bulk equations]
Each constituent $i$ in a finite set has density $rho>0$, velocity $u$, specific thermal energy $e$, pressure $p$, temperature $theta$, heat flux $q$ and a matrix $F$. In a solid this matrix is the deformation gradient. Suppress $i$ locally. Let $W(F)$ be specific stored energy with derivative $P$, $G=nabla u$, $S=(G+G^top)/2$ and
$ sigma = -p I + rho P F^top + 2 mu S + zeta "tr"(G) I,
  quad mu,zeta >= 0. $
We use a Cauchy stress positive in tension. Elasticity enters both stress and total energy. The Eulerian constraint rows are particularly important for a solid #link(<r1>)[\[1\]]. Other unified models evolve an inverse distortion and a thermal impulse #link(<r2>)[\[2\]] and treat material boundaries by multimaterial Riemann problems #link(<r3>)[\[3\]]. Here heat flux is a supplied field subject to the stated laws.

For each symmetric nonnegative array $a$, let $(L_a v)_i=sum_j a_(i j)(v_i-v_j)$. Resistance $k$ and heat exchange $h$ give the source data
$ f=L_k u, quad s=-1/2 L_k abs(u)^2-L_h theta,
  quad d_i=1/2 sum_j k_(i j) abs(u_i-u_j)^2. $
Here $abs(u)^2$ in $L_k$ is the list of squared speeds. Put $m=rho (1,u)$ and $U=m e+(0,q)$. With $a$ now a material index, the 18 rows per stream are

#tbl((.9fr,2.15fr,1.35fr),
  [Quantity],[Space–time current],[Divergence],
  [Mass (1)],[$m$],[$0$],
  [Momentum (3)],[$J_j=m u_j-(0,sigma_(j dot))$],[$-f_j$],
  [Total (1)],[$U+m(W+abs(u)^2/2)-(0,sigma^top u)$],[$s$],
  [Columns (3)],[$C_a=(0,rho F_(dot a))$],[$0$],
  [Strain (9)],[$m F_(j a)-u_j C_a$],[$0$],
  [Thermal (1)],[$U$],[$-p "tr" G+Phi+s+u dot f$],
)
#caption[Table 1.][Columns and strain are masked to zero in fluids. There $F$ is a passive label satisfying the smooth kinematics separately. $Phi=2 mu norm(S)^2+zeta ("tr" G)^2$ uses the Frobenius norm.]

#lead[Proposition 3.][Under pointwise regularity and the stated constitutive assumptions, the rows are equivalent to the bulk mass, momentum and total energy equations, $D_t F=G F$ with $D_t=partial_t+u dot nabla$, and the three solid column constraints.]

#proof[Expand the strain rows using mass and column conservation. Subtract kinetic and stored energy transport from the total. The identity $sigma:G=-p "tr" G+Phi+rho P:(G F)$ cancels the elastic power exactly. Expanding the pair differences gives $s_i+u_i dot f_i=d_i-(L_h theta)_i$. Hence the thermal row follows, including the positive drag share. Pair exchange sums to zero.]

#slot[An audit of the signs.][For two streams with resistance $k_(1 2)=k_(2 1)=k$ and otherwise zero, momentum exchange removes kinetic energy at rate]
$ u_1 dot f_1+u_2 dot f_2=k abs(u_1-u_2)^2=d_1+d_2. $
Both receive one half of this heat in the chosen law. The sum of their total energy sources remains zero. Under a rigid spin $S=0$ and $"tr" G=0$, so the viscous contribution vanishes even with large vorticity.

#sec(4)[What a discontinuity must transmit]
Use the graph convention of Section 2 and let $j=n dot m^-=n dot m^+$ be the common mass throughput. Denote by $c_a=n dot C_a$ the one-sided column charge. In addition to mass continuity, impose the following right-hand sides for $n$ contracted with each jump.

#tbl((1.14fr,1.05fr,1.5fr),
  [Row],[$j != 0$],[$j=0$],
  [Momentum, total],[Force, power],[Force, power],
  [Columns],[$0$],[$[c_a]$],
  [Strain],[$0$],[$-[u c_a]$],
  [Thermal],[Work + shock + slip],[Work + shock + slip],
)
#caption[Table 2.][All densities are per graph parameter volume. For a moving front normalized spatial data must be multiplied by $norm(n_"space")$. The contact column terms follow directly from the two traces.]

#lead[Theorem 4.][Assume the regularity of Section 2 for every row, bulk admissibility as in Section 3, and matching solid flags wherever $j!=0$. The 18 weak equations per constituent are equivalent to the bulk equations and the local transfer conditions of Table 2, including solid compatibility. On a bounded graph cell these conditions hold exactly when all the variation bounds of Theorem 2 vanish.]

#proof[Apply Theorem 2 on common full-measure sets and Proposition 3 in each leaf. On a solid crossing, the strain equation reduces to $j [F_(dot a)]=c_a [u]$ since $[c_a]=0$. These are the columnwise rank-one jump conditions. At $j=0$ the strain transport term disappears, leaving precisely the swept charge in Table 2. Reversing the expansion proves sufficiency.]

#slot[Extra physical assumptions.][A constitutive interface law selects moving fronts, slip and capillarity, or a compatible instantaneous transition with silent loads. It gives nonnegative shock and slip terms. Slip equals the thermal jump at zero throughput and vanishes elsewhere. The sum in Table 2 alone leaves the work and shock split open.]

#slot[Surface balance.][Surface transport is intrinsic to a moving interface #link(<r4>)[\[4\]]. Multicomponent theories can also store mass on it #link(<r5>)[\[5\]]. Here finitely many regular energy sheets are represented on exposed spatial graphs. Each has zero surface momentum density and carries energy. The graph divergences of its momentum and energy currents equal minus its force and power. For isotropic tension this yields curvature traction and normal work.]

#proof[Add the weak sheet currents to the summed bulk laws. Integration by parts in the sheet parameters cancels the attached loads. Conversely the localization in Theorem 2 recovers their aggregate on each visible face. Coincident sheets need only agree in sum.]

#slot[Why the contact rows matter.][At a stationary plane with spatial normal $e_y$, take a fluid on the minus side and a solid with $F=I$ on the plus side. Both velocities are tangential. The solid column charge for $a=y$ is $rho^+$, while the masked fluid charge vanishes. Requiring zero jump in this row would forbid the contact. Table 2 assigns the actual boundary contribution $rho^+$ and the associated swept term $-rho^+ u^+$.]

#sec(5)[A control volume with five heat terms]
Intersect $a<t<b$ with finitely many strict graph inequalities. Require compact closure. Denote by $Delta U$ the final minus initial integral of $sum_i rho_i e_i$ over the time slices, and by $Phi_"out"$ the outgoing integral of the thermal currents through the remaining walls. The temporal component of a moving wall normal accounts for swept energy. Let $C$ collect signed bulk pressure work and the prescribed compressive work at fronts.

#lead[Theorem 5.][Assume smooth leaf currents, the physical coupled laws in the open slab and measurable, locally bounded heat data. Then
$ Delta U + Phi_"out" = C + H + D + F_"l" + F_"s" + L . $
The five terms on the right after $C$ are nonnegative. For a reconstruction with the same regularity, the absolute gap is at most the variation of the *summed thermal* discrepancy even if the equations fail.]

#tbl((.7fr,1.28fr,2fr),
  [Term],[Support],[What contributes],
  [$H$],[Front],[Irreversible thermal gain at compression],
  [$D$],[Volume],[$sum_i d_i$ from relative motion],
  [$F_"l"$],[Fluid volume],[$sum Phi_i$ over fluid constituents],
  [$F_"s"$],[Solid volume],[$sum Phi_i$ over solid constituents],
  [$L$],[Sliding contact],[Interface friction],
)
#caption[Table 3.][These are integrals over the same slab. The fluid term includes the gas. In the explicit fields only the upper liquid contributes to that term. Heat exchange cancels after summation.]

#proof[Trim the current one wall at a time and integrate its divergence. The trace is read from the surviving interior. A later cut restricts previously exposed faces, which avoids duplicate flux on coincident boundaries. The two time slices give $Delta U$. Sum the thermal rows of Tables 1 and 2. For imperfect data, integrate the signed bulk and face discrepancies and apply Theorem 2 to their sum.]

#slot[Change of observer.][For spatial graph cuts and spatial side walls, translate the geometry and observations together by $bold(x) mapsto bold(x)+t v$. On corresponding tests let $R_m,R_p,R_E$ denote the original mass, momentum and energy residuals. Their boosted values are
$ R'_m=R_m, quad R'_p=R_p+v R_m, quad
  R'_E=R_E+v dot R_p+abs(v)^2 R_m/2. $
Strain residuals acquire $-v_j R_(C_a)$ and column residuals are fixed. The thermal residual, its sharp bound, both thermal slices and every heat entry are invariant on transported domains. An apparent change in the energy defect can therefore come from a mass error. Any comparison between observers must carry the wall motion as well as the velocity.]

#slot[What the bound can detect.][A single signed gap can vanish through cancellation of errors on disjoint faces. Absolute variation detects both faces. Conversely two streams can have opposite defects at the same location. Then a summed thermal test loses information. Per-stream tests of all 18 rows remain available through Theorem 4.]

#sec(6)[A prescribed shock with measurable vorticity]
Choose $gamma>1$, relative upstream normal Mach number $N>1$ and laboratory Mach number $M>=0$ at one transverse station. With $D_f=M-N$ define
$ p_0=1/gamma, quad d=(2(N^2-1))/(gamma+1), quad
  m_g=((gamma+1)N^2)/((gamma-1)N^2+2). $
The front $x=D_f t$ divides state 0 on the left from state 1 on the right. A positive $C^2$ sound-speed profile $a(y)$ drives the gas.

#tbl((1.42fr,1fr,1fr),
  [Gas variable],[Upstream],[Downstream],
  [Density],[$1/a^2$],[$m_g/a^2$],
  [Velocity along $x$],[$D_f + N a$],[$D_f+N a/m_g$],
  [Pressure],[$p_0$],[$p_0+d$],
  [Vorticity along $z$],[$-N a'$],[$-N a'/m_g$],
)
#caption[Table 4.][Velocities in the other two directions vanish. Both streams coincide in the gas. Set $e=theta=p/((gamma-1)rho)$ and $q=0$. The relative mass flux is $N/a$ on both sides.]

#lead[Theorem 6.][For every signed $omega$, finite set of stations and $epsilon>0$, there is such a profile with $abs(a-1)<epsilon$ everywhere and $a=1$ at the specified stations and at $y_*=-1/2$. At $y_*$, the laboratory Mach number is $M$, relative normal Mach number is $N$ and incident curl is $omega$. With the matched layers of Section 7 the fields satisfy the coupled weak system, including surface momentum and energy conservation.]

#proof[Localize a slope $a'(y_*)=-omega/N$ in a sufficiently small neighborhood that misses all other specified stations. The normal shock ratios in Table 4 give the mass, momentum and energy jumps independently at each $y$. Shear varies only transversely and the gas is inviscid. Hence the bulk pressure gradient and material acceleration vanish.]

#slot[Curved contact.][In $abs(z)<R/2$ place the lower liquid below $h(z)=-1-sqrt(R^2-z^2)$, extending the graph smoothly outside. Take $R>0$, tension $sigma_0>0$ per stream and $B=sigma_0/R$. Copy the gas fields with $p mapsto p-B$ and $e mapsto e+B/rho$. The total energy density increases by $B$ and its spatial flux is unchanged. The pressure difference balances curvature, with one energy sheet per stream. Positive effective pressure suffices. Requiring positive physical pressure adds $B<p_0$.]

#slot[A stationary observer.][For $gamma=N=2$, $M=0$, $a(y_*)=1$ the shock travels at $-2$. The incoming gas is at rest at the station and the outgoing axial velocity is $-1$. The relative incoming speed remains 2 and the curl is halved. Subsonic laboratory readings therefore place no corresponding upper limit on this shock strength.]

#slot[Detecting surface forces.][For a test $phi$ the $y$ component of the sheet pairing per stream is $B integral phi(t,x,h(z),z) thin d t thin d x thin d z$. On the chamber of Section 7 one can choose a nonnegative interior test equal to one at both the arc and the slip junction on the front. Its sheet pairing is strictly positive, while the summed bulk momentum pairing is negative.]

Ribner studied weak incident shear waves #link(<r6>)[\[6\]]. Here finite shear crosses a plane that remains flat. The example excludes the localized vortex and acoustic radiation computed in shock–vortex simulations #link(<r7>)[\[7\]].

#sec(7)[A deforming solid against a viscous liquid]
Use $b=0$ in $0<y<1$ and $b=1$ in $1<y<2$, with stream index $i in {-1,+1}$. For each layer choose an exponent $g>1$, offset $pi>=0$, reference $q_0$ and $c_v>0$. Write
$ P=p+pi, quad e=(P/(g-1)+pi)/rho +q_0, quad Theta=P/((g-1)rho c_v). $
Match the upstream $rho_0,p_0,e_0,Theta_0$ and the secant $K=g(p_0+pi)+(g+1)d/2$ across layers. Identical materials suffice. Put $Z=sqrt(rho_0 K)$ and $r=K/(K-d)$. State 1 has $rho_1=r rho_0$, $p_1=p_0+d$. The axial speeds are $u_0=D_f+Z/rho_0$, $u_1=u_0-d/Z$. The axial stretches are $J_0=1$, $J_1=1/r$.

Fix $alpha,nu,k,V,A_0>0$ and $0<xi<1$. For $0<t<nu/k$ put $A=A_0 exp(-t)$, $G=alpha t y$, $h_i=4-y+i$ and $eta_b=nu-b k t$. With front state $j in {0,1}$ set
$ u=(u_j,0,alpha(y^2/2+nu t)+b V+i A), quad
  F=mat(J_j,0,0;0,1,0;0,G,1), $
$ mu=rho eta_b, quad zeta=0, quad theta_i=h_i Theta, quad
  q_i=(0,rho Q_i,0), $
$ Q_i=eta_b alpha^2 y^3/3+(1-i xi) A^2 y + nu alpha b V+b k t alpha^2/3. $
The heat capacity is $c_v/h_i$ with advected $h_i$. Since $partial_y theta_i=-Theta$, this is Fourier conduction with positive conductivity $rho Q_i/Theta$. The off-diagonal resistance and exchange coefficients are $rho/2$ and $rho xi A^2/(2 Theta)$.

#lead[Proposition 7.][The current in every row satisfies its local law. Take a slab with compact closure whose open cell lies in the physical domain. All five heat entries are strictly positive whenever that cell contains a point $(t,D_f t,1,z)$.]

#proof[On this deformation the stored energy of Section 13 is $b k G^2/2$. Elastic traction $rho b k G$ adds to viscous traction $rho eta_b alpha y$, giving $sigma_(y z)=rho nu alpha y$. Its derivative drives the common acceleration. Drag supplies the opposed drift accelerations. The normal stresses are $-p,-p,-p+2 rho b k G^2$. The derivative $partial_y Q_i=eta_b alpha^2 y^2+(1-i xi)A^2$ balances viscosity, drag and heat exchange per unit mass. The axial jumps reduce to the matched compression. At $y=0$ traction is purely normal and heat flux vanishes. At $y=1$ the slip coefficient $rho nu alpha/V$ gives heat $rho nu alpha V$ equal to the heat flux jump. Every neighborhood of the intersection sees positive portions of the two layers, the shock and the slip face.]

#slot[A finite chamber.][For $0<T<=nu/k$ choose]
$ 0<t<T, quad abs(x-D_f T/2)<1, quad -2-R<y<2, quad abs(z)<R/2. $
At $t=T/2$ it contains the shock intersections with both the sliding plane and the arc. Replacing the lower liquid by the extension of the gas leaves all five heat integrals unchanged. The extra contact has zero throughput, no slip and zero thermal exchange. Its pressure offset changes the thermal reading and reversible work by the same amount. This gives a direct check on capillary bookkeeping.

#sec(8)[The entropy test at the sliding contact]
The base entropy is $s=c_v (log P-g log rho)$. Each upper stream carries $s_i=s/h_i$ and entropy current $m_i s_i+(0,q_i/theta_i)$. The lower streams use their corresponding unscaled gas and shifted gas entropies. Require nonnegative distributional divergence on every nonnegative test in the physical domain. Apply the test either separately to both streams or once to their sum.

On the downstream contact write $Theta_"l"$ and $Theta_"s"$ for the reference temperatures in liquid and solid. Define
$ B_i (t)=nu alpha^2/3+(1-i xi) A_0^2 exp(-2t),
  quad delta=(Theta_"s"-Theta_"l")/(nu alpha Theta_"l"). $
The incoming and outgoing $y$ heat fluxes per unit density at the seam are $B_i (t)$ and $B_i (t)+nu alpha V$. Upstream, the temperatures match.

#lead[Theorem 8.][The constituent test holds exactly for $V>=B_(-1)(0)delta$. The mixture test holds exactly for
$ V >= (2 B_(-1)(0)+B_(+1)(0))/3 delta . $
The thresholds differ strictly in this order when the solid is hotter downstream. If $delta<=0$, every allowed $V$ passes both.]

#proof[Bulk entropy production includes positive viscous and conductive contributions and the positive term proportional to $(1-i xi) A^2$. The shock gives an entropy gain. The lower contacts are insulating. At the upper seam the signed thermal entropy flux jump divided by density is
$ 1/(3+i) ((B_i (t)+nu alpha V)/Theta_"s" - (B_i (t))/Theta_"l"). $
The two factors $1/2$ and $1/4$ produce a weighted mean in the sum. Each $B_i$ decreases, so for positive $delta$ the limiting constraint comes from $t$ tending to zero. If a threshold fails, a downstream patch has strictly negative jump. Choose tests supported away from the front and shrink their support normal to that patch. The bulk contribution tends to zero while the negative trace remains.]

#slot[An exact separation.][Take $gamma=N=M=2$, $rho_0=alpha=nu=k=A_0=1$, $xi=1/2$. Then $d=2$, $K=4$, $r=2$ for the following pair.]

#tbl((.9fr,1.3fr,1fr,1fr,1fr),
  [Layer],[$(g,pi,q_0,c_v)$],[$(e_0,Theta_0)$],[$e_1$],[$Theta_1$],
  [Liquid],[$(3/2,1/2,0,2)$],[$(5/2,1)$],[$13/4$],[$3/2$],
  [Solid],[$(2,0,2,1/2)$],[$(5/2,1)$],[$13/4$],[$5/2$],
)
#caption[Table 5.][At $V=1$ the mixture meets its threshold while the constituent threshold is $11/9$. At $V=1/10$ both fail. Both choices retain the mechanical balances and the five heat terms.]

#{
  set text(size:9.4pt)
  let x(u)=102pt + 218pt*u
  let at(a,b,body)=place(top+left,dx:a,dy:b,body)
  let bar(y,a,b,c)=at(x(a),y,rect(width:x(b)-x(a),height:10pt,fill:c))
  box(width:100%,height:78pt)[
    #at(0pt,17pt,head[Mixture])
    #at(0pt,37pt,head[Each stream])
    #for (y,t) in ((17pt,1),(37pt,11/9)) {
      bar(y,0,t,rgb("#f5e0d6"))
      bar(y,t,1.5,teal)
    }
    #for (u,l) in ((0,[0]),(1,[1]),(11/9,[$11/9$]),(1.5,[1.5])){
      at(x(u),12pt,line(end:(0pt,40pt),stroke:.65pt+ink))
      at(x(u)-12pt,56pt,box(width:24pt,align(center,l)))
    }
    #at(102pt,0pt,text(fill:rust,weight:"bold")[Fails])
    #at(397pt,0pt,head[Passes])
    #at(0pt,56pt,[Slip speed $V$])
  ]
}
#caption[Figure 2.][Admissible slip speeds in Table 5. The range $1<=V<11/9$ separates mixture and constituent entropy production. Bars start at the limiting speed zero. The model requires $V>0$.]

#sec(9)[Mass follows a parcel through the shock]
For this section extend the gas throughout $y<=0$, omitting the capillary sheet. The two upper layers are unchanged. We construct a material map for each stream separately. Reference coordinates $(X,Y,Z')$ are labels. Use
$ S_m (a)=cases(a &"if " a<=0, a/m &"if " a>0), quad m>1, $
$ cal(X)_t (X,Y,Z') = (D_f t + S_m (X+A(Y)t), Y, Z'+H(t,Y)) + t v . $
Here $v$ is an arbitrary Galilean boost. In the following table $A(Y)$ denotes a transport speed, distinct from the decaying drift of Section 7.

#tbl((.77fr,.63fr,.72fr,2.5fr),
  [Label band],[$m$],[$A(Y)$],[$H(t,Y)$],
  [$Y<=0$],[$m_g$],[$N a(Y)$],[$0$],
  [$0<Y<1$],[$r$],[$Z/rho_0$],[$alpha(Y^2 t+nu t^2)/2+i A_0 (1-exp(-t))$],
  [$1<Y<2$],[$r$],[$Z/rho_0$],[As above, plus $V t$],
)
#caption[Table 6.][The upstream transport speed is relative to the front. At zero time the first coordinate is $S_m (X)$, so labels already on the compressed side are scaled.]

#lead[Theorem 9.][Let $E$ be any measurable set in one label band and $w$ a nonnegative measurable observation weight. For each stream,
$ integral_(cal(X)_t (E)) rho_i (t,x) w(x) thin d x
 = integral_E rho_"ref" (Y) w(cal(X)_t (Lambda)) thin d Lambda , $
where $Lambda=(X,Y,Z')$ and $rho_"ref"$ equals $1/a(Y)^2$ in the gas and $rho_0$ above. The identity allows infinite nonnegative integrals. Consequently the mass of the parcel is independent of time, even when it straddles the front.]

#proof[At fixed time each formula extends to a homeomorphism. Undo the boost, recover $Y$, then invert the shear translation and the increasing map $S_m$. Away from $X+A(Y)t=0$ the Jacobian determinant is 1 or $1/m$. On both sides its product with the selected density equals $rho_"ref"$. The transition graph is null by slicing at fixed $Y,Z'$. Change variables on the two open sides. Taking $w=1$ proves the mass assertion.]

#slot[Which gradient is physical?][The time derivative has a corner at a shock crossing. The two one-sided velocities match the Eulerian traces. In the solid the label derivative is exactly the matrix $F$ in Section 7. In the gas the passive Eulerian tensor has determinant one and requires scaling its first column by the axial stretch. Treating it as the parcel Jacobian would lose compression. The maps on opposite sides of the sliding contact need no common tangential displacement.]

#slot[Example.][With $r=2$ take labels covering unit transverse area and split them at $X=-A t$. Lengths 1 and 1 in the reference interval become 1 and $1/2$ in space. The two masses are $rho_0$ and $(2rho_0)/2$. A single density or a single Jacobian for the whole parcel would give the wrong result.]

#sec(10)[When the jump data identify the heating]
Return to any finite graph tree. Fix known solid isentropes and one common stiffened gas law per fluid index on its visible crossings. Its parameters may be unknown. This is an extra material labeling assumption. In particular the various fluids of Figure 1 need not satisfy it under a single shared stream index.

Call a fluid crossing active when $j!=0$ and the density changes. Using the two traces define
$ S=p^+ + p^-, quad
  Y=((p^+ - p^-)(rho^+ + rho^-))/(rho^+ - rho^-). $
Eliminating the reference energy in the Hugoniot relation gives $Y=g S+2 g pi$. The secant data come from visible faces, with the almost-everywhere convention of Section 2.

#lead[Theorem 10.][Suppose for each index either active crossings are absent almost everywhere or $S$ is essentially nonconstant on them. Then the mesh and the specified solid isentropes determine the physical face loads almost everywhere. With the regularity of Section 5 they determine the slab heat entries and signed work.]

#proof[On a full-measure set of active crossings any two admissible slopes satisfy the affine law. Choose two different pressure sums there. Their difference fixes $g$ and the intercept fixes $pi$. One measured thermal energy fixes the reference constant. This determines the isentropic compression energy and hence the shock heat. When no active fluid crossing is present, the exponent drops out. Use the prescribed solid isentrope at solid crossings and the zero-throughput rule for slip. Integrate the resulting loads on exposed faces.]

This existence proof uses classical choice for a fitted slope. Near equal pressure sums a quotient can amplify measurement noise. The exact theorem gives no positive separation or numerical conditioning.

#slot[One shock can be insufficient.][Take a stationary planar shock with $(rho,e,theta,p,u_x)=(1,4,1,1,3)$ and $(3/2,29/6,8/3,4,2)$. Under the uncalibrated front law, the same fields support two gas labels.]

#tbl((1.6fr,.9fr,.9fr,1.4fr),
  [$(g,pi,q_0,c_v)$],[Shock],[Work],[Predicted $theta^+$],
  [$(3,0,7/2,1/2)$],[$5/8$],[$15/8$],[$8/3$],
  [$(2,5/4,1/2,9/4)$],[$3/8$],[$17/8$],[$14/9$],
)
#caption[Table 7.][The total is $5/2$ per unit area and time. Both predict the same upstream temperature. The basic jump law here fits energy and pressure but does not require two-sided temperature consistency. Enforcing that consistency excludes the second row.]

To see the ambiguity directly, both rows give $S=5$ and $Y=15$. Thus the data enforce only $5g+2g pi=15$. If a second admissible crossing gives $(S',Y')$ with $S'!=5$, the new slope is $(Y'-15)/(S'-5)$. Repeating the original jump at many places still gives only one equation. A second temperature calibration is useful precisely because it supplies an independent constraint.

#sec(11)[A sharp interval for solid shock heating]
For the solid of Section 7 let $tau_j=1/rho_j$ and $s_j=c_v log(P_j/rho_j^g)$ be its unscaled entropy. Write $Delta tau=tau_0-tau_1>0$ and $Delta s=s_1-s_0>0$. The two observed states are $A=(tau_0,s_0)$ and $B=(tau_1,s_1)$. Compression at fixed upstream entropy reaches $C_*=(tau_1,s_0)$.

The unknown caloric energy $U(tau,s)$ is smooth on $tau>0$, with $-U_tau>0$, $U_s>0$ and positive definite Hessian throughout. It agrees on neighborhoods of $A,B$ with the stiffened law
$ U_0(tau,s)=tau (exp(s/c_v) tau^(-g)/(g-1)+pi)+q_0 . $
Neighborhood sizes are free. For a stream with tag $h_i$ use $U(tau,h_i s_i)$. The heat convention subtracts adiabatic compression, as in the gas diagnostic of Ryu and colleagues #link(<r8>)[\[8\]]. Per stream and unit projected front area the result is
$ q_*= Z(e_1-U(C_*)), quad
  q_"max"=min(d^2/(2Z), Z Theta_1 Delta s) . $

#lead[Theorem 11.][The exact range of $q_*$ is $(0,q_"max")$. All these choices preserve the observed states and their constitutive neighborhoods, the weak right-hand sides and the four other heats. The compressive work changes by the opposite amount. The fields continue to solve the system with strictly positive rank-one and entropy second variations on the short time interval in Section 13.]

#proof[Strict supporting planes at $A,B$ and increasing entropy give
$ max(e_0+p_0 Delta tau, e_1-Theta_1 Delta s) < U(C_*) < e_1. $
The mechanical gap equals $Z(e_1-e_0-p_0 Delta tau)=d^2/(2Z)$. For any interior value $u$ choose the gradient $(-p,T)$ at $C_*$ with
$ p>(u-e_0)/(Delta tau), quad 0<T<(e_1-u)/(Delta s). $
The new supporting plane lies strictly below both measured energies. The original two germs already separate strictly. The finite interpolation result in the proof library extends these germs and a positive-curvature germ at $C_*$. It glues local convex functions by smooth maxima, preserving the gradient cone and strict Hessian positivity. Thus the missing value can be prescribed. All measured derivatives remain fixed, and only the work–heat split changes.]

This argument prescribes smooth functions on neighborhoods. Convex extension from first-order data alone, as in Azagra #link(<r9>)[\[9\]], addresses a different regularity question. The strict inequalities explain why neither endpoint is attained.

#slot[Example from Table 5.][The solid has $Z=2$, $(tau_0,tau_1)=(1,1/2)$ and $Delta s=log(5/4)/2$. The two caps are 1 and $5 log(5/4)/2$, so the smaller cap is approximately $0.55786$. The baseline gives $U_0 (C_*)=3$ and $q_*=1/2$. Even exact local derivatives at both states leave room both above and below that value.]

#sec(12)[Five physical terms and three signed errors]
Let $phi$ be compactly supported, nonnegative, measurable, bounded on compact sets, zero outside the physical domain, and positive on a neighborhood of a shock–slip intersection. Its exposure to both solid streams is
$ A_phi=2 integral_(y>1) phi(t,D_f t,y,z) thin d t thin d y thin d z >0. $
Let $H_0$ be the baseline shock integral minus $A_phi$ times the baseline solid rate. By Theorem 11 the exact total shock interval is $(H_0,H_0+W)$ with $W=A_phi q_"max"$. For any proposed estimate $y$ the least uniform error bound is $abs(y-H_0-W/2)+W/2$. This also holds for the indicator of a slab from Proposition 7.

#slot[Numerical comparison.][Use such a slab, a finite-volume scheme, its exact semidiscrete path $q$, a converged backward Euler history $u$ and a stopped history $z$ with compatible initialization. Write $I_q,I_u,I_z$ for their thermal increments over the same time span, $I$ for the continuum increment, and $D=I_z-I$. Define]
$ X=I_q-I, quad Y=I_u-I_q, quad Z_e=I_z-I_u. $
These are signed space, time and iteration terms. Assume the discrete balances, the path bounds and the domain checks in the verification protocol of Section 17. Let $R,S$ be its upper bounds on $abs(I_q-I_z)$ and $abs(I_z-I_u)$.

#lead[Theorem 12.][For the five entries $bold(H)=(H,D_"drag",F_"l",F_"s",L)$,
$ C+sum_i bold(H)_i+X+Y+Z_e=I_z+Phi_"out". $
For $c C+w dot bold(H)+alpha X+beta Y+gamma Z_e$ use the midpoint split from Section 11 plus $alpha D$. The uniform error radius is
$ abs(w_0-c) W/2 + abs(alpha-beta) R + abs(beta-gamma) S. $
This is optimal over the product of the admissible caloric laws and the signed enclosure $abs(X-D)<=R$, $abs(Z_e)<=S$, $X+Y+Z_e=D$.]

#proof[Insert the three increments into Theorem 5 and telescope. Eliminating $Y$ leaves independent deviations $X-D$ and $Z_e$ with coefficients $alpha-beta$ and $gamma-beta$. The heat deviation carries $w_0-c$. Choose the signs independently and approach an endpoint of the heat interval. This gives the supremum even when equality is unattained.]

For $R,S>0$ exactly known combinations require $w_0=c$ and $alpha=beta=gamma$. The bound uses the continuum increment or an equivalent observation. The extremal triples need not occur in any one solver. A stopped residual alone misses the change in power along the discrete history.

#slot[An imperfect slab reconstruction.][If its closure gap obeys $abs(g)<=B$, write $D'=I_z+Phi_"out"-C-sum_i bold(H)_i$ for the observed imbalance. Under the same path checks the three errors relative to that reconstruction sum to $D'-g$. Hence]
$ abs(alpha X+beta Y+gamma Z_e-alpha D')<=abs(alpha) B+abs(alpha-beta) R+abs(beta-gamma) S. $

#sec(13)[Stability of the measured solid]
Let $F=F(J,G)$ denote the matrix in Section 7. For a general matrix $F$ form $B=F^top F$, $J=det F$, $G=B_(y z)$ and set
$ B_* = mat(J^2,0,0;0,1+G^2,G;0,G,1), quad E=B-B_*, $
$ W_w (F)=k/2 G^2 + (w k)/2 norm(E)^2. $
Use $W_w$ in the solid and zero stored energy in both liquids and the gas. The law is objective under proper rotations. On all measured matrices $E=0$, hence energy and its first derivative are independent of $w$.

For vectors $a,b$, entropy increment $c$ and $F_t=F+t a ⊗ b$ test the second derivative at zero of
$ W_w (F_t)+U_i (det(F_t)/rho_0,s_i+t c). $
A uniform positive margin $m$ means a lower bound $m(abs(a)^2 abs(b)^2+c^2)$ at every realized solid state. Write $j_*=(g-1)/(g+1)$ and $K_0=(p_0+pi)/rho_0$.

#lead[Theorem 13.][For $w=1$ and the baseline caloric law, or any matching law from Theorem 11, the test is positive in every nonzero direction up to
$ T_* = min(nu/k, j_*^2/(10 alpha), K_0/(10 k alpha)). $
For the baseline caloric law there is an explicit $w_0>0$ giving a uniform positive margin for every $w>=w_0$ on the full open interval $0<t<nu/k$. The same constants work at every pressure rise for fixed drive and upstream solid.]

#proof[Along rank-one lines the determinant is affine. Completing the square in entropy leaves a determinant penalty with modulus $P_j/(rho_j J_j^2)>=K_0$. The shear term contributes a mixed product of indefinite sign. For $w=1$ its smallness follows from $abs(G)<2 alpha T_*$. For the full interval bound the mixed product by the positive determinant, shear and mismatch squares, using $J>=j_*$ and $abs(G)<=2 alpha nu/k$. The following sufficient weight leaves a positive margin.]

Set $A=j_*^(-2)$, $M_*=2 alpha nu/k$, $B_0=min(1+M_*^4,1+A^2)$. Then
$ w_0= min(k,K_0)/(2k) + 1/2 max(
 A(1+M_*^2)/2, ((3+k A/K_0)B_0+1+8M_*^2)/4). $
#slot[Example from Table 5.][Take the solid with $K_0=1/2$, $j_*=1/3$, $k=alpha=nu=1$. Then $A=9$, $M_*=2$, $B_0=17$. The sufficient weight is $1/4+1/2 max(45/2,390/4)=49$. The short time bound for the original $w=1$ is $1/90$. With $w=49$ the certified interval extends to $0<t<1$ without changing any measured stress.]

The sufficient weight can be conservative. The stability test is local in the measured states. It does not imply stability of perturbations of the moving boundary.

#sec(14)[Which caloric laws admit uniform stability?]
A smooth law can be strictly stable at each state while its weakest direction tends to zero along a sequence. The uniform question concerns *one* lower bound and *one* elastic law for a collection of traces.

Keep the drive $(alpha,nu,k,V,A_0,xi)$ and upstream solid fixed. Allow the pressure rise, profile, geometry, side, stream and observation point to vary. At each trace choose a local $C^2$ caloric law $U_i$ and entropy $s_i$. The observation point is in the solid band, allowing its lower boundary, during $0<t<nu/k$. Define
$ D_0="diag"(1/rho_0,1), quad
  H=D_0 nabla^2 U_i (J/rho_0,s_i) D_0 . $
Here $H$ is a two-by-two symmetric matrix. The reference density in this scaling stays fixed across the family.

#lead[Theorem 14.][There exists an elastic law in the reinforced family with a common positive mixed margin on all the specified traces if and only if, for some $K>0$, every trace satisfies
$ "tr" H>0, quad (det H)/("tr" H)>=K. $
The equivalence also holds if the admissible elastic laws are enlarged to all laws locally constant along $J mapsto F(J,G)$ at each tested matrix.]

#proof[Choose $a=v e_x$, $b=e_x$ in the rank-one test. Only $J$ varies, so elastic energy is constant on the line near the observation. The mixed curvature reduces to $(v,c)^top H(v,c)$. A lower bound $m(v^2+c^2)$ forces each eigenvalue to be at least $m$. Consequently $det H/("tr" H)>=m/2$.

For the reverse implication, the determinant-to-trace ratio bounds the smaller positive eigenvalue from below. The caloric curvature therefore controls both the determinant variation and $c$ by $K$. Apply the elastic estimate of Section 13 with $K$ in place of $K_0$. Taking the larger of that weight and the original $w_0$ handles the entire collection.]

#slot[Example.][For $H="diag"(1,1/n)$ with positive integers $n$ the ratio is $1/(n+1)$. Each matrix is positive definite. No one positive mixed margin works for the sequence, even if transverse reinforcement is increased without limit.]

#slot[How to check a single material.][With $H=mat(a,b;b,c)$ the required quantities are $a+c$ and $(a c-b^2)/(a+c)$. A large measured value of $a$ alone says little when $b^2$ approaches $a c$. For a finite collection a positive minimum of the ratios is sufficient. For an infinite sweep the lower bound must be independent of the local state.]

#slot[Scope.][The criterion compares second derivatives. A candidate chart must separately reproduce the energy, pressure and temperature required by a given flow. The caloric replacements in Section 11 satisfy that stronger condition by matching whole neighborhoods.]

#sec(15)[A hidden transverse stiffness]
Fitting hyperelastic models can return several optimal parameter sets for the same data #link(<r10>)[\[10\]]. Here the data are entire noiseless fields. Keep the family from Section 14, now with its physical caloric charts. The record contains the branch fields, realized energies, Piola and Cauchy stresses, loads, currents, residuals, bounds, heat integrals and wall fluxes in every boosted frame. It also includes the original entropy currents. It excludes the full constitutive functions evaluated away from the observed deformations.

After seeing this record, a survey may choose a matrix, inspect the energy and its derivative, then choose another based on the reply. At $E!=0$ the reply even includes the germ of both functions. Each realized survey terminates after finitely many queries. The survey is fixed before constructing the alternative material.

#lead[Theorem 15.][For every such survey, every $epsilon>0$ and every $L>=2 k w_0$ there exists a smooth, objective, nonnegative stored energy $W$ with derivative $P$ satisfying, for every matrix,
$ abs(W-W_(w_0)) + norm(P-P_(w_0)) < epsilon . $
It produces the same record and survey result as $W_(w_0)$ yet has transverse second variation $L$ at every realized solid point in every frame. The weak laws, the uniform margin and all five heats persist. The stream entropy law holds when $V$ meets or exceeds the constituent threshold in Section 8.]

#proof[At a measured $F=F(J,G)$ consider $F_t=F+t e_y ⊗ e_x$. Its determinant stays fixed and the only nonzero entries of $E$ are $E_(x x)=t^2$, $E_(x y)=E_(y x)=t$. Thus
$ W_w (F_t)-W_w (F)=2 w k (t^2/2+t^4/4). $
Set $w=L/(2k)$. Write $D=k norm(E)^2/2$. Add $(w-w_0)D$ near its zero set within a ball containing all physical matrices, using a smooth objective radial cutoff. Truncate the added term to zero for $D>=2 delta$ with a smooth scalar cutoff equal to the identity near zero and with slope bounded independently of $delta$. On the compact ball $nabla D$ vanishes at every zero. The correction and derivative become uniformly small as $delta$ shrinks.

Run the survey on the baseline. Its finite list of positive discrepancies has a positive minimum if nonempty. Take $2 delta$ below that minimum. Every reply is unchanged along this path, so induction gives the same adaptive outcome. Near the realized matrices the new energy agrees with $W_w$, giving the claimed second derivative and margin.]

The quantifier order matters. The substitute can depend on the survey. A common neighborhood for all laws would change the inference problem.

#slot[Why varying the shock can miss this derivative.][Changing normal Mach number changes $J$ and observing later times changes $G$. Both motions stay on $E=0$. A transverse shear leaves this set immediately. The missing experiment must perturb the sample away from the two-parameter family, even if a continuum of shocks has already been measured.]

#sec(16)[Which extra experiments determine stiffness?]
At one fixed experiment add a smooth volume correction $f(tau)$ to the caloric law. Require $abs(f)+abs(f')<epsilon$ everywhere and $f=f'=0$ at both front volumes and on a test set $cal(V)$. Away from those two volumes require the zero germ at each tested volume. Also retain all replies of Section 15 at $F(J,G)+t e_y ⊗ e_x$ for every $J,G$ and $t in cal(T)$. Require agreement of elastic energy and its derivative with the baseline wherever $E=0$. There the energy must also equal $W_w$ locally if $norm(F)^2<4+M_*^2$, for a single $w>=w_0$. These are the restrictions on elastic replacements used here.

Put $B_j=P_j/(rho_j J_j^2)$. The axial isentropic response at side $j$ is
$ Q_j=g B_j + (f''(tau_j))/rho_0^2. $
Write $a in cal(V)'$ for accumulation by *distinct* test values.

#lead[Theorem 16.][For prescribed $Q_0,Q_1$, arbitrarily large transverse response is compatible with the measurements, positive mixed margin and any fixed finite adaptive survey exactly when
$ Q_j>(g-1)B_j, quad tau_j in cal(V)' => Q_j=g B_j
  quad (j=0,1), quad 0 in.not cal(T)' . $
If the same correction must also preserve front readings through a sweep of all $N>1$ at fixed gas exponent, drive, upstream solid and laboratory setting, both $Q_j$ must equal $g B_j$. The shear condition remains necessary and sufficient for unbounded transverse response.]

#proof[Minimize the axial quadratic form over the entropy increment. The remaining coefficient is $Q_j-(g-1)B_j$. If measured volumes accumulate at $tau_j$, the zero first derivatives force $f''(tau_j)=0$. At isolated volumes use disjoint smooth truncated quadratics with the desired curvatures. Their first derivatives can be arbitrarily small. Apply Theorem 14 to the corrected traces. Accumulating transverse samples determine the derivative of traction at zero. Otherwise the support in Theorem 15 can avoid all nonzero test amplitudes. Finally the sweep fills the open interval $(j_* /rho_0,1/rho_0)$, which accumulates at both relevant volumes.]

#slot[Noise with a known calibration range.][Suppose the probe traction $P_(y x)(F_t)$ equals $L(t+t^3)$ throughout $[0,T]$, $T>0$, and the measured curve $y$ has uniform absolute error at most $epsilon$. Then $y(T)/(T+T^3)$ has optimal error $epsilon/(T+T^3)$. Two slopes separated by twice that radius admit the same midpoint curve within tolerance. The localized laws in Section 15 have no common positive calibration range.]

#slot[Finite versus accumulating tests.][For $cal(V)={tau_0,tau_1}$ and $cal(T)={0,1/10}$ neither limiting test is available. Both axial responses can vary above their strict lower bounds. In contrast, exact samples at $t=1/n$ for every positive integer $n$ force the baseline transverse slope. This conclusion relies on exact traction values as amplitudes tend to zero.]

These volume corrections certify local curvature and front data. They carry no global convexity guarantee of the kind imposed in Section 11.

#sec(17)[Verification protocol]
The proof sources live under #mono[research/proofs/formal/]. The four import roots are #code[ImpactParticleMass], #code[ImpactReinforced], #code[ImpactResolvedInfer] and #code[ImpactStableMach]. The map #code[records/atlas/claims.tsv] associates Sections 2–16 with 2,112 named declarations in 285 modules. These include supporting lemmas and shared foundations. For example, #code[ImpactAtlasCheck] contains the zero-defect equivalence, while the explicit fields are checked by #code[ImpactRimSystem].

#tbl((.56fr,1.26fr,2.18fr),
  [Section],[Module after Impact],[Selected declarations],
  [2–4],[AtlasEquivalence, AtlasBulk, AtlasCheck],[#mono[weak_iff, interior_iff, all_iff]],
  [4–5],[SurfaceConverse, AtlasLedger],[#mono[conservation_iff, gap_bound, closed]],
  [6–7],[RailMach, RimControl, RimHeat],[#mono[all_mach, balance, heats_eq]],
  [8],[RimEntropyThreshold],[#mono[separated_laws, threshold_order]],
  [9],[ParticleMass],[#mono[particle_parcel, gas_particle_parcel]],
  [10],[ResolvedInfer],[#mono[inferred_slab, no_universal_front]],
  [11–12],[StableMach, StablePath],[#mono[sharp, all_mach, arc_path]],
  [13–14],[ReinforcedMach, ReinforcedCriterion],[#mono[all_mach, chart_criterion]],
  [15–16],[ReinforcedLaboratory, Reinforced],[#mono[simultaneous, joint_unbounded, common_sweep]],
)
#caption[Table 8.][Module names omit the prefix Impact. Declaration names omit namespaces. The map gives exact names as printed by Lean.]

#slot[Conditions on the discrete comparison.][#mono[CompareFV.Trial] supplies increasing times, common initial data, physical states, a semidiscrete balance and the exact implicit updates of $u$. For #mono[FVTube.Checked], verify the interpolated segments, state and time moduli, a one-sided stability bound $mu_n$, $1-Delta t_n mu_n>0$, and both propagated radii below the terminal mass floor. Verify domain membership of the exact paths separately. #mono[FVTube.fromPath] uses the stopped path in coordinates shifted by terminal velocities to compute the two bounds. A path alone cannot certify its own stability hypotheses.]

#slot[Reproduction.][Use Python 3.10 or newer, Git, Lake and Lean 4.19.0. Run the following from #mono[research/] with the pinned project. The first line can be omitted if #mono[MATHLIB_PROJECT] points to an existing compatible checkout.]
#block(fill:tint,inset:8pt,width:100%)[
 #mono[(cd proofs && lake update && lake exe cache get) #linebreak()
 python3 -B verify.py atlas #raw("--list") #linebreak()
 python3 -B verify.py atlas #linebreak()
 python3 -B check_records.py #linebreak()
 python3 -B typeset.py atlas]
]
#mini[The last command uses the Python package typst 0.15.2. The record checker compares fingerprints and declaration names. The verification command separately compiles and replays the proofs.]

#sec(18)[Interpretation and references]
#slot[What the record supports.][Use the manufactured fields to test fluxes at moving walls, tangential slip and compression with known ground truth. The entropy counterexample in Section 8 checks whether a solver reports a failed constituent test even when its mixture passes. Theorems 11 and 15 distinguish two experimental limitations. A measured jump may miss a caloric state on the compression path. Even an instrument that supplies the actual heat can miss a transverse derivative.]

#slot[Limits.][The construction prescribes a plane shock with shear, a smooth capillary geometry and an explicit deformation on a finite interval. It does not resolve existence or uniqueness for arbitrary three-dimensional initial data, vortex cores, topology changes, contact lines, fracture or unrestricted moving surfaces. No conclusion on computational speed or convergence follows from the exact fields. The literature comparison is selective. We make no priority claim.]

#slot[Audit.][The archived report covers 557 local modules and 4,498 named source results. The independent counts in the audit and kernel replay agree on 7,420 theorem declarations including generated auxiliaries. The run reused 342 compiled modules before the full replay. The allowed axioms are #mono[propext], #mono[Classical.choice] and #mono[Quot.sound]. The record fixes the mathlib revision and source fingerprint. Lean checks the formal statements. The explanatory examples, illustrations and prose remain subject to review.]

== References
#tight[
#set text(size:10.1pt)
#set par(leading:5.1pt)
#ref(1)[D. H. Wagner (2009). #link("https://www.math.ntnu.no/conservation/2009/002.pdf")[Symmetric hyperbolic equations of motion for a hyperelastic material]. Conservation Laws Preprint 2009-002.] <r1>
#ref(2)[M. Dumbser, I. Peshkov, E. Romenski and O. Zanotti (2015). #link("https://arxiv.org/abs/1511.08995")[High order ADER schemes for a unified first order hyperbolic formulation of continuum mechanics, viscous heat-conducting fluids and elastic solids]. arXiv 1511.08995.] <r2>
#ref(3)[H. Jackson and N. Nikiforakis (2019). #link("https://arxiv.org/abs/1904.03712")[A unified Eulerian framework for multimaterial continuum mechanics]. arXiv 1904.03712.] <r3>
#ref(4)[P. Cermelli, E. Fried and M. E. Gurtin (2005). #link("https://doi.org/10.1017/S0022112005006695")[Transport relations for surface integrals arising in the formulation of balance laws for evolving fluid interfaces]. Journal of Fluid Mechanics 544, 339–351.] <r4>
#ref(5)[D. Bothe (2022). #link("https://arxiv.org/abs/2010.05989")[Sharp-interface continuum thermodynamics of multicomponent fluid systems with interfacial mass]. arXiv 2010.05989, version 2.] <r5>
#ref(6)[H. S. Ribner (1954). #link("https://ntrs.nasa.gov/citations/19930092192")[Convection of a pattern of vorticity through a shock wave]. NACA TR 1164.] <r6>
#ref(7)[O. Inoue and Y. Hattori (1999). #link("https://doi.org/10.1017/S0022112098003565")[Sound generation by shock–vortex interactions]. Journal of Fluid Mechanics 380, 81–116.] <r7>
#ref(8)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/abs/astro-ph/0305164")[Cosmological shock waves and their role in the large scale structure of the universe]. arXiv astro-ph/0305164, equation 3.] <r8>
#ref(9)[D. Azagra (2020). #link("https://arxiv.org/abs/1905.02127")[Locally $C^(1,1)$ convex extensions of 1-jets]. arXiv 1905.02127, version 5.] <r9>
#ref(10)[R. W. Ogden, G. Saccomandi and I. Sgura (2004). #link("https://doi.org/10.1007/s00466-004-0593-y")[Fitting hyperelastic models to experimental data]. Computational Mechanics 34, 484–502.] <r10>
]
#mini[Preprint for review. AI assistance was used in mathematical development, implementation and writing.]
