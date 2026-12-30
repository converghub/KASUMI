#import "style.typ": *
#show: paper.with(
  id: "WP 30",
  title: "Capillary work and shock heating in a translating three-phase flow",
  short: "Moving chambers, energy tests and material certificates",
  date: "30 December 2026",
)
#set text(size:11.9pt)
#set par(leading:7.7pt,spacing:10.5pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4.6pt),..body))
#let sec = linebreak-section

#label[Abstract] \
A shock cuts a cylindrical liquid–gas contact and a sliding liquid–solid interface. The whole chamber can register zero capillary work while its halves exchange energy with opposite signs. We derive the transfer from the weak equations and show how four scalar measurements recover radius, tension and transverse motion. A second experiment audits mechanical balance using energy alone. Five frames suffice, and a regular tetrahedron with its center is the unique optimal geometry under simultaneous error bounds. We separate five heating mechanisms and three comparison errors for an explicit drag calculation. Finally we show how unknown solid thermodynamics limits that separation, even with complete observations at the two end states. Lean checks the theorems and two rational material reports.

= 1#h(.65em)What a single integral can hide

#{
  let seg(a,b,col:rule,w:.65pt)=place(top+left,line(start:a,end:b,stroke:w+col))
  let mark(x,y,body,col:ink)=place(top+left,dx:x,dy:y,text(size:9.5pt,fill:col,body))
  let fill(x,y,w,h,col)=place(top+left,dx:x,dy:y,rect(width:w,height:h,fill:col))
  let s(j) = (j - 50)/100
  let h(j) = 58pt + 185pt * (calc.sqrt(1 - calc.pow(s(j),2)) - 1)
  let y(j) = 63pt + 74pt*s(j)/calc.sqrt(1-calc.pow(s(j),2))
  box(width:100%,height:130pt)[
    #mark(4pt,0pt,head[Transverse section, axis out of page])
    #mark(240pt,0pt,head[Power per projected area, divided by $sigma/R$])
    #fill(5pt,18pt,200pt,85pt,rgb("#eff4f9"))
    #for j in range(100) {
      let x=5pt+2pt*j
      let z=241pt+2pt*j
      fill(x,h(j),2.1pt,103pt - h(j),rgb("#d3ece6"))
      fill(z,calc.min(y(j),63pt),2.1pt,calc.abs(63pt - y(j)),if j < 50 {rgb("#d3ece6")} else {rgb("#f7e7dc")})
      seg((x,h(j)),(x+2pt,h(j+1)),col:teal,w:1.2pt)
      seg((z,y(j)),(z+2pt,y(j+1)),col:if j < 50 {teal} else {rust},w:1.3pt)
    }
    #seg((105pt,18pt),(105pt,103pt))
    #seg((341pt,18pt),(341pt,106pt))
    #seg((237pt,63pt),(446pt,63pt),col:grey)
    #mark(115pt,25pt,[Gas])
    #mark(15pt,77pt,[Lower liquid])
    #mark(116pt,77pt,[Motion $arrow.r$])
    #mark(251pt,41pt,[+],col:teal)
    #mark(415pt,73pt,[−],col:rust)
    #for x in (5pt,241pt) {
      mark(x,110pt,[$-R/2$])
      mark(x+97pt,110pt,[$0$])
      mark(x+181pt,110pt,[$R/2$])
    }
  ]
}
#caption[Figure 1.][Coordinate $z$ runs from left to right. The arc translates with transverse velocity $(v_y,v_z)=(0,1)$. The normalized power is $-z/sqrt(R^2-z^2)$. Its integral vanishes by symmetry. The sliding interface above the gas and upper liquid produces slip heat.]

Capillary work enters the balance of *total* bulk energy. To measure heat we instead integrate the thermal current and subtract the reversible work. A third quantity, the residual of the combined bulk and surface equations, vanishes on an exact solution in every frame. Confusing these quantities can turn a physical energy transfer into an apparent numerical error.

#lead[Scope.][Sections 2–8 derive the three observables and their mechanical inverses. Sections 9–11 study a calibrated thermal law. Sections 12–15 identify what survives a change of material. All variables are nondimensional.]

#slot[One joint experiment.][At every positive laboratory Mach number $M$ and radius $R>0$, choose $sigma=R/(2 gamma)$ and $(v_y,v_z)=(M,0)$. For every duration below the unit-weight horizon, one solution exhibits strictly positive net capillary work $4 T sigma M$, detects all five heat terms, and admits the five-reading experiment of Section 11 at width increment three. We may prescribe the incident signed curl independently. At zero laboratory Mach the transverse motion must vanish for this inlet.]

#sec(2)[The weak equations and their surface terms]
Let $X=(t,x,y,z)$. A finite binary partition cuts space–time along $C^1$ graphs $ell(X)=X_k-h(hat(X)_k)=0$ with $k$ spatial. Write $n=d ell$ and $[C]=C^+-C^-$, with the plus side given by $ell>0$. For a current $C$, bulk source $s$ and face source $b$ the tested equation is
$ integral C dot nabla_X phi thin d X + integral s phi thin d X +
  sum_"faces" integral b phi thin d hat(X)_k = 0 . $
Use compactly supported $C^1$ tests in the open domain, smooth extensions of leaf currents of class $C^1$, and measurable, locally bounded sources. Only exposed faces count. The face integral uses the native graph parameters and the unnormalized $n$. Closed supports of tests must lie inside the open region. Integration by parts on the leaves gives $"Div" C=s$ and $n dot [C]=b$ as the corresponding bulk and trace conditions.

Each stream has density $rho$, velocity $u$, specific thermal energy $e$, temperature $theta$, heat flux $q$, pressure $p$ and deformation gradient $F$. Write $m=rho(1,u)$, $U=e m+(0,q)$, $D="sym" nabla u$ and $C_a=(0,rho F_(dot a))$. For stored energy $W$ and viscosity $mu$ the stresses in our example are
$ tau=-p I+rho(partial_F W) F^top+2 mu D, quad Phi=2 mu norm(D)^2 . $

#tbl((.8fr,1.98fr,1.32fr),
 [Rows],[Current],[Volume source],
 [Mass],[$m$],[$0$],
 [Momentum],[$m u_j-(0,tau_(j dot))$],[$-f_j$],
 [Energy],[$U+m(W+abs(u)^2/2)-(0,tau^top u)$],[$s$],
 [Columns],[$C_a$],[$0$],
 [Strain],[$m F_(j a)-u_j C_a$],[$0$],
 [Thermal],[$U$],[$-p "div" u+Phi+s+u dot f$],
)
#caption[Table 1.][Eighteen scalar rows per stream. Columns and strain are masked in fluids. In a solid their conservation gives the smooth kinematics and the compatibility conditions at a crossing.]

For a symmetric coefficient array $B$, set $(L_B u)_i=sum_j B_(i j)(u_i-u_j)$. With resistance $K$ and heat exchange $H$, $f=L_K u$ and $s=-L_K abs(u)^2/2-L_H theta$. Summing $s+u dot f$ leaves drag heating. The strain equation removes stored elastic work when passing from total to thermal energy.

At a contact with isotropic tension each stream also carries a sheet of energy. Its momentum and energy currents cancel the bulk force and power terms in the weak equations. The sheet carries no mass here. Models with interfacial mass have additional balances #link(<r1>)[\[1\]].

#slot[Traces.][For common mass throughput $j=n dot m$, let $c_a=n dot C_a$. At a solid crossing with $j!=0$, the column and strain equations require]
$ [c_a]=0, quad j[F_(dot a)]=c_a [u]. $
At a material contact $j=0$, take the column and strain face sources to be $[c_a]$ and $-[u c_a]$. These exactly account for terminating solid columns at the boundary. Momentum and energy jumps transmit applied force and power, while the thermal jump contains reversible work, shock dissipation and slip. Their sum is determined by the thermal row. Recovering each term requires constitutive information.

#sec(3)[A shock through four layers]
Work in the frame of a planar front at $x=0$. The moving solution adds a constant $v$ to every velocity and evaluates the base fields at $(t,bold(x)-t v)$. Write $(x,y,z)$ for these comoving coordinates. Let $R,sigma>0$ be the radius and tension per stream. On $abs(z)<R/2$ put
$ r(z)=sqrt(R^2-z^2), quad h(z)=-1-r(z), quad Delta=sigma/R . $
The physical region has $y<2$, $0<t<nu/k$. Each of the following layers has two streams and an upstream ($x<0$) and downstream ($x>0$) state.

#tbl((1.05fr,1.15fr,2.1fr),
 [Location],[Material],[Mechanism],
 [$y<h(z)$],[Lower liquid],[Offset pressure and energy],
 [$h(z)<y<0$],[Gas],[Inviscid axial shear],
 [$0<y<1$],[Upper liquid],[Viscosity and drag],
 [$1<y<2$],[Deforming solid],[Viscosity, drag and elastic storage],
)
#caption[Table 2.][The front jumps in every layer. Both streams coincide in the lower two. The contact at $y=1$ slips. The surface at $y=h(z)$ bends in the transverse section.]

Take $gamma,N>1$ and a positive $C^2$ profile $a(y)$. Set
$ p_0=1/gamma, quad d=(2(N^2-1))/(gamma+1), quad
  m_g=((gamma+1)N^2)/((gamma-1)N^2+2). $
For $j=0,1$ on the upstream and downstream sides let $p_j=p_0+j d$. The gas density is $m_g^j/a^2$, the axial speed $N a/m_g^j$ and $e=theta=p_j/((gamma-1)rho)$. Both transverse speeds and heat flux vanish. Below the arc replace $p$ by $p-Delta$ and $e$ by $e+Delta/rho$. The pressure shift balances curvature. Positive absolute pressure everywhere is equivalent to $Delta<p_0$.

#slot[Upper traces.][Choose a common stiffened law with $g>1$, $pi>=0$, $c_v>0$, reference energy $q_0 in RR$ and upstream density $rho_0>0$. Write $P_j=p_j+pi$. The pressure jump fixes]
$ K_0=g P_0+(g+1)d/2, quad Z=sqrt(rho_0 K_0), quad m=K_0/(K_0-d), $
$ rho_j=rho_0 m^j, quad u_(x j)=Z/rho_j, quad J_j=1/m^j, $
$ e_j=(P_j/(g-1)+pi)/rho_j+q_0, quad Theta_j=P_j/((g-1)rho_j c_v). $
Here $Z$ is the normal mass flux and $J_j$ the axial stretch. The common law suffices for the existence results. Several proofs also allow different exponents under additional matching and entropy conditions.

#slot[Jump check.][On the upper branch, $Z^2=rho_0 K_0$ and $1/rho_0-1/rho_1=d/Z^2$. The axial velocity drop is $d/Z$, so the pressure rise balances the change of momentum flux. In the gas the normal mass flux is $N/a(y)$. It remains constant across the front at fixed $y$. In the lower liquid the offset adds $Delta$ to the thermal energy density and subtracts the same constant from pressure. The sum entering the axial enthalpy flux therefore stays unchanged in this frame.]

#sec(4)[Motion at a prescribed laboratory Mach number]
Let $alpha,nu,k,V,W_0>0$, $0<xi<1$, $A=W_0 exp(-t)$ and $G=alpha t y$. For the upper layers use $b=0$ in liquid and $b=1$ in solid. Stream $i in {-1,+1}$ has
$ u_z=alpha(y^2/2+nu t)+b V+i A, quad u_y=0, quad
  F=mat(J_j,0,0;0,1,0;0,G,1), $
$ theta_i=(4-y+i)Theta_j, quad eta_b=nu-b k t, quad mu=rho_j eta_b, $
$ q_y/rho_j=eta_b alpha^2 y^3/3+(1-i xi) A^2 y+nu alpha b V+b k t alpha^2/3 . $
Only $q_y$ is nonzero. The resistance and exchange between streams are $rho_j/2$ and $rho_j xi A^2/(2 Theta_j)$. Along this tilt $W=b k G^2/2$. Elastic and viscous tractions add to $rho_j nu alpha y$. At $y=1$ the heat flux jump $rho_j nu alpha V$ pays for slip, with resistance $rho_j nu alpha/V$. Both stream entropy currents and their sum have nonnegative distributional divergence. Bulk dissipation is positive in the upper layers, entropy rises at the front, and temperatures match across the sliding contact for each stream.

#lead[Theorem 1.][Prescribe $M>=0$, $N>1$, signed curl $omega$, transverse velocities $(v_y,v_z)$, finitely many stations and $epsilon>0$. There is a translating weak solution of the above form with these gas readings at $y_*=-1/2$ exactly when
$ M=0 quad ==> quad v_y=v_z=0 . $
One can choose $a_*>0$ with $a=a_*$ at all the stations and at $y_*$, and $abs(a-a_*)<epsilon$ everywhere. The incoming and outgoing vorticity components along $z$ are $omega$ and $omega/m_g$ at the marked point.]

#proof[The incoming laboratory speed gives
$ (N a_*+v_x)^2+v_y^2+v_z^2=M^2 a_*^2 . $
For positive $M$ take $a_*$ large enough and solve for $v_x$. At zero take $v_x=-N a_*$. A narrow smooth perturbation of a constant realizes $a'(y_*)=-omega/N$ while missing the other stations. The shock ratios and the layer fluxes above give the jumps and volume equations of Table 1. Translating the graphs, sheets and currents preserves their weak balances.]

$N$ is always supersonic relative to the front. The imposed shear crosses a plane. More general vorticity jump laws treat unsteady curved shocks #link(<r2>)[\[2\]]. Here the curved surface is a material contact. The station readings hold along the moving front for every interior time and span coordinate. A prescribed laboratory Mach at this station leaves the field elsewhere determined by the profile.

#slot[Local verification.][The heat capacity in an upper stream is $c_v/(4-y+i)$. Its label is advected. The derivative of $q_y/rho_j$ is $eta_b alpha^2 y^2+(1-i xi) A^2$. This includes both shear loss and the stream's share of dissipated and exchanged heat. Since $partial_y theta_i=-Theta_j$, the displayed heat flux admits positive Fourier conductivity on the two open layers. At $y=0$ both shear traction and normal heat flux vanish. For $i=+1$ and $i=-1$ the slip heat is positive. Pairwise exchange cancels when the two thermal equations are summed.]

#sec(5)[Two halves of a moving arc]
Follow the material translation for $0<t<T<=nu/k$. In comoving coordinates take $abs(x)<1$, $-2-R<y<2$ and $a<z<b$ with $-R/2<=a<b<=R/2$. Here $a,b$ denote band endpoints. Let $E(a,b)$ be the outgoing net *bulk* energy including the difference of the two time slices and the flux relative to each moving wall. Both streams are included.

#lead[Theorem 2.][For every band,
$ E(a,b)=4 T Delta ((b-a)v_y+(r(b)-r(a))v_z) . $
The mass transfer is zero. The impulse components are the coefficients of the corresponding velocities. Some band detects nonzero work exactly when $(v_y,v_z)!=(0,0)$. The five thermal integrals on corresponding bands are invariant under the translation.]

#proof[The upward unnormalized spatial normal is $(0,1,-z/r(z))$. The curvature follows from $(h'/sqrt(1+h'^2))'=1/R$. The force per graph parameter area on one stream is this normal times $Delta$. Its power is
$ P(z)=Delta(v_y-z v_z/r(z))=(Delta(v_y z+v_z r(z)))'. $
The weak surface equations equate the bulk transfer with the integrated surface load. The axial length two and the two streams yield the factor four. The thermal current, heat sources and reversible work transform with the moving walls. Their change of variables has determinant one.]

Put $A=2 T sigma$ and $B=4 T sigma(1-sqrt(3)/2)$. Then $0<B<A$. With left and right halves denoted by $E_-$ and $E_+$,
$ E(-R/2,R/2)=2 A v_y, quad E_-=A v_y+B v_z, quad E_+=A v_y-B v_z . $

#slot[Sharp error bars.][Allow an independent absolute error at most $epsilon>=0$ on each energy sample. With $R,sigma,T$ known, the whole band divided by $2 A$ estimates $v_y$ within $epsilon/(2 A)$. The difference of the halves divided by $2 B$ estimates $v_z$ within $epsilon/B$. Each bound is optimal even if every subarc is available.]

#proof[The coefficient of $v_y$ on any band has magnitude at most $2 A$ and that of $v_z$ at most $B$. In each coordinate separately take the two opposite velocities at the claimed error radius and set the other components to zero. Both admit the identical all-zero record. Every estimator incurs at least the half-distance on one of them.]

#slot[Compact tests.][At any interior $z$ with $P(z)!=0$, a nonnegative test can detect that sign at the shock–arc crossing and also see all five heats and strictly positive entropy production. Concentrate a test near the crossing. A second test reaching the sliding seam can be added while preserving the sign by scaling the first.]

#slot[Sign convention.][The formula uses outgoing flux. For a compact test the pairing $integral C dot nabla_X phi$ is the negative of the tested divergence. Consequently the tested bulk energy pairing equals minus twice the single-sheet power pairing. The two signs provide a check on the graph orientation.]

#sec(6)[Four measurements for an unknown cylinder]
Suppose that the instrument follows the translation but reports only energy. Its lower wall is fixed in comoving coordinates at $-2-R_"max"$ for a known bound $R_"max">=R$. The wall stays below the arc, so the formula in Theorem 2 still holds. Use $(-h,0)$ and $(0,h)$ with known $0<h<=R/2$. Introduce gains and four unknowns
$ A=4 T Delta h, quad B=4 T Delta (R-r(h)), quad
  X=(A v_y,B v_z,A,B)^top . $
Apply an additional frame velocity $(0,t,t)$ for a sign $t=+1,-1$. A scalar observation on side $s=+1$ (left) or $-1$ (right) reads
$ Y_(s t)=X_1+s X_2+t X_3+s t X_4 . $
Order the rows as $(+,+),(+,-),(-,+),(-,-)$ and write $Y=H X$. The symmetric Hadamard matrix satisfies $H^2=4 I$.

#lead[Theorem 3.][Recover $X=H Y/4$ and then
$ R=h (A^2+B^2)/(2 A B), quad sigma=(A^2+B^2)/(8 T B), quad
  v_y=X_1/A, quad v_z=X_2/B . $
All four parameters are determined even at rest. Every axial translation gives the same measurements. On $2h<R<R_"max"$ and $Delta<p_0$, any transcript of fewer than four such half-chamber readings, even with arbitrary adaptive shifts, admits distinct parameters.]

#proof[The identity $h^2+(R-r(h))^2=2 R(R-r(h))$ proves the inverse. The strict constraints describe an open set of $X$ with $0<B<A$. In the other direction those inequalities select the smaller root of the circle relation, so the inverse realizes the stated gains. At a fixed transcript every query is a linear form in $X$. Fewer than four such forms have a common nonzero kernel direction. A sufficiently short step stays physical, and all answers on that branch remain unchanged.]

#slot[Noisy data.][Given $abs(delta Y_i)<=epsilon$, orthogonality gives $norm(delta X)_2<=epsilon$. Opposite perturbations of $X_1$ give the matching lower bound even for unrestricted frame shifts. This guarantee is for the four linear coordinates. Dividing by a small $B$ can severely amplify velocity errors.]

Set $(hat(A),hat(B))$ to the decoded gains. The gain projection satisfies $abs(delta A)+abs(delta B)<=epsilon$. Evaluate the inverse at $(hat(A),hat(B) plus.minus epsilon)$. If both pairs satisfy the strict constraints, they give the sharp joint lower and upper endpoints for radius and tension, respectively. Along either edge of the diamond the change in $B$ dominates the change in $A$ in both formulas. Perturbing $B$ alone attains both endpoints.

#slot[Exact speed test.][For both perturbed gain pairs above require $0<B<A$, $2h<R<R_"max"$ and $A<4 T p_0 h$. Also require $hat(A)+epsilon<4 T p_0 h$. Together these tests are necessary and sufficient for *every* point of the four-reading error box to have a physical inverse under the strict constraints. When they pass, write $(x,g)$ for either decoded numerator and its gain. A proposed speed $u$ is consistent precisely when]
$ abs(x-g u)<=epsilon max(1,abs(u)) . $
Indeed the numerator and its gain share a diamond of radius $epsilon$. For $abs(u)<=1$ alter only the numerator. For larger magnitudes alter only the gain. The box test ensures the corresponding parameters are admissible.

#sec(7)[Can energy alone audit mechanical balance?]
The previous readings were bulk transfers of known solutions. We now test a candidate field, which may violate conservation. Include all sheet currents in the mechanical residual. For one fixed compact test write $E,P,J$ for its energy, vector momentum and mass residuals. A trial translated by $w$ is tested with the transported function $phi(t,bold(x)-t w)$.

#lead[Theorem 4.][For a finite spatial graph partition with $C^1$ leaf fluxes and regular surface layers, the measured energy residual is
$ Y(w)=E+w dot P+abs(w)^2 J/2 . $
Mechanical balance holds exactly when $Y$ vanishes on all interior tests for five specified frames. Five is also the smallest worst-case number of frames for a universal exact audit on all space–time, even with adaptive choice and the entire test functional returned at each query.]

#proof[In the pairing with a transported test, translation of a scalar current cancels the time derivative of the shift. Momentum gains $w J$. The kinetic cross term in energy gains $w dot P$ and the quadratic term gains $abs(w)^2 J/2$. Sheet force is unchanged and sheet power gains force dotted with $w$. These transformations use the graph variation law and hold before imposing balance. They have inverse shift $-w$.]

#slot[Five frames suffice.][Use $w_0=0$ and $w_i=lambda s_i$ for $lambda>0$, where the four sign vectors are]
$ (1,1,1), quad (1,-1,-1), quad (-1,1,-1), quad (-1,-1,1) . $
Writing $Y_i=Y(w_i)$, direct summation gives
$ E=Y_0, quad P=(sum_(i=1)^4 Y_i s_i)/(4 lambda), quad
  J=(sum_(i=1)^4 Y_i-4 Y_0)/(6 lambda^2) . $

#slot[Why four fail.][Trace the queries on zero replies. A nonzero five-vector annihilates those evaluation rows. It is realizable as the difference of two normal fluxes of constant ideal gas states with $gamma=2$, positive pressure, density and forward speed. Across a fixed plane the residual is this vector times the integral of the test over that plane. Every queried energy functional is therefore zero. A nonnegative test of unit plane integral exposes the omitted defect. The two states solve their own bulk equations but the trial fails at the interface.]

The proof transforms one candidate field. Computing a new field in each frame also introduces discretization effects. Robertson et al. examine their dependence on the bulk velocity in Eulerian calculations #link(<r3>)[\[3\]].

#slot[Constructing the jump.][For mass flux $j>0$ and momentum flux $P$ pick normal speed $u$, pressure $P_x-j u$ and transverse velocity $P_"tan"/j$. The ideal gas energy condition is]
$ E=2 P_x u-3 j u^2/2+norm(P_"tan")^2/(2j) . $
Near $(E,P,j)=(4,(10,0,0),2)$ this has a root with positive speed and pressure. Multiply that background by a sufficiently large positive scalar. Adding the required finite jump then keeps both fluxes in the realizable cone. Reversing the two states handles either sign convention.

#sec(8)[Optimal frame geometry under bounded errors]
Fix a test, $lambda>0$ and five velocities with $abs(w_i)<=sqrt(3) lambda$. Each observed energy can err by $epsilon>0$. Require a single decoder to bound the absolute errors of energy and mass by $epsilon e$ and $epsilon j$, and the Euclidean momentum error by $epsilon p$, for every admissible candidate and test. The factors are nonnegative. No linearity or continuity of the decoder is assumed.

#lead[Theorem 5.][The simultaneous factors
$ (e,p,j)=(1,1/lambda,4/(3 lambda^2)) $
are possible exactly for the center and the vertices of a regular tetrahedron of circumradius $sqrt(3) lambda$, up to order and orientation. Energy and mass attain lower bounds valid for any finite frame count. The momentum bound is conditional on attaining the mass bound.]

#proof[Opposite residuals whose energy readings are bounded by one after division by $epsilon$ admit identical noisy data. Section 7 realizes both by gas states. The constant polynomial forces $e>=1$. If $delta<=min_i abs(w_i)^2$ and $delta<3 lambda^2$, use
$ -1 + 2 (abs(w)^2-delta)/(3 lambda^2-delta) . $
It forces $j>=4/(3 lambda^2-delta)$. Thus equality at $delta=0$ requires a frame at the origin. Finite error forces the square measurement matrix to be invertible, since a kernel vector could be scaled arbitrarily.

Denote the other four velocities by $U_i$. For the four rows of $H$ in Section 6, indexed here from zero, let $V_l=sum_i H_(l i) U_i$. Write $D_l$ for the momentum part of the exact inverse applied to zero at the center and row $l$ at the other frames. The inverse applied to an isolated unit center reading has momentum $-D_0$. Testing all signs there for $l=1,2,3$ gives
$ sum_l norm(D_l)^2+2 norm(D_0)^2<=3p^2 . $
Orthogonality and inversion on pure momentum give $sum_l norm(V_l)^2=4 sum_i norm(U_i)^2$ and $sum_l V_l dot D_l=12$. Completing the square yields
$ sum_l norm(V_l-4 lambda^2 D_l)^2+4(12 lambda^2-sum_i norm(U_i)^2)
  +32 lambda^4 norm(D_0)^2 <= 48 lambda^2(lambda^2 p^2-1). $
Thus $p>=1/lambda$. Equality forces each free speed to saturate the cap, $V_0=0$ and $V_l=4 lambda^2 D_l$. Subtracting inverse evaluations at two free frames and applying $H$ gives $U_i dot U_j=-lambda^2$ for $i!=j$. Conversely the inverse of Section 7 and orthogonality give all three bounds.]

The criterion differs from minimizing the norm of a linear interpolation projector on a ball, where regular simplices also arise #link(<r4>)[\[4\]].

#slot[Decoder in any orientation.][For the four free velocities use $P=(sum_i Y_i U_i)/(4 lambda^2)$ with the same energy and mass formulas as before. At $lambda=1$ the fixed-frame errors are at most $epsilon$, $epsilon$ and $4 epsilon/3$. Equal positive perturbations at all four vertices together with a negative center perturbation saturate the mass bound. Balanced signs at the vertices saturate the momentum bound. The individual worst cases need not coincide.]

#sec(9)[Five heats and three signed errors]
Return to Section 5. With thermal storage change $Delta U$, outward thermal flux $Phi_"out"$ across the moving sides and signed reversible work $C$, define five integrals $Q=(H,D,F,S,L)$ by their sources. The shock term $H$ uses mass throughput times the thermal gain above compression at upstream entropy to the downstream density. The adiabatic subtraction also appears in numerical shock detection #link(<r5>)[\[5\]]. Use the given caloric law here. Let $B=2(b-a)(rho_0+rho_1)$. Integration of Section 4 gives
$ D=B W_0^2(1-exp(-2T)), quad F=B nu T alpha^2/3, $
$ S=7 B alpha^2 (nu T-k T^2/2)/3, quad L=B nu T alpha V . $
These are drag, fluid viscosity, solid viscosity and slip. All five are strictly positive in each band. Storage is constant in these comoving chambers.

#lead[Theorem 6.][Let $q$ be a semidiscrete trajectory, $w$ exact backward Euler and $z$ a stopped solve. Require matched initial discrete states and final time $T$. For the internal energy functional $I$ set
$ X=I(q(T))-I(z_0)-Delta U, quad Y=I(w_n)-I(q(T)), quad
  Z=I(z_n)-I(w_n). $
Then $I(z_n)-I(z_0)+Phi_"out"-C=sum_i Q_i+X+Y+Z$. Under the checked trajectory conditions below, writing $D_0=X+Y+Z$,
$ abs(a'(X-D_0)+b' Y+c' Z)<= abs(a'-b') R_q+abs(b'-c') R_w . $]

#proof[Integrate the thermal rows and sum over streams. Drag survives while heat exchange cancels. The face laws give front and slip heat plus compression work. Thus $Delta U+Phi_"out"-C=sum_i Q_i$. Telescope the three differences. The checked path bounds $abs(X-D_0)<=R_q$ and $abs(Z)<=R_w$ give the signed inequality by eliminating $Y$.]

#slot[What is checked.][The formal finite-volume trial includes the three evolution laws and common time grid for both implicit paths. The enclosure checks the stopped history against a prescribed domain and local bounds on the dynamics. Membership of the comparison trajectories in that domain is also required. The bounds use the stopped path. The iteration term equals the residual work exactly when the additional drift from differing source and time-loss histories vanishes.]

The first error includes any model reduction. A vanishing iteration residual can coexist with a large discrepancy between the comparison system and the full three-dimensional flow.

#slot[Separate bounds.][Taking single-coordinate coefficients gives errors at most $R_q$, $R_q+R_w$ and $R_w$ about the estimates $(D_0,0,0)$. Assigning equal weights instead gives zero error for the sum. These statements use the common discrepancy $D_0$, so the two endpoint error bars must be propagated together. A separate uncertainty in the reversible work or the five measured heats must also enter any estimate that uses those inputs.]

#sec(10)[When five thermal readings suffice]
Set $u=W_0 sqrt(B)$ to match drag. A closed cell contains two unit masses with velocities $plus.minus x$, specific total energies $1+u^2/2$ and mutual resistance $1/2$. Thus $dot(x)=-x$, $x(0)=u$, with heat gain $u^2-x^2$. For $n>=1$ put $h=T/n$, $eta=h/(1+h)$ and
$ x_T=u exp(-T), quad w_n=u(1+h)^(-n), quad
  z_n=u ((1+eta h)/(1+h))^n . $
Each step retains a fraction $eta$ of the old velocity in a blend with the implicit solution. Since $Delta U=0$, the last three entries are
$ (X,Y,Z)=(D,x_T^2-w_n^2,w_n^2-z_n^2) . $
Thus $X>0$, $Y<0$ and $Z<0$. All three are known multiples of $D$ for fixed $T,n$. The scalar residual $(1+h)z_(j+1)-z_j$ is positive. The path check succeeds for
$ n >= 2 u T sqrt(2+2u^2) . $

#slot[Reading rule.][Replace $abs(x)<1$ by $abs(x)<l(y)$ for a positive $C^1$ half-width. The instrument returns net thermal current less reversible work for that chamber. The front remains covered. Integrating the other sources yields]
$ Y_l=H+D/2 integral_0^2 l thin d y+3 F integral_0^1 l y^2 thin d y+
  (3 S)/7 integral_1^2 l y^2 thin d y+l(1)L . $
Shortening the transverse band multiplies this row by the ratio of lengths.

#lead[Theorem 7.][Fix $Delta<p_0$ and $0<T<H_0$, where $H_0$ is the unit-weight horizon in Section 12. Keep the Mach and curl readings, jump data, upper thermodynamic parameters, viscosity parameter $nu$ and all band mechanical transfers fixed. Across the admissible alternatives of this experiment, exact recovery of the eight entries requires and admits five scalar views, or four if $u$ is given. This holds for every width budget $p>0$ and $n>=1$.]

#proof[The masks below and in Section 11 give explicit inverses. Conversely, the four non-front integrals determine $W_0,alpha,k,V$ locally. A profile perturbation below $y=-1$ then adjusts shock heat alone. Strict margins persist, so the attainable heat vectors contain a neighborhood. Holding $u$ fixes one coordinate. Fewer rows leave a kernel direction along the visited branch of any adaptive decision tree. Moving along it leaves the replies unchanged.]

#slot[A direct residual bound.][For any trial of the scalar mode starting at $u$ with $abs((1+h)z_(j+1)-z_j)<=h delta$, $0<=delta<=u$, define $r=delta(1-(1+h)^(-n))$. Summing the geometric response gives $abs(z_n-w_n)<=r$, hence $abs(Z)<=r(2 w_n+r)$. The trial $z_j=delta+(u-delta)(1+h)^(-j)$ attains the bound and stays in $[0,u]$. This uses only the formula for $w_n$.]

#slot[Four views with known $u$.][Let $r$ be the clamped cubic of Section 11 and $w=1+2/p$. Supplement widths one and $1+p$ by widths $1+p f$ with]
$ f=r(w(1-y^3))+j r(w(y^3-1)/7), quad j in {0,1} . $
Both masks vanish at $y=1$. The substitution $x=y^3$ gives equal normalized shear gains $1-1/(2w)$ on their active layers. Differences then isolate each shear heat.

#sec(11)[The width needed to attain the noise limit]
Allow any frame, a band no longer than the target, and $1<=l(1)<=1+p$. The exact lower bounds in Section 10 allow arbitrary positive widths elsewhere. For the uncalibrated noisy experiment impose $1<=l<=1+p$ everywhere. For a concrete five-view inverse set $l=1+p f$. Let $r(y)$ be $3y^2-2y^3$ on $[0,1]$ clamped to zero below and one above. Set $u=r(y)$, $v=r(y-1)$, $b(t)=4t(1-t)$ in this table only.

#tbl((1.65fr,1fr,1fr,1fr,.75fr),
 [Mask $f$],[$D$],[$F$],[$S$],[$L$],
 [$0$],[$0$],[$0$],[$0$],[$0$],
 [$1$],[$1$],[$1$],[$1$],[$1$],
 [$v$],[$1/4$],[$0$],[$22/35$],[$0$],
 [$1-u+b(v)$],[$71/140$],[$1/5$],[$74/147$],[$0$],
 [$b(u)+v$],[$71/140$],[$46/105$],[$22/35$],[$0$],
)
#caption[Table 3.][Each reading equals $sum_i Q_i$ plus $p$ times the displayed row applied to $(D,F,S,L)$. The bottom four rows are invertible. These particular smooth masks give an exact inverse. The optimal noise result below uses other masks.]

#lead[Theorem 8.][Let $c=(1/2)^(1/3)+(9/2)^(1/3)-2$. For all sufficiently small absolute reading errors $epsilon>0$, uniformly in $n>=1$, the optimal worst-case maximum error over eight entries is
$ epsilon max(1+2/p,2/(p c)) . $
A finite adaptive survey of budget $m$ attains it exactly iff $m>=5$ and $p>2/c-2$. With known amplitude, four views attain $(1+2/p)epsilon$ even when competitors have only the seam restriction.]

#proof[Exchanging shock against slip along $(1+2/p,0,0,0,-2/p)$ changes each reading by at most one. A unit drag change can be masked by changing both shear terms and recentering the shock. The remaining density on each unit layer is $(1-y^2/d^2)/2$, where $d$ bisects $y^2 thin d y$. Its total absolute integral over both layers is $c$, hence the bound $p c/2$ on response. Local realizability turns both directions into indistinguishable pairs.

Approaching the two median cuts with smooth masks attains the limiting inverse bounds with countably many views. Each continuous mask leaves strict slack on the drag direction. Any finite branch therefore admits a larger ambiguity. When the shock bound dominates strictly, five sufficiently close smooth views already attain it.]

The threshold lies between $2.49777$ and $2.49778$. The first integer increment is three, giving a fourfold cap and error $5 epsilon/3$.

#slot[Why a limit suffices.][Use constant widths one and $1+p$, two complementary selections of the parts on either side of each median, and one selection of the first layer. The three nonconstant masks vanish at the seam. In the limit the difference of the complementary measurements is $p c D$. Their inverse gives norms $(2+1/c)/p$ for the two shear rows and $4/p$ for slip, all below $2/(p c)$. Each shear contribution cancels by the median identity. The componentwise limit superior of the noisy readings remains within $epsilon$ of each exact limit. This construction makes no assumption that the errors converge.]

#sec(12)[Stiffness away from the observed motion]
The preceding thermal experiment uses a fixed solid law. We now change the material question. In the axial experiment the shock travels at $D_f=M-N$, the sound speed at the marked point is one, and there is no transverse translation. The walls are $abs(x-D_f t)<L$ in the laboratory, $-2-R<y<2$ and $abs(z)<R/2$. The inlet and the law will be specified by rational parameters in Section 14.

Let $C=F^top F$, $J=det F$ and $G=C_(y z)$. Define
$ C_* (J,G)=mat(J^2,0,0;0,1+G^2,G;0,G,1), quad
  W_w (F)=k/2 G^2+(w k)/2 norm(C-C_* (J,G))^2 . $
The squared norm sums all nine squared entries. For the tilt in Section 4 the mismatch vanishes, so both the value and the entire first derivative of $W_w$ are independent of $w$. Along $F+t e_y ⊗ e_x$ only two off-diagonal entries have nonzero first variation in the mismatch, each of magnitude one. The second derivative of the reinforcement is $2 w k$.

#slot[Time windows.][Put $j=(g-1)/(g+1)$, $K=P_0/rho_0$ and]
$ H_v=nu/k, quad H_0=min(H_v,j^2/(10 alpha),K/(10 k alpha)) . $
The unit-weight test covers $0<t<H_0$. At $H_v$ the solid viscosity is zero. The full-window test below concerns the open interval $0<t<H_v$.

#lead[Theorem 9.][For the weight $w_*$ and margin $m_*$ of Section 14, any $w>=w_*$ and $0<m<=m_*$ give the following estimate. For either stream and either upper solid trace at $1<=y<2$, extend along $F_s=F+s a ⊗ b$ and entropy $S+s z$. Write $U$ for the local caloric energy. Throughout the full window,
$ frac(d^2,d s^2) (W_w (F_s)+U(det(F_s)/rho_0,S+s z)) |_(s=0)
  >=m (norm(a)^2 norm(b)^2+z^2) . $
The bound holds for every caloric reconstruction in Section 13.]

#proof[Along a rank-one line the determinant is affine. At each trace $j<=J<=1$ and $abs(G)<=2 alpha H_v$. Bound the negative mixed elastic terms by the squared mismatch rate and positive volume term, then complete the square in entropy. Section 14 gives the rational constants. All admitted caloric laws agree locally at each trace, so the same derivatives apply to every reconstruction.]

The estimate is a local material test on reached states. Polyconvex evolution and measure-valued uniqueness involve additional hypotheses #link(<r6>)[\[6\]].

#slot[Two observations with different content.][A stress history samples the first derivative on the tilt family. Even the entire history leaves the coefficient $w$ undetermined. An independent transverse perturbation probes the second derivative, which changes linearly in $w$. Equality of two simulations on the actual deformation path can therefore coexist with different predictions for a subsequent small perturbation. The exact pair in Section 15 illustrates this distinction.]

#sec(13)[A sharp obstruction to separating shock heat]
Observe the entire elastic law, the caloric law on neighborhoods of both solid end states, and the branch and surface records for all admissible profiles and arcs at the fixed material and jump. At the solid shock retain only the sum of reversible work and irreversible heat. That sum is all that the thermal jump equation requires. This experiment lacks the separately supplied work used by Section 10.

Use specific volume $tau$ and reference entropy $s=c_v (log P-g log rho)$. Admit smooth caloric laws $U(tau,s)$ for $tau>0$ with $-U_tau>0$, $U_s>0$ and positive definite Hessian. Require agreement with the given stiffened law on neighborhoods of both end states. For a stream label $h=4-y+i$ evaluate the chart at $h$ times its local entropy. The unseen state combines downstream volume with upstream entropy. Define
$ q=Z(U(tau_1,s_1)-U(tau_1,s_0)), quad tau_j=1/rho_j , $
$ q_* = min(d^2/(2Z), Z Theta_1 (s_1-s_0)) . $

#lead[Theorem 10.][For the reinforced experiment the observationally indistinguishable solid heating rates are exactly $0<q<q_*$. Each such rate is realized by an admissible coupled solution with the same archive. On the full moving chamber, replacing $q$ by $q'$ adds $2 T R(q'-q)$ to shock heat, subtracts it from compression work and leaves the other four heats unchanged.]

#proof[Temperature positivity places the mixed energy below the downstream endpoint. Strict convexity places it above both supporting planes evaluated at the mixed state. The distances from downstream energy to these planes, multiplied by $Z$, are the two ceilings above. For sufficiency, prescribe an intermediate value and a supporting plane of negative volume slope and positive entropy slope lying strictly below both end values. Smooth convex interpolation preserving the two end neighborhoods realizes this extra datum. The coupled trace laws and Theorem 9 persist. The area factor follows from two streams, time $T$, transverse width $R$ and solid height one. The axial half-length cancels.]

#slot[Consequence.][The open attainable interval has a least uniform error $T R q_*$ for shock heat, work, or the sum of the five heats separately. Use the reading at $q=q_* / 2$. No reconstruction can improve its worst error because the same observations allow rates arbitrarily close to both endpoints. Work plus shock heat has zero ambiguity.]

The complete archive includes every material label at the two observed states. That is still local information about the caloric law. A specified global isentrope would determine the missing value.

#slot[Across multiple experiments.][With one common reconstruction, signed combinations of chamber readings depend on a single rate. If the exposure-weighted coefficients cancel, that combination is determined exactly. Taking a separate absolute error for each chamber before summing would discard the shared material information.]

#sec(14)[A material certificate with rational data]
For the axial experiment take rational parameters satisfying Sections 3–4, $L>0$, $0<T<=H_v$, $0<beta<1$ and $0<eta<1$. Here $beta$ selects $q=beta q_*$, and $eta$ limits inlet variation. The application uses
$ s=omega/N, quad x=y+1/2, quad K_a=(1+s^2)/(2 eta), quad
  a(y)=1-(s x)/(1+K_a^2 x^2) . $
The peak absolute deviation is $abs(s)/(2 K_a)<=eta/2$ by completing a square. The central slope is $-s$. Thus the gas realizes the requested $M>=0$, normal Mach $N>1$ and signed $omega$. The parameter check permits a nonpositive lower absolute pressure. Apply $sigma/R<1/gamma$ separately if required.

#slot[Constructive bound.][Use $j,K$ from Section 12. The following rational operations give the weight, a strain margin $m_F$ and mixed margin $m_*$.]
$ A=1/j^2, quad B=2 alpha H_v, quad C=max(A,2+B^2), quad
  G=min(1+B^4,1+A^2), $
$ D=max((A(1+B^2))/2,((3+k A/K)G+1+8B^2)/4), $
$ w_*=D/2+min(k,K)/(2 k), quad
  m_F=min(k,K)/(C (1+max(4,2+4 B^2))), $
$ m_* = min(m_F/(1+2 c_v^2 (g-1)^2 C), K/(2(g-1)c_v^2)) . $

#lead[Theorem 11.][The material report checks nine exact quantities and a Boolean. A successful check for legal data gives the full-window estimate for $(w_*,m_*)$ and for the printed upper weight and lower mixed margin, separately under decimal and binary64 rational interpretations. The selected weight is either one or $w_*$. A true time flag certifies strict positivity for nonzero tested directions during $0<t<T$.]

#proof[The rational formulas map into the real bounds by the order-preserving rational embedding. The guard checks both positive lower endpoints and both upper endpoints against each exact value. Theorem 9 is monotone in the two sufficient inequalities on weight and margin. Compare $T$ to the selected horizon exactly. For weight one use the shorter test of Section 12. Theorem 10 supplies a solid law realizing the chosen fraction for the designed weight.]

The nine quantities are $H_0,H_v$, selected horizon, selected weight, transverse stiffness, $w_*,m_F,m_*$ and $2 T R$. A false flag means the sufficient time test failed. Either choice reports the designed constants, but the full-window guarantee attaches to the specified reinforcement.

#slot[Endpoint convention.][For example, the stored upper decimal value of $H_v$ in Section 15 is $4/5$. Interpreting the same literal in binary64 gives $3602879701896397/4503599627370496$, slightly larger. The check compares each rational to the common exact value. The time flag uses the input rational, which matters at equality.]

#sec(15)[A reproducible application experiment]
The exported examples use the fifth arc preset, once for each material choice. Their common parameters are
$ (M,N,gamma,omega,eta)=(1/5,2,7/5,2,2/5), quad
  (rho_0,g,pi,c_v,q_0)=(2,3,2,1,0), $
$ (alpha,nu,k,V,W_0,xi)=(1/2,2/5,1/2,1/2,3/4,1/2), $
$ (R,sigma,L,T,beta)=(1,1/2,1,4/5,1/4) . $
The axial front speed is $-9/5$, the common pressure jump $5/2$ and the outgoing gas curl $3/4$. The pressure reserve below the arc is $5/7-1/2=3/14$. The interface has no transverse velocity. Its net capillary work is zero.

#tbl((1.55fr,1fr,1fr),
 [Checked quantity],[Unit weight],[Designed weight],
 [Selected weight and $2 w k$],[$1$],[$107/50$],
 [Selected horizon],[$1/20$],[$4/5$],
 [Time flag],[False],[True],
 [Design margins $m_F,m_*$],[$25/1112,25/36696$],[$25/1112,25/36696$],
 [Solid exposure],[$8/5$],[$8/5$],
)
#caption[Table 4.][The normalized $k=1/2$ makes weight and transverse stiffness numerically equal. Both reports pass the exact certificate checks. Only the right column passes the selected time test. The designed horizon is sixteen times the unit-weight sufficient horizon.]

#slot[Changing the unseen isentrope.][We evaluated the application a second time at $beta=3/4$ with the designed material. Values below are rounded numerical outputs. The extra run illustrates the dependence on a separately specified fraction.]

#tbl((1.4fr,1fr,1fr,1fr),
 [Quantity],[$beta=1/4$],[$beta=3/4$],[Change],
 [Shock heat],[4.023810],[4.109992],[+0.086181],
 [Compression work],[10.564979],[10.478797],[−0.086181],
 [Sum of five heats],[9.825012],[9.911193],[+0.086181],
 [Net thermal export],[20.389991],[20.389991],[0],
)
#caption[Table 5.][Independent rounding of columns can affect the last digit. Drag, liquid viscosity, solid viscosity and slip are approximately $4.013282$, $0.238389$, $0.834362$ and $0.715168$. The storage change is zero. The change equals the predicted half-width $T R q_*$ since $beta$ increases by one half.]

The two Lean examples certify the material outputs in Table 4 at $beta=1/4$. The interval evaluator produced Table 5. Its analytic integration code and the display pipeline lie outside the certificate.

#slot[Interpreting a failed flag.][On the unit-weight run the application reports one unmet check, the sufficient time condition. The design run passes all thirteen checks. Both reproduce their respective Lean files. The unit certificate explicitly records the failed time condition and verifies its logic.]

#sec(16)[Which combinations can be guaranteed?]
A weight applied to an entire heat budget can give a more accurate answer than the separate entries suggest. In the spirit of deterministic optimal recovery #link(<r7>)[\[7\]], fix coefficients and quote the least error valid for every member of the stated uncertainty set.

Write $C(q)$ for compression work and $Q(q)$ for the five heats of Section 13. Let $d$ be a signed work coefficient and $w$ a five-vector with shock entry $w_H$. The three error variables now range over
$ abs(X-D_0)<=R_q, quad abs(Z)<=R_w, quad X+Y+Z=D_0 $
for fixed $D_0$ and nonnegative radii. This is the enclosure from Section 9 considered as a set, independently of the caloric reconstruction. Define
$ f(q)=d C(q)+w dot Q(q), quad q_m=q_* / 2 . $

#lead[Theorem 12.][An estimate $y$ of $f(q)+a X+b Y+c Z$ has absolute error at most $epsilon$ over this product set exactly when
$ abs(f(q_m)+a D_0-y)+abs(w_H-d) T R q_* +
  abs(a-b) R_q + abs(b-c) R_w <= epsilon . $
In particular the center is computable from the midpoint allocation. One common coefficient on the three numerical errors eliminates both numerical radii.]

#proof[Eliminate $Y$ and write the difference from the center as
$ (w_H-d) 2 T R (q-q_m)+(a-b)(X-D_0)+(c-b)Z . $
The triangle inequality suffices. Aligned signs and rates tending to the open endpoints prove necessity. Actual solver histories may occupy a smaller set, so sharpness for this product need not imply sharpness for a particular solver.]

#slot[If elasticity is unknown too.][A separate experiment admits objective elastic laws agreeing to first order on the tilts and matching some $W_w$ locally at reached tilts, $w>=w_*$. Require arbitrarily small positive uniform tolerance on energy and first derivative around the baseline $W_(w_*)$, and exact answers to a terminating adaptive material survey. The extra shear data use $F+t e_y ⊗ e_x$ at prescribed amplitudes $t$ for every tilt.]

In this calibrated family the joint range is $0<q<q_*$ times $[2 k w_*,infinity)$ unless the nonzero shear amplitudes accumulate at zero. Then the stiffness interval collapses to its lower endpoint. A derivative is fixed by the accumulating exact data. Without accumulation, a localized smooth reinforcement can avoid the tested offsets and the finitely visited off-path points. A nonzero stiffness coefficient therefore precludes any finite uniform error in that case.

The adaptive survey can request energy and first derivative at arbitrary deformations, including local agreement off the mismatch-zero set. It cannot request an arbitrary second derivative directly. The half-line arises in a class allowing localized changes to the elastic law. Restricting the candidates to the global formula $W_w$ of Section 12 would instead allow a single suitable off-path energy value to determine $w$.

#sec(17)[Machine checks and application replay]
The roots are #box[#mono[ImpactCylinderRim]], #box[#mono[ImpactAppMaterialCertified]] and #box[#mono[ImpactAppMaterialLimited]]. From #mono[research/] use Python 3.10 or later, Lean 4.19.0 and the mathlib revision pinned in #mono[proofs/lakefile.toml]. With dependencies installed, run

#block(fill:tint,inset:9pt,width:100%)[
  #mono[python3 -B verify.py cylinder --list #linebreak()
  python3 -B verify.py cylinder #linebreak()
  python3 -B check_records.py #linebreak()
  python3 -B typeset.py cylinder]
]
The first command computes the import closure and fingerprint. The second recompiles, audits the axioms and replays the theorems in the kernel. The third checks stored receipts and declaration names. The fourth uses Typst 0.15.2. The recorded audit reused 716 local modules before full replay. Its source fingerprint begins #mono[40a6418eb711e82b].

#tbl((.74fr,1.34fr,2.6fr),
 [Theorem],[Module suffix],[Selected declaration],
 [1],[Flight],[#mono[all_mach]],
 [2],[Exchange, Optimal],[#mono[net_transfer, lateral_minimax]],
 [3],[Radius, Collision],[#mono[four_readings, realized_transcript]],
 [4],[Rows, Count],[#mono[frame_quadratic, frame_count]],
 [5],[Classification],[#mono[classification]],
 [6],[Eight, Receipt],[#mono[eight_in_band, certified_band]],
 [7–8],[Experiment, root],[#mono[band_experiment, fourfold_mach]],
 [9],[WindowRank],[#mono[mixed, stiffness]],
 [10],[WindowValidity],[#mono[exact_split]],
 [11],[AppMaterial],[#mono[certify]],
 [12],[AppMaterialRisk],[#mono[joint_risk]],
)
#caption[Table 6.][The first seven rows omit #mono[ImpactCylinderRim], the others #mono[Impact]. The file #mono[records/cylinder/claims.tsv] lists 901 named anchors in the 190 modules outside the WP 29 closure. Each label groups a statement and supporting lemmas.]

The receipt covers 716 local modules, 5,183 named source theorems and 8,791 kernel theorem declarations including generated ones. The audit and replay agree. The reported axioms are #mono[propext], #mono[Quot.sound] and #mono[Classical.choice]. The application tests in #mono[kasumi-cae/tests/test_arc_material.py] regenerate both examples byte for byte. Their legal-input and report checks use kernel evaluation.

The certificate treats both decimal and binary endpoints as supplied rationals. The conversion and the program producing those inputs remain separate verification tasks. Proof-producing arithmetic tools #link(<r8>)[\[8\]] and mechanized verification down to a wave solver program #link(<r9>)[\[9\]] illustrate the additional scope involved.

#slot[Application replay.][From #mono[kasumi-cae/] with its dependencies installed, run]
#block(fill:tint,inset:9pt,width:100%)[
  #text(font:"DejaVu Sans Mono", size:8pt)[python3 -B -W error -m unittest tests.test_arc_material tests.test_arc_core tests.test_arc]
]
The 19 tests include exact source regeneration, interval checks, independent quadrature of fluxes and rejection of modified reports.

#sec(18)[Interpretation and limits]
The experiment gives three practical checks. First, sum bulk and sheet energy when testing conservation. If only the bulk transfer is available, compare opposite halves of the arc before interpreting a vanishing integral. Second, include the rest frame in an energy-only audit if mass sensitivity matters. Third, establish how the compression work was obtained before quoting separate shock and numerical heating.

#slot[Connection to the application.][The arc preset evaluates a prescribed axial solution. Its fields illustrate the stationary transverse contact in Section 15. The moving transverse chambers and the five-frame inverse are mathematical experiments. The material certificate covers neither the displayed grid nor an arbitrary run of a numerical shock solver.]

#slot[Open problem.][The front is planar. Vorticity is supplied by transverse shear, and the material graph moves by translation. In each upper layer the two streams exchange heat and momentum. The interfaces transmit compatible tractions. Existence and uniqueness for arbitrary initial data remain open here, as do free-boundary evolution under a localized vortex impact, changes of topology, fracture and convergence of a three-dimensional discretization. The estimates concern thermal allocations, mechanical test residuals and local material curvature. They give no general field-error norm.]

#slot[Relation to earlier work.][The ingredients each have precedents, including surface balance #link(<r1>)[\[1\]], shock dissipation #link(<r5>)[\[5\]] and recovery with bounded errors #link(<r7>)[\[7\]]. The specific claim proposed for review is the conjunction of realizability, converse bounds and observer-dependent measurements for the graph and material classes specified here. The energy audit goes beyond the cylinder because even its lower bound admits a realization with two constant gas states. The thermal inverse depends on the special geometry and calibrated comparison mode.]

== References
#{
  set text(size:10.6pt)
  set par(leading:5pt,spacing:6pt)
  [
#ref(1)[D. Bothe (2020). #link("https://arxiv.org/abs/2010.05989")[Sharp-interface continuum thermodynamics of multicomponent fluid systems with interfacial mass].] <r1>
#ref(2)[N. K.-R. Kevlahan (1997). #link("https://doi.org/10.1017/S0022112097005752")[The vorticity jump across a shock in a non-uniform flow]. Journal of Fluid Mechanics 341, 371–384.] <r2>
#ref(3)[B. E. Robertson et al. (2009). #link("https://arxiv.org/abs/0909.0513")[Computational Eulerian hydrodynamics and Galilean invariance].] <r3>
#ref(4)[M. Nevskii (2023). #link("https://arxiv.org/abs/2305.00687")[The minimum norm of a projector under linear interpolation on a Euclidean ball].] <r4>
#ref(5)[K. Schaal and V. Springel (2014). #link("https://arxiv.org/abs/1407.4117")[Shock finding on a moving-mesh: I. Shock statistics in non-radiative cosmological simulations].] <r5>
#ref(6)[C. Christoforou, M. Galanopoulou and A. E. Tzavaras (2018). #link("https://arxiv.org/abs/1808.08382")[Measure-valued solutions for the equations of polyconvex adiabatic thermoelasticity].] <r6>
#ref(7)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery: Dealing with observation errors].] <r7>
#ref(8)[M. Daumas and G. Melquiond (2007). #link("https://arxiv.org/abs/cs/0701186")[Certification of bounds on expressions involving rounded operators].] <r8>
#ref(9)[S. Boldo et al. (2012). #link("https://arxiv.org/abs/1212.6641")[Trusting computations: A mechanized proof from partial differential equations to actual program].] <r9>
  ]
}
#mini[Preprint for review. The comparison with prior work is selective. Priority remains unverified. AI assistance was used in research, formalization, implementation and writing. The Lean statements specify the exact hypotheses.]
