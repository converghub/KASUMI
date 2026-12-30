#import "style.typ": *
#show: paper.with(
  id: "WP 34",
  title: "Which heat integrals can coexist in a three-phase shock?",
  short: "Exact ranges with prescribed transverse profiles",
  date: "30 December 2026",
)
#set text(size:12.1pt)
#set par(leading:8.45pt,spacing:11.25pt)
#show math.equation: set text(size:11.7pt)
#show math.equation.where(block:true): set block(above:7.6pt,below:7.6pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5.4pt,y:5.2pt),..body))
#let sec = linebreak-section
#let seg(a,b,col:rule,w:.65pt)=place(top+left,line(start:a,end:b,stroke:w+col))
#let tag(x,y,body,col:ink)=place(top+left,dx:x,dy:y,text(size:9.5pt,fill:col,body))
#let bar(x,y,w,h,col)=place(top+left,dx:x,dy:y,rect(width:w,height:h,fill:col))
#let dotat(x,y,col:teal,fill:white,r:2.8pt)=place(top+left,dx:x - r,dy:y - r,circle(radius:r,stroke:1.05pt+col,fill:fill))
#let ice = rgb("#d9eeea")
#let clay = rgb("#f6e4d9")

#label[Abstract] \
We characterize the exact image of five heat integrals for a translating shock, a curved liquid–gas contact and two sheared upper layers, one of them a deforming solid. We also identify every possible contribution of the two upper layers to the shock heat. Exact local profile data on an arbitrary set determine a lower threshold through its closure. A second, independent constraint comes from the time available for solid deformation. We derive its sharp form for a specified stability test and eliminate it when the material pressure offset can increase. Lean verifies necessity and sufficiency by connecting the inequalities to explicit weak solutions. The incident laboratory Mach number and one signed vorticity component can be prescribed independently at a marked station.

= 1#h(.65em)A hidden split
Two flows can agree throughout the gas, have the same upstream Mach numbers, vorticity and five heat totals, yet allocate different amounts of shock heat to the upper liquid and solid. Section 14 constructs this pair.

#block(width:100%,height:90pt)[
  #tag(61pt,0pt,head[Gas and lower liquid])
  #tag(280pt,0pt,head[Upper liquid and solid])
  #for (i,q) in (3,4).enumerate() {
    let y = 19pt + 28pt*i
    tag(2pt,y + 4pt,[Run #str(i+1)])
    bar(60pt,y,73pt*q,22pt,ice)
    bar(60pt+73pt*q,y,73pt*(5-q),22pt,clay)
    tag(63pt+36.5pt*q - 5pt,y + 4pt,[#str(q)],col:teal)
    tag(63pt+36.5pt*(q+5) - 5pt,y + 4pt,[#str(5-q)],col:rust)
    seg((60pt+73pt*q,y),(60pt+73pt*q,y+22pt),col:grey)
  }
  #tag(59pt,74pt,[$0$])
  #tag(419pt,74pt,[$5$])
]
#caption[Figure 1.][Shock heat per chamber. Both bars have length five. Both runs have the same drag and slip losses, the same liquid viscous loss and the same solid viscous loss.]

#lead[Question.][Given a vector of five numbers and exact samples of a common profile in the lower layers, when do actual fields realize the vector? Which shares of the shock heat can they realize at the same time?]

The explicit fields give test cases for multimaterial computation #link(<r1>)[\[1\]]. In the spirit of code verification by manufactured solutions #link(<r2>)[\[2\]], one can prescribe target outputs before running a code. Here all volume and surface sources have specified physical forms. We work in nondimensional variables.

#slot[Why the split matters.][A code can reproduce a measured heat total while assigning the wrong fraction to one layer. Before interpreting that discrepancy as a numerical artifact, one needs to know the range compatible with the data. The answer depends on which material properties are calibrated and on where the incident profile was sampled. Every admissible point here has a weak solution as a witness.]

#sec(2)[The joint range]
Write $x=(H,D,F,S,L)$ for integrated shock, drag, liquid viscous, solid viscous and interfacial slip heating. Use a cylinder of radius $R>0$ with tension $sigma>0$ per stream and a transverse band $-R/2<=a<b<=R/2$. The time $T$ is positive. Set
$ I=(-2-R,0], quad E=2T(b-a), quad y_*=-1/2 . $
An incident profile $f:RR arrow (0,infinity)$ is $C^2$. At every $y$ in an arbitrary set $A subset.eq RR$ containing $y_*$, prescribe its *germ*. Each positive $C^2$ candidate profile must coincide with $f$ in some neighborhood of $y$ that may depend on the candidate and on $y$. Let $C=overline(A)$ and let $mu_I$ be Lebesgue measure restricted to $I$. For gas exponent $gamma>1$ and incoming relative normal Mach number $N>1$, define
$ p_0=1/gamma, quad d=(2(N^2-1))/(gamma+1), quad p_1=p_0+d, quad
 m=((gamma+1)N^2)/((gamma-1)N^2+2), $
$ c=N(p_1-p_0 m^gamma)/(m(gamma-1)), quad H_A = E c integral_C f dif mu_I . $
Assume $sigma/R<p_0$ and the marked-station calibration of Section 4. In both upper layers prescribe a common stiffened gas law with fixed exponent, reference heat capacity and energy origin. Its pressure offset can increase above a given nonnegative baseline. Density and driving parameters may vary. Fix the exchange fraction $0<xi<1$.

#lead[Theorem 1.][For the weak solutions specified in Sections 3–6, a vector $x$ and an integrated upper-layer shock contribution $w$ are jointly realizable if and only if
$ D>0, quad F>0, quad 7F <= 2S, quad S<7F, quad L>0, $
$ w>0, quad cases(H=H_A + w & "if " mu_I (C^c)=0, H>H_A + w & "if " mu_I (C^c)>0.) $
Projecting away $w$ leaves precisely the first line and $H>H_A$.]

In particular, every finite set of profile germs allows *all* splits $0<w<H$. A countable dense set in $I$ fixes $w$ once $H$ is known. Sections 7–12 prove the claim. Section 13 deals with the order in which one may choose profiles, frames and targets.

#slot[Fixed materials.][With a fixed upper law and variable density, add one inequality $7F-S<=cal(C)$, with the exact constant in Section 12. Fixing the density as well determines $w$. Sections 10–11 give additional tests when shear or viscosity is prescribed.]

#slot[Order of choice.][Fix the gas parameters, frame, band, time, sample set, template and exchange fraction before asking about $x$ and $w$. Each admissible target can require its own upper density, pressure offset, shear, viscosity, stiffness, drift, slip speed and extension of the incident profile. There is no single initial state asserted to produce all targets.]

#sec(3)[What it means to realize the numbers]
The flow has two interpenetrating streams in each layer. In the lower two layers the streams coincide. On the space–time domain, regions meet along graphs $ell=X_k-h(hat(X)_k)=0$, where $hat(X)_k$ omits one spatial coordinate. Currents have $C^1$ extensions from each region. The weak equation for a current $J$, a volume source $s$ and face loads $b_ell$ is
$ integral J dot nabla_X phi dif X + integral s phi dif X +
  sum_ell integral b_ell phi dif hat(X)_k = 0 . $
Here $X=(t,x,y,z)$, the integral on each exposed face uses graph coordinates, and $phi$ is $C^1$ with compact support in the open domain. Its support may intersect the junctions. Piecewise integration gives $b_ell=dif ell dot [J]$ with the unnormalized co-normal and jump taken positive side minus negative side.

Write $m_b=rho(1,u)$, $U=e m_b+(0,q)$, $C_l=(0,rho bold(F)_(dot l))$ and let $W_e$ be the specific elastic energy. With strain rate $D_u="sym" nabla u$, the stress and shear loss are
$ tau=-p bold(I)+rho (partial_(bold(F)) W_e) bold(F)^top+2 eta D_u, quad
  Phi=2 eta norm(D_u)^2 . $
We use zero bulk viscosity. Define $L_K u_i=sum_j K_(i j)(u_i-u_j)$ for a symmetric, nonnegative resistance matrix $K$. With heat exchange matrix $Y$ of the same kind, suppress stream subscripts in $f_b=L_K u$ and $s_b=-L_K abs(u)^2/2-L_Y theta$.

#tbl((.98fr,2.08fr,1.43fr),
 [Row],[Current],[Volume source],
 [Mass],[$m_b$],[$0$],
 [Impulse],[$m_b u_j-(0,tau_(j dot))$],[$-(f_b)_j$],
 [Total energy],[$U+m_b (W_e+abs(u)^2/2)-(0,tau^top u)$],[$s_b$],
 [Columns],[$C_l$],[$0$],
 [Deformation],[$m_b bold(F)_(j l)-u_j C_l$],[$0$],
 [Thermal],[$U$],[$-p "div" u+Phi+s_b+f_b dot u$],
)
#caption[Table 1.][Eighteen scalar equations per stream. The three column and nine deformation currents are set to zero in fluids. Here $bold(F)$ denotes the deformation gradient, distinct from the heat $F$.]

On a material face, mass transfer is zero. With co-normal column flux $c_l$, the solid columns and their transport terminate with sources $[c_l]$ and $-[u_j c_l]$. At a solid shock with common mass flux $j_m != 0$ both sources vanish, $[c_l]=0$ and $j_m [bold(F)_(dot l)]=c_l [u]$. Sheet force and power enter the momentum and total energy equations. Reversible work, shock heat and slip enter the thermal jump. The isotropic sheet carries energy and no mass. Interfacial mass requires further balance laws #link(<r3>)[\[3\]].

#slot[Control volumes.][For every boost, every subband and every end time in $(0,T]$, each row also holds on the corresponding moving chamber. The change in storage and outward flux relative to the walls sum to the volume and face inputs. Streamwise tests can expose defects that would cancel in a sum.]

#sec(4)[Geometry, gas and frame]
Use comoving coordinates $bold(x)=bold(x)_"lab"-t v$. Add the constant $v$ to all velocities to obtain laboratory values. The front is the plane $x=0$. In the strip $abs(z)<R/2$ define
$ r_c (z)=sqrt(R^2-z^2), quad h(z)=-1-r_c (z), quad Delta=sigma/R . $
The chamber in these coordinates is $0<t<T$, $abs(x)<1$, $-2-R<y<2$, $a<z<b$. The shock intersects all four layers.

#tbl((1.04fr,1fr,2.1fr),
 [Interval],[Material],[Data entering the heat map],
 [$y<h(z)$],[Lower liquid],[Pressure offset $Delta$, profile $g$],
 [$h(z)<y<0$],[Gas],[Same positive $C^2$ profile $g$],
 [$0<y<1$],[Upper liquid],[Compression, shear and drag],
 [$1<y<2$],[Solid],[Compression, shear, elasticity and drag],
)
#caption[Table 2.][The sliding plane at $y=1$ produces the fifth heat. Axial flow is tangential to the cylindrical surface. The layer boundaries translate with the chamber.]

On side $j=0$ ($x<0$) and $j=1$ ($x>0$), respectively, the inviscid gas has
$ rho=m^j/g(y)^2, quad u=(N g(y)/m^j,0,0), quad
  p=p_j, quad e=theta=p_j/((gamma-1)rho), quad q=0 . $
In the lower liquid use $p_j-Delta$ and add $Delta/rho$ to $e$. The lower liquid is also inviscid. Its pressure shift preserves the momentum jump, effective pressure and enthalpy. The cylinder supports the pressure difference by its curvature. Positivity throughout requires $Delta < p_0$. In a band the total bulk energy transfer, including both streams and end times, is
$ 4T Delta ((b-a)v_y+(r_c (b)-r_c (a))v_z) . $
This quantity is capillary work. It cancels against the sheet balance. Indeed the load per unit graph area in the parameters, per stream, is $Delta(0,1,-z/r_c (z))$. Dotting with $v$ gives the derivative of $Delta(v_y z+v_z r_c (z))$. Integrate in $z$, multiply by axial length two and by the two streams, then integrate in time. The coefficients of $v$ also give the bulk impulse transfer. Net mass transfer vanishes.

== Calibration at one station
Let $u_*=f(y_*)$, $g=f$ near $y_*$. The incoming laboratory Mach number $M>=0$ and signed vorticity $omega$ along $z$ satisfy
$ (N u_*+v_x)^2+v_y^2+v_z^2=M^2 u_*^2, quad f'(y_*)=-omega/N . $
The outgoing curl is $omega/m$. The incident normal Mach number relative to the front stays $N>1$. This shear crosses a planar shock. Ribner studied weak shear disturbances and sound #link(<r4>)[\[4\]]. A localized vortex interacting with a shock can produce a more intricate acoustic field #link(<r5>)[\[5\]].

#sec(5)[A liquid and a solid in sliding contact]
In the upper layers take a stiffened gas law with exponent $lambda>1$, pressure offset $pi_0>=0$, heat capacity parameter $c_v>0$ and energy origin $q_0$. For $P=p+pi_0$ set
$ e=((P/(lambda-1)+pi_0)/rho)+q_0, quad Theta=P/((lambda-1)rho c_v) . $
For now the layers may have different laws. They share the upstream density $rho_0$, pressure $p_0$, specific energy, reference temperature $Theta_0$ and secant
$ K_0=lambda (p_0+pi_0)+(lambda+1)d/2 . $
These conditions hold for two identical laws. Set $Z=sqrt(rho_0 K_0)$, $r=K_0/(K_0-d)$, $rho_j=rho_0 r^j$ and $J_j=r^(-j)$. Both layers have pressure $p_j$ and axial speed $Z/rho_j$. The jump decreases speed by $d/Z$. The mass, longitudinal momentum and energy jumps then match across the plane.

== Driving parameters
Let $l=0$ in upper liquid and $l=1$ in solid. For stream sign $i in {-1,1}$ choose $alpha,nu,k,V,W>0$, $0<xi<1$. Put $A_t=W exp(-t)$, $G=alpha t y$ and $nu_l=nu-l k t$. The remaining fields are
$ u_y=0, quad u_z=alpha (y^2/2+nu t)+l V+i A_t, quad
  bold(F)=mat(J_j,0,0; 0,1,0; 0,G,1), $
$ eta=rho_j nu_l, quad theta_i=(4-y+i)Theta_j, quad q=(0,rho_j Q_i,0), $
$ Q_i=nu_l alpha^2 y^3/3+(1-i xi) A_t^2 y+nu alpha l V+l k t alpha^2/3 . $
The advected label $4-y+i$ divides the reference heat capacity $c_v$. Both coefficient matrices have zero diagonal entries. For the other entries we set
$ K_(i,-i)=rho_j/2, quad Y_(i,-i)=(rho_j xi A_t^2)/(2 Theta_j) . $

#slot[Shear balance.][On these tilts the stored energy is $l k G^2/2$. The elastic and viscous tractions add to $rho_j nu alpha y$. Their $y$ derivative drives the common acceleration while drag drives the opposed terms $i A_t$. The heat flux derivative is $partial_y Q_i=nu_l alpha^2 y^2+(1-i xi)A_t^2$. Only the solid stores elastic energy. The identity $rho_j det bold(F)=rho_0$ holds on both sides.]

#slot[Contact balance.][At $y=0$ shear traction and normal heat flux vanish. At $y=1$ the slip speed $V$ and friction coefficient $rho_j nu alpha/V$ give the heat flux jump $rho_j nu alpha V$ per stream. The contact law prescribes this jump. It allows through-flow of heat even at equal temperatures.]

#slot[Constitutive choices.][The temperature slope is $-Theta_j$ and $Q_i>0$ in the interiors. This realizes positive layer conductivity $rho_j Q_i/Theta_j$ for the smooth branches. A finite contact conductance times the temperature jump alone could not sustain the positive left heat flux when temperatures coincide. Matching these fields requires a contact model compatible with this load.]

#sec(6)[The stability and entropy requirements]
#slot[Elastic law.][Let $C_F=bold(F)^top bold(F)$, $zeta=(C_F)_(y z)$ and $J_c=det bold(F)$. The solid uses]
$ W_e = k/2 (zeta^2 + norm(C_F-B(J_c,zeta))^2), quad
 B(J_c,zeta)=mat(J_c^2,0,0;0,1+zeta^2,zeta;0,zeta,1) . $
Here $norm(dot)$ is the Frobenius norm. The mismatch vanishes along the realized tilts. Its quadratic penalty changes the tangent stiffness while keeping the elastic work and stress on the path.

Write $lambda_s$ for the solid exponent, $P_(0s)$ for its effective upstream pressure, and put
$ J=(lambda_s-1)/(lambda_s+1), quad Q=P_(0s)/rho_0 . $
Use the following certificate for an observation through time $T$.

#lead[Stability window.][The drive must satisfy all three inequalities
$ T k<=nu, quad 10 T alpha <= J^2, quad 10 T k alpha <= Q . $
Equivalently the endpoint $T$ is at most the minimum of the three corresponding time bounds.]

On $0<t<T$ the solid viscosity is positive. In this open time interval both solid traces have positive second variation of stored plus thermal energy along $bold(F)+s a' ⊗ b'$ and entropy $s_0+s delta$, at $s=0$, whenever the rank-one direction or $delta$ is nonzero. The thermal energy uses specific volume $(det bold(F))/rho_0$ and the local advected label. The inequalities certify this property. We impose them in the definition of a realization, so the range we derive is exact for that test. A sharp criterion for arbitrary stored energies would require a further argument. Relative entropy and uniqueness questions in polyconvex thermoelasticity have a different scope #link(<r6>)[\[6\]].

== Entropy at the slip face
For the fixed-law results assume $lambda_s<=lambda_l$, where $lambda_l$ denotes the upper liquid exponent. Under the matched upstream data this ensures $Theta_(j s)<=Theta_(j l)$. With $B_i=nu alpha^2/3+(1-i xi)A_t^2$ the entropy flux jump at slip, divided by density, is
$ 1/(3+i) ((B_i+nu alpha V)/Theta_(j s)-B_i/Theta_(j l))>0 . $
Indeed $Theta_(1b)/Theta_0=(1+d/P_(0b))/r$ for either material $b$. At fixed secant, $P_(0b)=(K_0-d/2)/lambda_b-d/2$ decreases with exponent. The indicated ordering follows. The upper entropy current is $m_b s_i+(0,q/theta_i)$ with
$ s_i=c_v (log P-lambda log rho)/(4-y+i) . $
The fronts are compressive, bulk entropy production is nonnegative, and the lower contacts are insulating. The componentwise and summed entropy inequalities hold in the weak sense. At $T k=nu$ the solid viscosity reaches zero at the endpoint only.

#sec(7)[From the weak equations to five scalars]
Let $Delta U$ denote thermal storage change and $Phi_"out"$ the outward thermal flux through the moving chamber sides. Let $C_p$ include the bulk term $-p "div" u$ and the reversible part of the front transfer. The thermal rows and contact conditions give
$ Delta U+Phi_"out"-C_p=H+D+F+S+L . $
Define the integrated mass factor $B=2(b-a)(rho_0+rho_1)$ and $beta=1-exp(-2T)$. On either upper layer with exponent $lambda$ and upstream effective pressure $P_0$ define the irreversible shock flux
$ ell(lambda) = (Z/rho_0) ((P_0+d)-P_0 r^lambda)/(r(lambda-1))>0, quad
 Lambda=ell(lambda_l)+ell(lambda_s) . $
The expression multiplies the normal mass flux by specific thermal excess above isentropic compression to the downstream density. This convention also occurs in thermalization studies #link(<r7>)[\[7\]]. The notation $ell(lambda)$ holds the matched shock parameters fixed, so $P_0$ follows from the secant.

#lead[Proposition 2.][For the candidate profile $g$ of Section 4, the five integrals and the upper contribution are
$ H=E(c integral_I g(y) dif y+Lambda), quad w=E Lambda, $
$ D=B beta W^2, quad F=B nu T alpha^2/3, $
$ S=7 B(nu T-k T^2/2)alpha^2/3, quad L=B nu T alpha V . $
The same expressions hold in every Galilean frame with the chamber transported along with the solution.]

#proof[The lower shock has normal mass flux $N/g(y)$. Its specific thermal excess is
$ ((p_1-p_0 m^gamma)g(y)^2)/(m(gamma-1)) . $
Below the arc the pressure shift changes the reversible term by exactly the change in thermal jump. Both sides thus contribute $c g(y)$ per stream. Together they fill $I$ at every span location. Each upper layer contributes its own constant flux over unit height.

For drag, the pair gives $2 rho_j A_t^2$ per unit volume. Integrating over the two upper layers and both axial sides gives the stated $D$. Heat exchange cancels. The shear losses have weights $y^2$ with integrals $1/3$ and $7/3$ across the layers. The slip heat follows by integrating its jump at $y=1$. A Galilean shift adds the wall velocity to the transport velocity and preserves every relative normal flux in the thermal balance.]

In particular the arc position affects capillary work even though partitioning $I$ between the two lower layers leaves the shock integral unchanged.

#sec(8)[Preserving arbitrary profile germs]
The transverse integral is a constrained moment of a positive function. Interior moment representations with regular densities have been studied for finite-dimensional moment spaces #link(<r8>)[\[8\]]. Here the constraint fixes entire local functions on a prescribed set, and we need a single scalar moment.

#lead[Theorem 3.][Let $mu$ be a Borel measure on $RR$, and let $f>0$ be a $C^2$, $mu$-integrable function. For any set $A$ put $C=overline(A)$, $m_C=integral_C f dif mu$. The exact integrals of positive $C^2$, $mu$-integrable $g$ preserving the germs of $f$ on $A$ form
$ cases({m_C} & "if " mu(C^c)=0, (m_C,infinity) & "if " mu(C^c)>0.) $
Even prescribing the germs on all of $C$ gives this same image.]

#proof[Continuity forces equality of values on $C$. Strict positivity forces a positive integral on the complement if it has positive measure. If the complement has zero measure, $f$ itself attains the unique value.

Otherwise choose a smooth nonnegative $b$ whose positive set is $C^c$, using the smooth support construction #link(<r9>)[\[9\]]. Choose a smooth transition $chi$ with $0<=chi<=1$, zero on $(-infinity,0]$ and one on $[1,infinity)$. Put
$ m_n (y)=chi(n b(y)-1), quad A_0=integral f dif mu, quad
  R_n=integral f m_n dif mu . $
Every $m_n$ vanishes in a neighborhood of each point of $C$. For each $y$ outside $C$, $m_n (y)$ is eventually one. Dominated convergence gives $R_n arrow A_0-m_C>0$.

Fix the desired integral $q>m_C$. Choose a finite $n$ with $R_n>max(0,A_0-q)$ and take
$ t=(q-A_0)/R_n, quad g(y)=f(y)(1+t m_n (y)) . $
Then $t> -1$, so $g>0$. Integrability follows from $g<=(1+abs(t))f$. Smoothness, exact local agreement on $C$ and $integral g dif mu=q$ follow from the formula.]

#slot[Why local agreement matters.][A sequence of admissible functions approaching a target would leave attainment unresolved. The limiting integral above only selects a mask. One scalar multiplication then reaches the target exactly while preserving every prescribed neighborhood germ. No common lower bound on the radii of the neighborhoods is required.]

#slot[An explicit mask.][With one station at zero, Lebesgue measure on $[-1,1]$ and $f=1$, define $g=1+64 max(0,y-1/2)^3$. This is positive and $C^2$ on the real line and equals one near the station. Its integral is $2+16 dot 2^(-4)=3$. Small target integrals instead require a narrow region of agreement and a reduction of $f$ outside that region.]

#sec(9)[What a sampling set identifies]
Apply Theorem 3 with $mu=mu_I$. For fixed $w$, Proposition 2 translates its lower endpoint to $H_A+w$. When the complement has positive measure, approaching the endpoint can make the unobserved part arbitrarily small. Reaching it would force the profile to vanish almost everywhere there. If $C$ fills the strip up to a null set, the endpoint is the only value. This proves the shock part of the joint range.

#{
  let rail(y)={
    seg((140pt,y),(427pt,y),col:rule,w:1pt)
    for x in (140pt,427pt){seg((x,y - 4pt),(x,y+4pt),col:rule)}
  }
  block(width:100%,height:117pt)[
    #tag(140pt,0pt,[$-2-R$])
    #tag(422pt,0pt,[$0$])
    #tag(2pt,20pt,[Finite])
    #rail(25pt)
    #for i in (0,27,71,170,200,254,280){
      dotat((140+i)*1pt,25pt,fill:teal,r:2.1pt)
    }
    #tag(2pt,47pt,[Partial coverage])
    #rail(52pt)
    #bar(168pt,48pt,32pt,8pt,teal)
    #bar(252pt,48pt,69pt,8pt,teal)
    #bar(356pt,48pt,71pt,8pt,teal)
    #tag(2pt,74pt,[Dense in the strip])
    #rail(79pt)
    #bar(140pt,75pt,287pt,8pt,teal)
    #tag(142pt,97pt,[Teal indicates the closure of sampled heights.],col:grey)
  ]
}
#caption[Figure 2.][The threshold uses the integral of $f$ over the teal set. Finite samples have zero weight. A countable dense sample can itself have measure zero and yet determine the integral exactly.]

#lead[Corollary 4.][For a feasible $H$, put $u=H-H_A>0$. In the tunable class of Theorem 1, with all five totals and the germs given, the exact range of $w$ is
$ {u} quad "for full coverage," quad (0,u) quad "otherwise." $
In the second case the minimax absolute error is $u/2$ and the unique constant estimate attaining it is $u/2$.]

#proof[The range follows by the construction in Section 12. For a proposed estimate $z$, the supremum over the open interval is $max(abs(z),abs(z-u))=u/2+abs(z-u/2)$. Both endpoints can be approached, even though neither belongs to the interval.]

The minimax calculation is an elementary consequence of the checked range. It concerns exact observations of the specified quantities. A calibrated density and fixed upper law would already specify $w$. Observing every height of the gas alone may still leave part of the *lower liquid* unobserved, as Section 14 demonstrates.

== An infinite collection of consistent finite tests
Fix any calibrated template and a countable dense set of heights in $I$ containing $y_*$. Choose
$ 0<H<E c integral_I f(y) dif y $
and any remaining four entries satisfying Theorem 1. For every finite subset augmented by $y_*$ the five values can be realized together, since $H_A=0$. For the entire collection, continuity forces the observed template on $I$ and the shock total is too small. Thus finite consistency alone cannot certify simultaneous realization. This deduction uses the same target and template in every finite test, with no shared bound on the derivatives of the extensions.

#sec(10)[The exact drive constraint]
For the two viscous totals set $q=7F-S$. For given density, upper material laws, band and duration we know $B,J,Q$. Let
$ cal(C)=7 B J^2 Q /600 . $
The time condition on the solid makes the lower bound on $S$ closed. Strictly positive stiffness makes the upper line open.

#lead[Theorem 5.][At a fixed exchange fraction, a positive drive $(alpha,nu,k,V,W)$ satisfying the three stability inequalities realizes $(D,F,S,L)$ if and only if
$ D,F,L>0, quad 7F<=2S, quad S<7F, quad q<=cal(C) . $]

#{
  block(width:100%,height:171pt)[
    #let atx(u)=36pt+75pt*u
    #let aty(v)=147pt - 17pt*v
    #place(top+left,polygon(fill:ice,
      (atx(0),aty(0)),(atx(1.15),aty(8.05)),(atx(1.15),aty(7.05)),(atx(2/7),aty(1))))
    #seg((atx(0),aty(0)),(atx(0),aty(8.25)),col:grey)
    #seg((atx(0),aty(0)),(atx(1.4),aty(0)),col:grey)
    #seg((atx(0),aty(0)),(atx(2/7),aty(1)),col:teal,w:1.4pt)
    #seg((atx(2/7),aty(1)),(atx(1.15),aty(7.05)),col:teal,w:1.4pt)
    #place(top+left,line(start:(atx(0),aty(0)),end:(atx(1.15),aty(8.05)),stroke:(paint:rust,thickness:1.05pt,dash:"dashed")))
    #dotat(atx(0),aty(0),col:grey)
    #dotat(atx(2/7),aty(1),col:teal,fill:teal)
    #tag(1pt,7pt,[$S/cal(C)$])
    #tag(113pt,153pt,[$F/cal(C)$])
    #tag(70pt,128pt,[$(2/7,1)$])
    #tag(170pt,9pt,head[The limiting lines])
    #tag(170pt,33pt,[$S=7F$ would require $k=0$.],col:rust)
    #tag(170pt,54pt,[$S=(7F)/2$ gives $T k=nu$.],col:teal)
    #tag(170pt,75pt,[$S=7F-cal(C)$ saturates the two solid margins.],col:teal)
    #tag(170pt,106pt,[The admissible strip extends indefinitely.])
    #tag(170pt,125pt,[For large $F$, $S$ must grow within $cal(C)$ of $7F$.])
  ]
}
#caption[Figure 3.][The viscous heat constraints in normalized coordinates. Solid teal boundaries are included for $F>0$. The dashed upper line and the origin are excluded. The shaded portion shows a finite part of the feasible region.]

#proof[Proposition 2 yields
$ q=7B k T^2 alpha^2/6, quad 2S-7F=7B(nu-T k) T alpha^2/3 . $
Multiplying the last two stability bounds of Section 6 gives $q<=cal(C)$. The signs follow from positivity of the drive. Conversely, choose $alpha=J^2/(10T)$ and use
$ nu=(3F)/(B T alpha^2), quad k=(6 q)/(7 B T^2 alpha^2), quad
 V=(L alpha)/(3 F), quad W=sqrt(D/(B beta)) . $
All are positive. Substitution gives the four target values. The first stability test is equivalent to $7F<=2S$, the second is tight and the third follows from $q<=cal(C)$.]

The upper boundary is approachable at fixed $F$ as $q$ decreases to zero. As $F$ increases with $q$ fixed, the required viscosity can grow. The model places no upper bound on it.

#sec(11)[What changes when a parameter is known]
Keep the upstream material data, the band, the observation time and $xi$ fixed. Write $cal(T)$ for the inequalities $D,F,L>0$, $7F<=2S$ and $S<7F$. In all three cases below require the shock condition of Theorem 1 at $w=E Lambda$. It reduces to $H>w$ for finite samples.

#lead[Theorem 6.][For any row of Table 3, the shock condition, $cal(T)$ and the tests in that row are necessary and sufficient for a solution with the prescribed quantities. Each case has the pressure, entropy, solid and weak balance properties of Sections 3–6.]

#tbl((1fr,1.3fr,1.75fr),
 [Fixed in drive],[First test],[Second test],
 [$xi$ only],[$q<=7 B J^2 Q/600$],[None],
 [$xi,alpha>0$],[$10 T alpha<=J^2$],[$60 q<=7 B T alpha Q$],
 [$xi,nu>0$],[$300 T F<=B nu J^4$],[$1200 nu q^2<=49 B T Q^2 F$],
)
#caption[Table 3.][The exchange fraction lies strictly between zero and one in every row. The checks use the material data before any increase in pressure offset.]

#proof[The first row is Theorem 5. For fixed $alpha$ the other parameters are forced by its four reconstruction formulas. The bound $10 T k alpha<=Q$ becomes the second inequality of the middle row. For fixed $nu$, recover
$ alpha=sqrt((3 F)/(B nu T)) . $
Squaring the two nonnegative inequalities of the middle row and substituting this value yields the bottom row, reversibly. Thus either an exact positive shear or an exact positive viscosity, along with the fixed data, determines the entire drive uniquely whenever a solution exists.

By Theorem 3 one can realize the shock integral with a profile that preserves all the samples. The profile choice is independent of the drive. Insert both into Sections 4–5. The order of exponents and the time test supply Section 6. All the heat values then follow from Proposition 2, and the weak equations follow from the volume and interface checks above.]

#slot[Scope of the converse.][For the fixed-law case the exponents of the upper liquid and solid may differ. Their upstream data must satisfy the matching requirements of Section 5 and $lambda_s<=lambda_l$. The drive is identified only inside the specified formulas. The transverse profile can still vary within its measurement constraints.]

== How many drives give a fixed vector?
Read the middle row as a closed interval for the shear,
$ (60q)/(7 B T Q)<=alpha<=J^2/(10 T) . $
Each point gives a distinct viscosity. At $q=cal(C)$ the interval collapses. With $xi$ given, the heat totals then determine the entire drive. At $0<q<cal(C)$ one more shear or viscosity observation can identify the drive.

#sec(12)[Capacity and the upper shock contribution]
Return to a common upper law, with $lambda>1$, $pi_0>=0$, $c_v>0$ and $q_0 in RR$. Only $pi_0$ may be increased. When the law is fixed but the density varies, $K_0$ and $r$ stay constant. Since $B=2(b-a)rho_0(1+r)$ and $Q=P_0/rho_0$, the density cancels from the capacity.
$ cal(C) = 14(b-a)(1+r) J^2 P_0/600 . $
By contrast the upper-layer shock flux varies. Let $Lambda_1$ denote $Lambda$ at unit upstream density. The two layers each contribute the same loss.

#lead[Proposition 7.][At fixed upper law, varying $rho_0>0$ realizes a prescribed $w$ jointly with the five totals if and only if all the tests of Theorem 1 hold and $q<=cal(C)$. In this case the density producing $w$ is
$ rho_0 = (E Lambda_1 / w)^2 . $]

#proof[The factor $Z/rho_0=sqrt(K_0/rho_0)$ in the loss formula carries the entire density dependence. Hence $w=E Lambda_1/sqrt(rho_0)$. Solve for density and apply the first row of Table 3 to this fixed material and density. The capacity inequality remains unchanged.]

== Proof of Theorem 1
Necessity follows from Proposition 2, the closure argument of Section 8 and Theorem 5. To prove sufficiency, increase the baseline offset by the amount
$ delta pi = max(0,(600 q)/(14(b-a) J^2)) . $
This leaves $J$ unchanged. The new $P_0$ is at least $delta pi$, so $q<=cal(C)$ follows even using only $1+r>=1$. Recompute $Lambda_1$ for this new law. Prescribe $w$ via the density above and invoke Proposition 7. The offset is sufficient and can exceed the minimum needed.

For the projection, any realization has $H>H_A$. Conversely, if $H>H_A$, set $w=H-H_A$ when coverage is full and $w=(H-H_A)/2$ when a positive part is unobserved. Both choices satisfy the required relation. #box[$square.stroked.small$]

#slot[Independence.][Density can change the split without relaxing the fixed-law load constraint. Pressure offset can enlarge capacity before choosing the density. Allowing only density variation would leave some target vectors impossible.]

== An exclusion at fixed law
At any $F>cal(C)$ take $S=6F$ and positive $D,L$. The positivity and ratio tests pass. Choose $H,w$ passing the sample test. Yet $q=F>cal(C)$ rules out every positive density for this law. Raising the pressure offset restores feasibility. This distinction matters when using uncertain material data.

#sec(13)[One template for all experiments]
We now prescribe the laboratory Mach number $M>=0$, upstream vorticity $omega$ and transverse velocity $(v_y,v_z)$ before specifying the arc or targets. Let $N>1$ and $gamma>1$ be fixed. A finite set $P$ of stations may also be prescribed.

#lead[Theorem 8.][There are a positive $C^2$ template $f$ and a boost $v$ with the specified transverse velocity and $f(y)=f(y_*)$ for all $y in P$, satisfying the calibration and the joint range of Theorem 1 for every permitted experiment, if and only if
$ M=0 ==> v_y=v_z=0 . $
The experiment may subsequently choose the upper baseline law, radius, tension, band, time, exchange fraction and arbitrary sample set containing $y_*$. All restrictions in Section 2 still apply.]

#proof[At $M=0$ the squared-speed identity forces both transverse components to vanish. Conversely take $u_*>0$ with $M^2 u_*^2>=v_y^2+v_z^2$. Such a choice exists whenever $M>0$ or both transverse speeds vanish. Set
$ v_x=-N u_*+sqrt(M^2 u_*^2-v_y^2-v_z^2) . $
Add to $u_*$ a smooth perturbation of value zero and derivative $-omega/N$ at $y_*$, supported away from the other points of $P$. Multiply the desired linear perturbation by a smooth cutoff equal to one near $y_*$, taking its support small enough to retain positivity.

This fixes $v$ and $f$. Germ preservation keeps the calibration, hence the two Mach numbers and the signed vorticity, for every realizing profile. Apply Theorem 1 for each later choice. If all the stations in $P$ must keep their values in each run, include them in $A$.]

#slot[What moves with the frame.][Net bulk energy transfer is a linear function of the transverse velocity. Some subband detects nonzero work at each positive observation time if and only if $(v_y,v_z)!=(0,0)$. When $v_y=0$ the full span has zero transfer by symmetry. Either half detects $v_z!=0$. None of these frame choices changes the five integrated heats.]

#slot[Simultaneous detection.][For any duration $0<t<=T$ the same condition on the transverse velocity characterizes existence of a nonnegative test with compact support inside the full chamber. The test gives nonzero capillary work, positive vertical force, positive readings for all five heat channels and strictly positive entropy production for each stream and their sum. Its value is at least one both at a shock–arc crossing and at a shock–slip crossing at time $t/2$. The two points lie at different heights. Such a reading can sample disjoint physical processes in a single test.]

The same calibrated observer suffices for all the stated experiments. The material density, profile away from the samples and drive can depend on the target each time. Laboratory speed at stations other than the anchor need not be fixed.

#sec(14)[Two runs with identical gas fields]
Choose $T=R=1$, $a=-1/2$, $b=1/2$, $sigma=1/4$, $gamma=N=2$. The pressure gap $1/4$ is below $p_0=1/2$. The gas has $d=2$, $m=2$, $c=1/2$ and $E=2$. Take $A=[-2,0]$, with template and two candidate profiles
$ f(y)=1+1/2 sin(2 pi(y+1/2)), quad g_1=f, $
$ g_2(y)=f(y)+64 max(0,-5/2-y)^3 . $
Both are positive and $C^2$. The difference vanishes on $[-5/2,infinity)$, so the two profiles agree near all sampled heights. Since $h(z)>=-2$, these heights include the entire gas layer. At $y_*=-1/2$ the value is one and the slope is $pi$. Choose $v=(-2,1,0)$. The incoming velocity in the laboratory at this station is $(0,1,0)$, hence $M=1$. The incident $z$-vorticity is $-2pi$, the transmitted one $-pi$. Capillary work in the full chamber is one in both runs.

Use the same law in both upper layers and both runs, with $lambda=2$, $pi_0=q_0=0$ and $c_v=1$. Then $K_0=4$, $r=2$, $J=1/3$, $B=6rho_0$, $Q=1/(2rho_0)$ and $Lambda=1/sqrt(rho_0)$. Choose the drive
$ xi=1/2, quad alpha=1/90, quad V=5/3, quad
  W=1/sqrt(rho_0), quad nu=9/rho_0, quad k=9/(2rho_0) . $
The viscosity test is strict. Both other stability tests hold with equality. The integral of $f$ over $I=(-3,0]$ is three, and the added term contributes $16 dot 2^(-4)=1$ in the lower liquid.

#tbl((1fr,1fr,1fr,1fr,1.35fr,1fr,1fr,1fr),
 [Run],[$rho_0$],[$W$],[$nu$],[$integral_I g$],[$H-w$],[$w$],[$H$],
 [1],[$1$],[$1$],[$9$],[$3$],[$3$],[$2$],[$5$],
 [2],[$4$],[$1/2$],[$9/4$],[$4$],[$4$],[$1$],[$5$],
)
#caption[Table 4.][The two bars in Figure 1. The upper density, shear viscosity, elastic stiffness and drift amplitude change. The shock heat lost by the upper layers reappears entirely in the lower liquid.]

Both vectors are
$ x=(5,6(1-exp(-2)),1/450,7/600,1) . $
Indeed $q=7/1800=cal(C)$, so the material constraint is active. The observed contribution is $H_A=2$. Proposition 7 permits every $0<w<3$ for these data even with the upper law fixed. The best estimate based only on these observations is $3/2$, with worst absolute error $3/2$.

#slot[Which extra measurement would help?][For this fixed law a single calibrated measurement of $rho_0$ determines $w=2/sqrt(rho_0)$. An additional gas measurement cannot separate the two runs, even if it returns every spatial derivative available in the gas. One can also measure the integral of the lower profile over $(-3,-2)$. Subtraction from $H-H_A$ then determines $w$ without using density.]

#sec(15)[A reference-free discrepancy test]
Suppose a computation reports five numbers $hat(x)=(hat(H),hat(D),hat(F),hat(S),hat(L))$. Keep the samples, geometry, time, frame and common upper law fixed. Allow the density and drive to vary as in Proposition 7. Write $cal(X)$ for its attainable set of five-vectors after eliminating $w$.

#lead[Distance formula.][The infimum of $norm(hat(x)-x)_infinity$ over all $x in cal(X)$ equals
$ max(0,H_A-hat(H),-hat(D),-hat(F),-hat(S),-hat(L),e_1,e_2,e_3) , $
where
$ e_1=(7hat(F)-2hat(S))/9, quad e_2=(hat(S)-7hat(F))/8, quad
  e_3=(7hat(F)-hat(S)-cal(C))/8 . $
If the pressure offset may increase, omit $e_3$.]

#proof[The closure of the attainable set is given by weakening every strict inequality. Indeed the constraints on the five coordinates are affine after projection. Taking convex combinations with any one feasible vector approximates each point of the relaxed set by strictly admissible values of every formerly strict constraint. The infimum distance is unchanged by taking closure.

For a trial radius $e>=0$, the closed box meets the relaxed constraints on $H,D,L$ exactly when their three terms in the maximum do not exceed $e$. The remaining issue is whether one can choose $F,S$ in the box with
$ F>=0, quad max((7F)/2,7F-cal(C))<=S<=7F . $
The lower bounds are compatible with $7F$ at every $F>=0$. Eliminate $S$ by intersecting its interval with $[hat(S)-e,hat(S)+e]$. A solution exists precisely when
$ max(0,hat(F)-e,(hat(S)-e)/7)
    <=min(hat(F)+e,(2(hat(S)+e))/7,(hat(S)+e+cal(C))/7) . $
Comparing each lower with each upper bound yields $e>=max(-hat(F),-hat(S),e_1,e_2,e_3)$, since $cal(C)>0$. Dropping the capacity test removes the last upper bound. This proves both formulas.]

#slot[Use of the infimum.][A tolerance below the displayed value excludes every member of this family. A larger tolerance admits a witness. At equality the relaxed tests already hold. Additionally require $hat(H)+e>H_A$, $hat(D)+e>0$, $hat(L)+e>0$ and the displayed right-hand minimum strictly greater than $max(0,(hat(S)-e)/7)$. Choose $F$ equal to that minimum and set
$ S=max(hat(S)-e,(7 F)/2,7F-cal(C)) $
to verify sufficiency. Omit the capacity terms in the tunable case.]

This deduction uses only the range. It gives a lower bound on the error relative to any particular solution in the family. It does not give an upper bound for a specified simulation.

#sec(16)[Using the result in computational mechanics]
#slot[Design a test.][Choose a span, pressure gap, time horizon, observer and upper law. Select targets inside the appropriate range. For a finite sampling set the lower threshold vanishes. If samples are given on a closed band, integrate the profile on that band first. Pick $w$, reconstruct $rho_0$ and the drive, and choose an extension with the prescribed integral. Table 4 provides explicit data without needing a smooth support algorithm.]

#slot[Check the implementation.][Initialize both traces and supply boundary data from the fields. Use a moving control volume with the same coordinates and include slip work, capillary work and the two streams. Record the five outputs, the individual momentum balances and thermal fluxes. A successful test on the vector of totals alone can miss a wrong allocation of shock heat. Comparing $w$ is informative when the reference inputs to the computation specify it.]

#slot[Interpret a mismatch.][For the first run of Table 4, suppose $S$ is reported as $7/600-1/1000$ and the other four entries are exact. The capacity deficit is $1/1000$. It is the only violation and forces a maximum error of at least $1/8000$ against every member of the fixed-law class. Reducing $F$ and increasing the reported $S$ by $1/8000$ each achieves the bound. If the pressure offset may increase sufficiently, even the original reported vector can be realized. This example isolates the dependence of the test on material calibration.]

== Three different verification questions
A posteriori control of a flow field can use stability and residual estimates. Giesselmann and Sikstel derive computable estimates for first-order finite volumes and one-dimensional nonlinear hyperbolic systems #link(<r10>)[\[10\]]. To certify a simulation program, Boldo et al. link a one-dimensional wave equation to convergence, arithmetic and C code #link(<r11>)[\[11\]]. Formal PDE research also addresses analytical questions such as singularity formation #link(<r12>)[\[12\]]. The objects checked here are continuum fields and exact ranges of integrated observables.

#slot[Within the KASUMI series.][WP 29 and WP 30 supply the weak balances and translating chambers. WP 31 and WP 32 treat inference from thermal windows and incomplete material data. Here we first ask which exact heat vectors have a field witness under specified sample and material constraints. That feasibility question precedes any choice of an estimator.]

#slot[Limits of this family.][The fields are three-dimensional. They use a translating planar shock, prescribed cylindrical contact, transverse shear and a particular elastic law. General shock refraction, vortex evolution, moving triple lines, free-surface dynamics and arbitrary solid deformations require different existence arguments. We prescribe a family of initial and boundary data. No assertion about uniqueness for fixed data, a general three-dimensional solver, roundoff or numerical heating follows from the range theorem.]

#sec(17)[What the Lean check covers]
#show raw: set text(hyphenate:false)
#let mono = text.with(font:"DejaVu Sans Mono",size:8.4pt,hyphenate:false)
The root #mono[ImpactRangeUniversal] and 21 supporting realization modules share the prefix #mono[ImpactRange]. Their files are under #mono[proofs/formal/]. The namespace is #mono[Kasumi.Impact.Atlas.Realization]. Table 5 gives the file suffixes and main declarations.

#tbl((.92fr,1fr,1.78fr),
 [Result],[Module suffix],[Selected declarations],
 [Theorem 1],[Image],[#mono[joint, all_integrals, all_splits]],
 [Proposition 2],[Arc, Fields],[#mono[factorization, mechanical, channels]],
 [Theorem 3],[Images],[#mono[mass_sufficient, image]],
 [Corollary 4],[Visibility, Image],[#mono[splits, joint] (range)],
 [Theorem 5],[Power, Rate],[#mono[limit, drive_image]],
 [Theorem 6],[Material],[#mono[prescribed_shear, prescribed_viscosity, fixed_material]],
 [Proposition 7],[Density, Ratio],[#mono[inverse_sqrt, general_share]],
 [Theorem 8],[Universal],[#mono[universal, all_mach]],
)
#caption[Table 5.][The map in #mono[records/realization/claims.tsv] lists 90 named declarations in the 22 modules and 64 supporting declarations from earlier proofs of the field laws.]

#slot[Logical scope.][The checked statements use real arithmetic. The conditions #mono[Realized] and #mono[Experiment] include field laws, shorter chambers and prescribed measurements. The sample set may be arbitrary. Existence of an extension supplies no finite algorithm for general set inputs. The minimax arithmetic and finite consistency example in Section 9, the explicit pair in Section 14 and the discrepancy calculation in Sections 15–16 are written deductions, without separate Lean declarations here.]

== Reproduction from the research directory
Use Lean 4.19.0 and the mathlib revision in #mono[proofs/lakefile.toml]. If no external #mono[MATHLIB_PROJECT] with the pinned dependencies is set, prepare the local project with the first line. The second line lists the closure and the third recompiles and replays it.
#block(fill:tint,width:100%,inset:9pt)[
#mono[(cd proofs && lake update && lake exe cache get)] \
#mono[python3 -B verify.py realization --list] \
#mono[python3 -B verify.py realization]
]

#slot[Audit.][The archived receipt in #mono[records/realization/audit.txt] reports 663 local modules, 4,991 named source checks and 8,372 theorem declarations including generated ones. Its audit and kernel replay agree. The reported axioms are #mono[propext], #mono[Quot.sound] and #mono[Classical.choice]. It reused 663 local modules before replaying the full closure. These totals include dependencies.]

#sec(18)[References]
#{
  set text(size:11.85pt)
  let ref(n,body)=block(above:13pt,below:13pt,width:100%,grid(columns:(26pt,1fr), [#head("[" + str(n) + "]")], [#body]))
  set par(leading:7.8pt,spacing:9.6pt)
  [
#ref(1)[H. Jackson and N. Nikiforakis (2019). #link("https://arxiv.org/abs/1904.03712")[A unified Eulerian framework for multimaterial continuum mechanics]. arXiv 1904.03712.] <r1>
#ref(2)[A. Choudhary, C. J. Roy, J.-F. Dietiker, M. Shahnam, R. Garg and J. Musser (2016). #link("https://doi.org/10.1016/j.ijmultiphaseflow.2015.12.006")[Code verification for multiphase flows using the method of manufactured solutions]. International Journal of Multiphase Flow 80, 150–163.] <r2>
#ref(3)[D. Bothe (2020). #link("https://arxiv.org/abs/2010.05989")[Sharp-interface continuum thermodynamics of multicomponent fluid systems with interfacial mass]. arXiv 2010.05989.] <r3>
#ref(4)[H. S. Ribner (1954). #link("https://ntrs.nasa.gov/citations/19930092192")[Convection of a pattern of vorticity through a shock wave]. NACA Technical Report 1164.] <r4>
#ref(5)[O. Inoue and Y. Hattori (1999). #link("https://doi.org/10.1017/S0022112098003565")[Sound generation by shock–vortex interactions]. Journal of Fluid Mechanics 380, 81–116.] <r5>
#ref(6)[C. Christoforou, M. Galanopoulou and A. E. Tzavaras (2018). #link("https://arxiv.org/abs/1808.08382")[Measure-valued solutions for the equations of polyconvex adiabatic thermoelasticity]. arXiv 1808.08382.] <r6>
#ref(7)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/abs/astro-ph/0305164")[Cosmological shock waves and their role in the large scale structure of the universe]. In particular, equation (3) on p. 9 of the preprint.] <r7>
#ref(8)[P. J. di Dio (2025). #link("https://link.springer.com/article/10.1007/s00013-025-02175-1")[Absolutely continuous representing measures of moment functionals: the general truncated case]. Archiv der Mathematik 125, 627–636.] <r8>
#ref(9)[S. Gouëzel and mathlib contributors. #link("https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean#L71")[Bump functions in finite-dimensional vector spaces]. See #mono[IsOpen.exists_smooth_support_eq] in the pinned mathlib revision.] <r9>
#ref(10)[J. Giesselmann and A. Sikstel (2023). #link("https://arxiv.org/abs/2305.01340")[A-posteriori error estimates for systems of hyperbolic conservation laws]. arXiv 2305.01340.] <r10>
#ref(11)[S. Boldo, F. Clément, J.-C. Filliâtre, M. Mayero, G. Melquiond and P. Weis (2012). #link("https://arxiv.org/abs/1212.6641")[Trusting computations: A mechanized proof from partial differential equations to actual program]. arXiv 1212.6641.] <r11>
#ref(12)[OpenAI. #link("https://github.com/openai/NavierStokesAndEuler")[Finite time blowup for Navier–Stokes and Euler equations]. Lean 4 repository and accompanying manuscripts.] <r12>
  ]
}
#v(9pt)
#mini[Preprint for review. The literature comparison is selective. Priority is unverified. AI assistance was used in research, formalization and writing. The Lean sources specify the checked statements.]
