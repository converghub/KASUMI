#import "style.typ": *
#show: paper.with(
  id: "WP 42",
  title: "When all aggregate currents leave the heat split undetermined",
  short: "Moving interfaces and sharp recovery of eight contributions",
  date: "31 December 2026",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let tbl(cols,..xs) = tight(table(columns:cols,inset:(x:5pt,y:5pt),..xs))
#let refs(..xs) = text(fill:teal, size:9pt, "["+xs.pos().map(str).join(", ")+"]")
#let trc = math.op("tr")
#set text(size:12.25pt)
#set par(leading:8.5pt,spacing:12.5pt)
#show math.equation: set text(size:11.9pt)
#show math.equation.where(block:true): set block(above:10pt,below:10pt)

#label[Abstract] \
Can a computation distinguish how much heat a fluid and a deforming solid produce if all the mixture currents are known? We construct exact three-dimensional flows for which the answer is negative. Five heating terms are strictly positive on one common test. Any prescribed amount can move between two of them with identical summed mass, momentum, total energy, thermal, Piola and deformation currents throughout space and time. We determine the exact gain from extra measurements. The ambiguity persists when axial drag connects all eleven constituents, including the shock gas. We also prove the constituent equations for weights that jump at moving fronts. For arbitrary observation relations with a noisy total we give an exact criterion for recovery. It accounts for the different signs of irreversible heating and numerical errors. The mathematical results are checked in Lean 4.

= 1#h(.65em)Three questions with different answers

#tbl((1.05fr,2.6fr),[Question],[Conclusion and scope],
  [Does energy balance?],[Yes, under the stated local laws and a scalar integration formula. We prove it for finite trees of moving graphs. Theorems 1, 12 and 15.],
  [Is the split unique?],[It can fail on a continuum with fixed constitutive parameters, arbitrary laboratory Mach number and prescribed tangential vorticity at the shock. Theorems 3–4 and 8–11.],
  [What accuracy is possible?],[We characterize the admissible coordinate errors for every set of compatible vectors with given widths. Theorems 5–7 and 13–14.])

#lead[A sharp error bound.][If each of eight entries varies by at most $2r$ and the sum differs from a report by at most $delta$, the smallest worst-case common tolerance guaranteed from this information alone is
$ max((delta+4r)/3, (delta+14r)/8). $
The estimator must reproduce the reported sum and keep the first five entries nonnegative. The last three can have either sign.]

There are two distinct lower bounds. The first comes from a continuum of exact flows. The other follows by cutting a box with different intervals for the sum. We do not assume that every point in the box can occur in a flow.

The balance is a theorem about solutions. The examples prove existence for a family. The general estimates apply to observations of solutions without requiring a reference field. They give no general existence, uniqueness or full-field error theorem for the initial-boundary value problem.

#sc(2,"The local equations and their thermal consequence")

Work on space-time $RR times RR^3$. Within a cell each constituent has density $rho>0$, velocity $v$, specific thermal energy $e$, pressure $p$, conductive flux $q$, deformation gradient $F$, specific stored energy $W(F)$ and extra stress $tau$ with nonnegative strain power. Put $G=(partial W)/(partial F)$, $K=abs(v)^2/2$, and $sigma=-p I + tau + rho G F^top$. Write $A:B=sum_(i,j) A_(i j) B_(i j)$ and $L=nabla v$. The stress acts on a column normal. The force $f$ and total energy supply $h$ are per unit volume.

#slot[Currents.][A pair gives the time component followed by the spatial flux. Let $D$ be space-time divergence. For a material column $a$ we use]
$ m=(rho,rho v), quad t_i=(0,sigma_(i dot)), quad p_i=m v_i-t_i, $
$ u=m e+(0,q), quad j=u+m(W+K)-sum_i v_i t_i, $
$ c_a=(0,rho F_(dot a)), quad d_(i a)=m F_(i a)-c_a v_i. $
The equations are $D m=0$, $D p_i=f_i$, $D j=h$, $D c_a=0$, $D d_(i a)=0$. The last two express the Piola constraint and conservative deformation transport. A fluid can use $F=0$ and $W=0$. A phase tag alone imposes no material law.

#lead[Lemma 1. Seventeen residuals.][Subtract the displayed right sides, calling the residuals $r_m,r_p,r_j,r_c,r_d$ respectively. At a regular point
$ D u = -p #trc L + tau:L + h-v dot f + cal(R), $
$ cal(R) = r_j-v dot r_p+(K-W+G:F)r_m-G:r_d-(G^top v) dot r_c. $]

#proof[Expand $D d_(i a)+v_i D c_a-F_(i a) D m$. It equals $rho (partial_t F+v dot nabla F-L F)_(i a)$. Apply the chain rule at the attained $F$ and contract with $G$. In the expansion of $D j$ use the momentum equations to remove the kinetic rate. The stress power $sigma:L$ contains $rho G:(L F)$, which cancels the elastic stretching power. Collect the five groups of residuals, of sizes $1,3,1,3,9$ in equation order.]

Regularity here means differentiability of $W$ at $F$, and differentiability of the velocity, $F$ and the mass, momentum and thermal currents at the point. The stored energy derivative is evaluated before taking any trace. The derivation never differentiates a product of distributions.

#head[Converse.] With the mass, momentum and Piola equations, the material evolution of $F$ and the exact thermal equation imply the conservative evolution and total energy laws.

#sc(3,"Which terms produce heat?")

#slot[Volume.][Let $R_(i l)$ be the force on constituent $i$ from $l$. We assume $R_(i l)=-R_(l i)$, $f_i=sum_l R_(i l)$, $sum_i h_i=0$ and $(v_l-v_i) dot R_(i l)>=0$. Forces may depend on the full local state. The thermal gain from drag is]
$ D_b=1/2 sum_(i,l) (v_l-v_i) dot R_(i l)=-sum_i v_i dot f_i. $
This follows by interchanging the two indices. We require $tau_i:L_i>=0$ and sum this quantity separately over fluids and solids. Cells may have different phase assignments. Gas and liquid viscosities belong to the same fluid entry.

#slot[Traces.][Use a single unit normal $n$ pointing from minus to plus, normal speed $s$, jump $[g]=g^+ - g^-$ and arithmetic mean $overline(g)$. The mass flux is $m_n=rho(v dot n-s)$ and traction is $t=sigma n$. The normal momentum, total energy and thermal fluxes are]
$ P=m_n v-t, quad J=m_n (e+W+K)-t dot v + q dot n, quad U=m_n e+q dot n. $
Expanding the jump gives an identity even with transmission errors,
$ [U]=[J]-[m_n W]+overline(t) dot [v] - [P] dot overline(v) + [m_n] (v^+ dot v^-)/2. $

#slot[Wave.][Take a common mass flux $m_n>=0$, continuous $P,J,q dot n$ and a common caloric law $e=E(rho,eta)$. Assume $eta^+>=eta^-$ and monotonicity of $E(rho^+,dot)$. Let $e_* = E(rho^+,eta^-)$ be the downstream energy at upstream entropy. Then]
$ [U]=underbrace(m_n (e_* - e^-), "reversible reference") +
  underbrace(m_n (e^+ - e_*), "shock heating" >= 0). $
This convention uses an isentropic reference #refs(1). Its value depends on the specified caloric law. A jump in stored energy is accounted for in $J$.

#slot[Material sheet.][Let $v^plus dot n=v^minus dot n=w dot n=s$, $t^-=k[v]+c n$, $[t]=g n$, $k>=0$, and $[J]=-g n dot w$. Both mass fluxes vanish. Substitution gives $[P]=-g n$ and $[U]=k abs([v])^2$. The applied surface force has its own work. The scalar $g$ may include capillary loading. Its curvature law is an input. At a transparent cut the two traces coincide and the heat jump vanishes.]

#sc(4,"A necessary source at sliding solid contacts")

The deformation equations constrain which physical sheets can be represented by a common material label. Consider a sheet of Section 3. Set $B_a^plus=rho^plus n^top F_(dot a)^plus$ and similarly on the minus side. Denote the jumps in normal Piola and deformation currents by
$ P_a = [B_a], quad K_(i a) = [m_n F_(i a) - B_a v_i]. $
These symbols refer to deformation in this section. Across a material contact $m_n=0$ on each side.

#lead[Lemma 2. Slip and deformation sources.][For friction coefficient $k$ and slip heat density $H_l$,
$ K_(i a)+P_a v_i^+ = B_a^- (v_i^- - v_i^+), $
$ H_l sum_a (B_a^-)^2 = k sum_(i,a) (K_(i a)+P_a v_i^+)^2. $
If the minus deformation is nonsingular, the sum on the left multiplying $H_l$ is positive. Setting both jump sources to zero then forces $[v]=0$, regardless of $k$.]

#proof[Expand the two jumps and cancel $B_a^+ v_i^+$. Sum the squares and use $H_l=k abs([v])^2$. A zero row $B^-$ would imply $n^top F^-=0$ by positive density and hence $n=0$ by invertibility. Thus some component $B_a^-$ is nonzero. The first identity then determines every velocity difference.]

If the other side uses a zero fluid matrix, $B^+=0$ and at least one $P_a$ must be nonzero. In this setting the distributional equation for a truncated solid has a boundary source. A solver that suppresses it changes the transmission model.

#slot[Physical scope.][A slip contact between two bodies with separate material labels need not obey homogeneous transmission of one common deformation gradient. In the explicit construction below, the frictional sheet belongs to fluids with zero matrix, and the elastic shears pass through that cut. The general weak equations keep both sources. The homogeneous specialization imposes their vanishing separately.]

The source-free jump restriction has a direct antecedent in the elastic vortex-sheet equations of Chen, Hu and Wang #refs(2). Here the squared formula keeps both nonzero sources and connects them to heat for the stated friction law.

#sc(5,"Geometry and distributional equations")

Take finitely many cells $C$ covering an open testing region uniquely almost everywhere. Test with a $C^1$ function $phi$ of compact support inside the region. A measured parameter space indexes cut events with positions $x$, adjacent cells, normals $n$, speeds $s$ and positive surface measure $mu$. Set $N=(-s,n)$. We need a scalar identity for independently chosen test functions $psi_C$,
$ sum_C integral_C partial_k psi_C = -integral N_k [psi] dif mu. $
This includes integrability of the boundary integrand. A family of smooth bounded cell masks tending almost everywhere to the indicators suffices if their scalar derivatives converge against tests to this signed interface measure. Integration by parts and dominated convergence prove the assertion.

#slot[Moving graphs.][For a global $C^1$ graph in any spatial direction, put $ell=x_j-h(t,x_l,x_m)$, $A=abs(nabla_x ell)$, $n=(nabla_x ell)/A$, $s=-(partial_t ell)/A$, $dif mu=A dif t dif x_l dif x_m$. Here $j,l,m$ are distinct. The positive cell is $ell>0$. The scalar identity, cover, unit normal and normal speed along differentiable graph paths are proved, including the surface density.]

#proof[Take one-sided smooth approximations of the steps in $plus.minus ell$. Substitution of the normal graph coordinate gives, against a compactly supported scalar test $psi$, a limit of $plus.minus integral partial_k ell thin psi$ evaluated on the graph in the three base coordinates. The Jacobian for vertical translation is one. Compact support localizes the convolution, and the two limits give the jump. Since $partial_k ell=A N_k$, this is the stated normalization.]

#slot[Weak action.][For a current $J$ with $C^1$ component extensions per cell, apply the scalar identity to $J_k phi$ and sum over $k$. The result is]
$ -sum_C integral_C J dot nabla_(t,x) phi
  = sum_C integral_C (D J) phi + integral [N dot J] phi dif mu. $
Substitution gives zero for constituent mass, and the sheets $-sum g n$ and $-sum g n dot w$ for summed momentum and total energy. The Piola and deformation sheets are exactly the corresponding flux jumps. No smoothness of the solution across a jump is used. Section 24 proves the formula for finite trees of moving graphs. Other partitions require a separate geometric verification.

#sc(6,"One balance, eight contributions")

Let $A_t$ and $A_x$ be the time and space parts of the weak action on the summed thermal current. The convention is $A_t=-sum_C integral_C (sum_i rho_i e_i) partial_t phi$ and the space part uses the negative spatial gradient in the same way. Denote tested compression by $C_r$. It includes the volume term $-p #trc L$ and the wave reference from Section 3. Use the same $phi$ for every entry. Assume the individual products are integrable.

#tbl((.55fr,1.3fr,2fr),[Entry],[Source],[Density before testing and summing],
[$H$],[Shock],[Excess over isentropic compression],
[$D$],[Drag],[$1/2 sum_(i,l) (v_l - v_i) dot R_(i l)$],
[$V_f$],[Fluid viscosity],[$tau:L$ on gas and liquid labels],
[$V_s$],[Solid viscosity],[$tau:L$ on solid labels],
[$S$],[Interfacial slip],[$k abs([v])^2$ on material sheets])
#caption[Table 1.][The first and last contributions use the sheet measure. The middle three use cell volumes in space-time.]

#lead[Theorem 1. Tested balance.][For every field satisfying the local equations, transmission laws and geometric assumptions above,
$ A_t + A_x - C_r = H + D + V_f + V_s + S. $
For $phi>=0$ all five terms on the right are nonnegative. No Mach bound enters the implication.]

#proof[Apply the weak action of Section 5 to the sum of the thermal currents. Use Lemma 1 with zero residuals and pair the volume forces. The total supply cancels. At a wave, split the thermal jump at the upstream entropy. At a material sheet substitute the force and work laws. Integrability permits separate integration. Each sign follows from its local inequality.]

For three readings $d_s,d_t,d_r$ of the same storage observable after spatial, time and iterative approximation, take the signed entries
$ E_s=d_s-A_t, quad E_t=d_t-d_s, quad E_r=d_r-d_t. $
The eight-vector $X=(H,D,V_f,V_s,S,E_s,E_t,E_r)$ therefore sums to $d_r+A_x-C_r$. These are successive discrepancies of one quantity. The identity holds for any real readings. Their interpretation requires a specified comparison protocol, including a justified interval for the total.

#sc(7,"What a residual can certify")

Consider reconstructed fields with the regularity of Lemma 1, smooth thermal currents on each cell, paired forces and balanced energy supplies. They may violate the seventeen equations. For each point concatenate the residuals as $(r_j,r_p,r_m,r_d,r_c)$ and form the coefficients
$ a=(1,-v,K-W+G:F,-G,-G^top v). $
For a box $abs(r_l-c_l)<=epsilon_l$ the smallest radius about $a dot c$ enclosing the residual work is $sum_l abs(a_l)epsilon_l$. Both extrema follow by taking the signs of the coefficients. If the components are correlated, the box radius is still sufficient.

#lead[Theorem 2. Tested residual.][Let $B$ be the left side of Theorem 1 minus its right side. Let $Z$ be the sum of the thermal jumps less their respective wave reference, shock and slip terms. Then
$ B=sum_C integral_C (sum_i a_i dot r_i) phi + integral Z phi dif mu. $
For zero-centered component allowances $epsilon_(i l)$ and $abs(Z)<=beta$,
$ abs(B)<= sum_C integral_C sum_(i,l) abs(a_(i l)) epsilon_(i l) abs(phi)
+ integral beta abs(phi) dif mu. $
All products being separated or used as majorants must be integrable.]

#proof[Use the weak action again and retain the volume residuals in Lemma 1. On the surface add and subtract the three assigned terms, leaving $Z$. Apply the triangle inequality to the integrals and the component bounds to the integrands.]

#slot[Convergence of measurements.][Take a sequence of such reconstructions with possibly different partitions and constituent sets. Use any countable collection of tests. Suppose that for each test the bound tends to zero, the net thermal action $A_t+A_x-C_r$ tends to a finite value, and the five tested contributions are nonnegative along the sequence.]

Their sum converges by Theorem 2. Each coordinate is bounded by that sum. The product of the resulting closed bounded intervals is compact and metrizable, so one subsequence converges simultaneously on every test. If a continuous report into a Hausdorff space converges and distinguishes the only possible nonnegative allocation at those limiting totals, every subsequence has a further subsequence with that same limit. Thus the full sequence of measurements converges.

#mini[This conclusion does not identify nonlinear products of weak field limits. Balance alone cannot control individual state errors or exclude anomalous dissipation #refs(3).]

#sc(8,"Hidden heating at fixed material parameters")

Let $y=x_2$. In this section $G$ denotes a scalar shear modulus. A shear of signed rate $a$, translation $U$ and $G>=0$ has
$ rho=p=1, quad v=(U+a y,0,0), quad e=1+a^2 t, quad q=0, $
$ F=I+a t e_1 e_2^top, quad W(F)=G (F:F)/2, quad tau=L+L^top. $
Here $e_i$ are spatial basis vectors. This is volume preserving. For $E(rho,eta)=log rho + exp eta$ the pressure $rho^2 partial_rho E$ is $rho$ and temperature $partial_eta E$ is $exp eta$. The choice $eta=log e$ is valid for $t>=0$. The liquid has sound speed one. All sheets in the background are transparent to these fields.

#slot[Direct check.][Acceleration, stress divergence and compression vanish. The material derivative of $F$ is $L F$, the Piola constraint holds and $tau:L=a^2$. The entropy rate times temperature is the same power. The converse in Lemma 1 supplies the total energy equation. Use eight fields in four pairs with unit shear viscosity.]

#tbl((1.3fr,1fr,1fr,1.55fr),[Pair],[Modulus],[Shears],[Viscous power],
  [Liquid],[$0$],[$plus.minus b$],[$2 b^2$],
  [Solid 1],[$1$],[$plus.minus c$],[$2 c^2$],
  [Solid 2],[$1$],[$plus.minus c$],[$2 c^2$],
  [Solid 3],[$2$],[$plus.minus b$],[$2 b^2$])
#caption[Table 2.][All pairs have translation $U$. The assignments and material laws are held fixed across observations.]

#lead[Lemma 3. Equality of currents.][For these eight constituents the summed currents at all events coincide exactly when $U$ and $L_0=b^2+c^2$ coincide. Equality extends to the four separate pair sums of mass, Piola and deformation currents.]

#proof[At fixed $a$ each scalar component is affine in modulus. Its values at moduli 0 and 2 sum to twice its value at 1. At modulus 1, summing over opposite slopes eliminates the odd terms through cubic degree. The pair sum is affine in $a^2$. Together these facts give dependence only on $U,L_0$. In the three tagged currents the quadratic deformation-transport terms cancel or vanish. Conversely, summed momentum at the origin gives $8U$, and thermal density at time one gives $8+4L_0$.]

The hidden allocation is $(2 b^2,4L_0-2b^2)$. It fills the entire segment from $(0,4L_0)$ to $(2L_0,2L_0)$. The midpoint is itself realized.

#sc(9,"A rotating gas trace at any laboratory Mach number")

Take $Q>1$, speed $s in RR$, $R=3Q^2/(Q^2+2)$ and $h=(3R-1)Q^2/(4R^2)$. Then $1<R<3$. For any positive $C^1$ function $a(y,z)$ use the following states across the plane $x_1=s t$. The entropy parameter is $eta=e/rho$. This choice gives $E(rho,eta)=eta rho$, $p=eta rho^2$, acoustic speed $sqrt(2 eta rho)$ and the ideal-gas pressure law with ratio of specific heats two.

#tbl((1.7fr,1fr,1fr),[Quantity],[Upstream],[Downstream],
[Density],[$1/a^2$],[$R/a^2$],
[Normal velocity],[$s+Q a$],[$s+Q a/R$],
[Specific thermal energy],[$a^2/2$],[$h a^2$],
[Pressure],[$1/2$],[$R h$],
[Acoustic speed],[$a$],[$sqrt(2h) a$])
#caption[Table 3.][The transverse velocities, matrix, stored energy, dissipative stress and heat conduction vanish. The flow has transverse velocity gradients.]

#slot[Verification.][Time and axial derivatives of each extension vanish. The only nonzero transverse fluxes in the equations of motion are constant pressures. Substitution in the moving jump conditions gives equal mass, momentum and total energy fluxes with $m_n=Q/a$. The relative normal velocity exceeds sound speed upstream and is strictly subsonic downstream. Since]
$ h/R-1/2=(R-1)^3 Q^2/(4 R^3)>0, $
the entropy parameter increases. The isentropic reference and excess heat flux densities are, respectively,
$ a Q(R-1)/2, quad a (R-1)^3 Q^3/(4 R^2). $

#lead[Independent controls.][Given $M>=0$ and any real $Y,Z$, choose
$ s=M-Q, quad a(y,z)=exp((-Z y+Y z)/Q). $
At the axial front event $(t,s t,0,0)$ the upstream laboratory Mach number is $M$, the upstream normal Mach number relative to the shock is $Q$, and the one-sided curls are $(0,Y,Z)$ and $(0,Y/R,Z/R)$.]

These curls are computed on the two smooth extensions. The front is planar and the shear is nonuniform. This example does not simulate a localized vortex striking and bending a front.

#sc(10,"Strictly positive heating on the same test")

Place two more fluid constituents on the plane of Section 9. Define $r=x_1-s t$, $d=exp(-2t)$ and $h=plus.minus 1/2$ on the plus and minus sides. For each constituent sign $j in {-1,1}$ use
$ v_j=(s,r+h+j d,0), quad e_j=2+t-d^2/2-h r. $
Take unit density and pressure, $F=0$, $W=0$, $tau=L+L^top$ and $q=(h,0,0)=-nabla_x e_j$. The thermal energy and temperature are positive on $t>0$, $abs(r)<1$, with the caloric law in Section 8. We localize tests to this region. These extensions need not have positive energy far from the sheet.

#slot[Forces.][Exchange with the other constituent is its velocity minus the current velocity. The material acceleration is $(0,-2j d,0)$, stress is constant and the energy supply is $-2j d(r+h)$. Supplies cancel. The material thermal rate is $1+2d^2$ as required by Lemma 1. The shared tangential jump is one. The same normal traction $(-1,1,0)$ on both sides gives unit friction coefficient. The conductive jump pays the friction work. The two constituents produce $4d^2$ drag and $2$ fluid viscous heat per unit volume, and $2$ slip heat per unit area.]

#slot[Assembly.][Join this pair and the gas shock, then adjoin the eight shears with $U=M$. Keep all internal forces and set cross-group forces and additional energy supplies to zero. This direct sum preserves admissibility. The gas shock and the two fluid contacts occupy the same geometric cut. The deforming shears cross it smoothly.]

#lead[Theorem 3. Positive ambiguity.][Fix the controls of Section 9, an event time $t>0$, any three common readings and $D_0>0$. There exists a nonnegative $C^1$ window $phi$ supported in the region above, one at the event and with $V=integral phi>0$. On this same window every $u in [0,D_0]$ is realized by a weak solution with five positive heats and identical aggregate currents. The two viscous integrals are
$ V_f = 2V+u, quad V_s = 2D_0-u. $
All other entries, the reversible reference and the thermal outflow agree.]

#proof[Square a compactly supported $C^1$ cutoff. It integrates positively in volume and on the plane. Take $b^2=u/(2V)$ and $c^2=(D_0-u)/(2V)$. Apply Lemma 3. The added powers integrate to $u$ and $2D_0-u$. The other terms are positive by the explicit fields and the choice of test.]

#block(height:97pt, width:100%)[
  #set text(size:10.5pt)
  #place(dx:0pt,dy:2pt)[#head[Fluid viscosity]]
  #place(dx:0pt,dy:32pt)[#head[Solid viscosity]]
  #place(dx:0pt,dy:62pt)[#head[Combined]]
  #for (row,vals) in ((0,($2V$, $2V+D_0/2$, $2V+D_0$)), (1,($2D_0$, $3D_0/2$, $D_0$)), (2,($2V+2D_0$, $2V+2D_0$, $2V+2D_0$))) {
    for i in range(3) {
      place(dx:100pt+120pt*i,dy:row*30pt,
        block(width:108pt,height:22pt,fill:if row == 2 {tint} else {rgb("#f7f9fa")},align(center+horizon, vals.at(i))))
    }
  }
]
#caption[Figure 1.][Three solutions for $u=0,D_0/2,D_0$ from left to right. The combined viscous power integrated over the window is the same, as are the other six entries.]

#sc(11,"What one more measurement resolves")

The indistinguishable set in Theorem 3 contains eleven constituents. It uses a prescribed gas shock, a fluid pair with drag within each cell, and four pairs of opposite shears. It holds fixed the material parameters, the cut, the background and the three numerical readings. It varies unresolved initial velocities. In particular, it gives no counterexample to uniqueness with full constituent initial data.

#slot[Arbitrary backgrounds.][The same shear extension works on any nonempty admissible background that allows these added constituents. Fix a nonnegative test of mass $V>0$ and fix $b^2+c^2=L_0$. Every deterministic procedure based only on the indicated aggregate data must incur error at least $L_0 V$ in the worst case, even with the other six entries supplied. The equal split $b^2=c^2=L_0/2$ attains this radius for the eight-vector on that family. There is no bound independent of $L_0$.]

A second experiment reads the thermal density of the tagged liquid pair at a point of time $t>0$, for example the front event itself. This is a phase-resolved measurement. Its exact value is $2+t u/V$. Suppose the reported value $y$ has absolute error at most $epsilon$.

#lead[Theorem 4. The cost of losing a phase label.][For the fixed background, window, common readings and $D_0$, the smallest worst absolute error over all eight entries from this extra report is
$ B_* = min(D_0/2, V epsilon / t). $
The decoder can always return the ledger of an actual flow in this family.]

#proof[Put $k=t/V$. If $epsilon/k>=D_0/2$, take $u=D_0/2$. Otherwise project $(y-2)/k$ onto $[0,D_0]$. Projection cannot increase the distance to a compatible value. Two ledgers at $u$ and $v$ have maximum absolute difference $abs(u-v)$. For necessity use $u=0$ and $v=2B_*$. The common reading $2+k B_*$ fits both states. Their fluid entries differ by $2B_*$, proving the lower bound for every decoder.]

#tbl((1.1fr,1fr,1fr,1.25fr),[Time],[Noise],[Sensor gain $k$],[Exact radius],
[$1/4$],[$1$],[$1/8$],[$3$],
[$1$],[$1$],[$1/2$],[$2$],
[$4$],[$1$],[$2$],[$1/2$])
#caption[Table 4.][Illustrative normalization $D_0=6$, $V=2$. The gain in this formula follows from the specific shear evolution. A general sensor need not have this time dependence.]

#sc(12,"Exact recovery criteria for any observation relation")

Let $I$ be a finite nonempty index set. A subset $P$ must be nonnegative in both truth and estimate. Let $J=I without P$ be free in sign. Fix tolerances $b_i>=0$. For a possible report $y$ let $A_y$ be the nonempty set of compatible target vectors satisfying the signs. The report includes a scalar $T$ which the estimate must reproduce exactly. For $a in A_y$, define
$ L_i (a) = cases(max(0,a_i-b_i) & i in P, a_i-b_i & i in J), quad
 U_i (a)=a_i+b_i. $

#lead[Theorem 5. One report.][There exists a sign-compliant $g$ with sum $T$ and $abs(g_i-a_i)<=b_i$ for every $a in A_y$ if and only if both conditions hold.
+ For every $i$ and every $a,a' in A_y$, $abs(a_i-a_i')<=2 b_i$.
+ For every selection of one vector $a^i in A_y$ per coordinate,
$ sum_i L_i (a^i)<=T<=sum_i U_i (a^i). $]

#proof[The first condition makes all the intervals for each coordinate intersect. Clipping is harmless here because the truths meet the signs. For a nonempty set take the supremum of each lower endpoint and the infimum of each upper endpoint. The second condition puts the total between their sums. Indeed, approximate each supremum within a common positive tolerance and send the tolerance to zero, and likewise for the infima. Interpolate the two corners to fit the sum. Necessity follows by comparing the same estimate to every choice of endpoints.]

No extremizer, topology on the state space or convexity of $A_y$ is required. The estimate need not itself be a possible truth. On an impossible report only its sum is prescribed. The Lean result chooses a function on all reports. The statement above is its nonempty single-report form.

#slot[From readings to widths.][Suppose $abs((A X)_j-y_j)<=epsilon_j$ and $abs(sum X_i-T)<=delta$. For a desired row $v$, exhibit weights $w,alpha$ with $w^top A+alpha bold(1)^top >=v^top$, with equality on $J$. Then]
$ v dot X <= w dot y + alpha T + sum_j abs(w_j)epsilon_j + abs(alpha)delta. $
Apply this to both signs of each coordinate. Theorem 1 supplies the sign constraints for nonnegative windows. The measured uncertainty in $d_r+A_x-C_r$ must still be justified. The coefficients may depend on the report.

#sc(13,"Balanced estimates under total uncertainty")

Consider *every* nonempty set $A$ of sign-compliant vectors with coordinate diameters at most $2r_i$ and sums in $[T-delta,T+delta]$. Fix $r_i,delta>=0$ but allow every real $T$. Write $r(S)=sum_(i in S)r_i$, and likewise for $b$.

#lead[Theorem 6. Universal tolerances.][The prescribed tolerances $b$ work simultaneously for all such sets if and only if the following three tests hold.
$ delta=0 quad "or" quad J != emptyset, $
$ b_i >= min(r_i,r(I)-r_i+delta) quad (i in I), $
$ b(S)>=delta+2(r(S)-max_(i in S) r_i)
 quad (emptyset != S subset.eq I, J subset.eq S). $
It suffices for necessity to test the single box $product_i [0,2r_i]$ intersected with every allowed sum interval.]

#slot[Proof of necessity.][If all signs are fixed and $delta>0$, take the zero vector with report $T=-delta$. No nonnegative estimate has that total. For the individual test put $R=r(I)-r_i$, $q=min(r_i,R+delta)$, $a=min(q,R)$. Place $2q$ at coordinate $i$ of one vector and spread $2a$ over other coordinates of another. This is possible within the box. Use $T=q+a$. Both sums are within $delta$ yet the two entries at $i$ differ by $2q$.]

For the subset test choose $k in S$ of largest $r_k$. At report $T=2r_k-delta$, for every $i in S$ the box contains
$ 2r_i e_i + 2(r_k-r_i)e_k. $
Its sum is $2r_k$. Hence the center must have $g_i>=2r_i-b_i$ simultaneously for $i in S$. Outside $S$ the estimate is nonnegative. Summing gives the required inequality.

#slot[Proof of sufficiency.][The difference at $i$ of two possible truths is bounded both by $2r_i$ and, by subtracting their other coordinates, by $2(r(I)-r_i+delta)$. This gives the first part of Theorem 5. For a diagonal selection write $v_i=a_i^i$ and keep the set $S$ of all signed entries and all nonnegative entries with $v_i>=b_i$. The clipped lower sum is $sum_(i in S)(v_i-b_i)$. Its comparison with a single row of the selection finishes the proof on the next page.]

#sc(14,"A short test and a change of regime")

If $S$ is nonempty, choose $k in S$ maximizing $r_k$. At $k$ the diagonal agrees with $a^k$. The other coordinates in $S$ cost at most twice their radii. Entries outside are nonnegative. Thus
$ sum_(i in S) v_i <= T + delta + 2(r(S)-r_k) <= T + b(S). $
For empty $S$, all coordinates are nonnegative and $delta=0$, so $T>=0$. For the upper sum use $S=I$ and compare the same way in reverse. This proves the two diagonal tests. $square.stroked.small$

#slot[Separation by thresholds.][Put $c_i=2r_i-b_i$. For every distinct threshold $z$ among the $r_i$ with $r_j<=z$ for all $j in J$, check]
$ delta + sum_(i in J) c_i + sum_(i in P, r_i<=z) max(0,c_i) <= 2z. $
The left side chooses the most demanding admissible subset below $z$. If it is empty the test follows from $delta=0$. Every other subset is covered at its own maximum width. Sorting and accumulating positive contributions takes $O(n log n)$ comparisons and a linear number of additions for $n=abs(I)$. With five constrained and three signed coordinates the 32 subset tests reduce to at most six thresholds, plus eight individual tests.

#lead[Corollary.][For equal $r_i=r$, common tolerance $b$ and $m=abs(J)>=1$, the sharp value is
$ max((delta+2(m-1)r)/m, (delta+2(n-1)r)/n). $
The bound for subset size $k$ is $2r+(delta-2r)/k$. The maximum is attained at an endpoint size. The individual tests follow from the full-set test, including $n=1$.]

#tbl((1fr,1.3fr,1.3fr,1.7fr),[$delta$],[Three signed],[All eight],[Binding size for $r=1$],
[$0$],[$4/3$],[$7/4$],[8],
[$1/2$],[$3/2$],[$29/16$],[8],
[$2$],[$2$],[$2$],[All sizes],
[$5$],[$3$],[$19/8$],[3])
#caption[Table 5.][When $delta>2r$ the signed entries alone can be forced to absorb the mismatch. With no signed entries and unrestricted real reports, positive $delta$ precludes a universal guarantee.]

#block(height:92pt,width:100%)[
  #set text(size:10pt)
  #place(dx:18pt,dy:2pt)[#head[Sharp tolerance]]
  #place(dx:18pt,dy:19pt)[Five heats, three errors]
  #place(dx:18pt,dy:36pt)[$r=1$]
  #place(dx:18pt,dy:54pt)[#text(fill:teal, weight:"bold")[All eight entries]]
  #place(dx:18pt,dy:68pt)[#text(fill:rust, weight:"bold")[Three signed entries]]
  #place(line(start:(175pt,2pt),end:(175pt,69pt),stroke:.6pt+grey))
  #place(line(start:(175pt,69pt),end:(418pt,69pt),stroke:.6pt+grey))
  #for (n,y) in ((3,7),(2,41)) {
    place(dx:159pt,dy:y*1pt-5pt,str(n))
    place(line(start:(175pt,y*1pt),end:(410pt,y*1pt),stroke:.45pt+rule))
  }
  #for (n,x) in ((0,175),(2,269),(5,410)) {
    place(dx:x*1pt-2pt,dy:72pt,str(n))
  }
  #place(dx:427pt,dy:66pt)[$delta$]
  #place(line(start:(269pt,41pt),end:(269pt,69pt),stroke:(paint:grey,thickness:.55pt,dash:"dashed")))
  #place(line(start:(175pt,49.5pt),end:(269pt,41pt),stroke:2.1pt+teal))
  #place(line(start:(269pt,41pt),end:(410pt,7pt),stroke:2.1pt+rust))
  #place(dx:266pt,dy:38pt,circle(radius:3pt,fill:ink))
]

At $delta=0$ the eight-dimensional factor $7/4$ already follows from classical geometry #refs(4). The separate input widths, output tolerances, sign mask and inexact sum specify the question here.

#sc(15,"A particular report can do better")

Intersect each lower bound with zero where required. Write the resulting box as $[l,h]$ with $l<=h$, $delta>=0$, $L=sum l_i$ and $H=sum h_i$. It intersects the slab $abs(sum x_i-T)<=delta$ exactly when $L<=T+delta$ and $H>=T-delta$. Empty input is an inconsistency.

#lead[Theorem 7. Report-specific optimum.][For a consistent box define
$ a_i=max(l_i,T-delta-H+h_i), quad z_i=min(h_i,T+delta-L+l_i). $
Both endpoints and every intermediate value are attained in coordinate $i$. Define $p_i=z_i-b_i$, clipping at zero on $P$, and $q_i=a_i+b_i$. A balanced center with tolerances $b_i$ exists exactly when
$ p<=q, quad sum_i p_i<=T<=sum_i q_i. $]

#proof[Fix one coordinate. The possible sums of all others fill the interval between their two corner sums by linear interpolation. Intersecting with the remaining total slab gives precisely $[a_i,z_i]$. The worst deviations from a proposed center occur at these endpoints. Intersect all the center constraints and interpolate once more, now between $p$ and $q$, to reach $T$. Equal corner sums already give a solution.]

When $J$ is nonempty the smallest common tolerance is the maximum of
$ max_i (z_i-a_i)/2, quad (T-sum_i a_i)/n, quad
max_(J subset.eq S subset.eq I) (sum_(i in S) z_i-T)/abs(S). $
The last condition follows by expanding the clipped lower sum. For fixed cardinality take all signed entries and the largest remaining $z_i$. Equivalently check the superlevel sets together with all signed entries. When $J$ is empty the output requires $T>=0$. For such reports the same calculation uses nonempty $S$ in the maximum. The test here sorts marginal endpoints. Theorem 6 checks a universal guarantee by sorting input radii.

#slot[Eight-component example.][Let $l=(1,0,0,0,0,-1,-1,-1)$, $h=l+2 bold(1)$, $T=1$ and $delta=1/2$. The universal error is $29/16$. For this report the exact optimum is $13/8$. A center attaining it is]
$ (11,3,3,3,3,-5,-5,-5)/8. $
Its components sum to one. For any common tolerance, summing the eight lower requirements gives $1>=14-8 b$ and forces $b>=13/8$. This example shows why using only the diameters can waste information.

#sc(16,"A measurement-only CAE check")

We also ran KASUMI's curved three-phase arc example, preset 0. This is the earlier comparison protocol of WP 36 and WP 40. It supplies a second use of the recovery theorem, separate from the construction of Section 10. Two thermal measurements and three comparison runs were saved. The reconstruction takes only that five-row CSV and the target grid of four layers, eight steps and two sweeps. The duration is $1/20$.

#slot[Forming the sum.][The flat reading covers the sum of the five heats. The comparison protocol encloses the sum of the three numerical entries. Add the flat reading to the midpoint of this increment interval and add its error to the interval radius. Retain the outward decimal endpoints of the eight joint intervals. This gives]
$ T=0.89174219604731134965, quad delta=1.0006871704767992 times 10^(-8). $
The sum of independently exported centers minus $T$ is $1.281 times 10^(-17)$. The balanced estimate has zero discrepancy in rational arithmetic.

#tbl((1.35fr,1.6fr,1.6fr),[Channel],[Balanced estimate],[Worst error],
  [Shock],[$0.2514881391$],[$1.66666669 times 10^(-8)$],
  [Drag],[$0.4785272788$],[$2.04715685 times 10^(-10)$],
  [Fluid viscosity],[$0.01489932886$],[$6.12698415 times 10^(-10)$],
  [Solid viscosity],[$0.1010360738$],[$1.40000001 times 10^(-9)$],
  [Slip],[$0.04469798658$],[$8.26666680 times 10^(-9)$],
  [Space],[$-0.0004583289639$],[$6.44842486 times 10^(-12)$],
  [Time],[$0.001569276741$],[$2.21646288 times 10^(-12)$],
  [Iteration],[$-0.00001755881578$],[$7.51180501 times 10^(-15)$])
#caption[Table 6.][Values displayed to nearest for readability. Errors describe the exact rational center in the certificate. Reusing the printed approximations requires a separate rounding allowance.]

#lead[Checked numerical claim.][The shock interval forces a common tolerance of at least $166666669/10^16$. The rational estimate attains that value. Lean checks feasibility, the sum, the eight worst errors and their attainability, and optimality for this box intersected with this slab.]

The result concerns an outer information set. Correlations omitted from the box could improve it. The numerical certificate starts at the stated intervals. It does not verify the CSV parser, the derivation of the input intervals or a physical instrument.

#sc(17,"Relation to earlier results")

#slot[Continuum mechanics.][The wave term uses the established subtraction of adiabatic compression #refs(1). The source-free deformation jump relation appears in elastic vortex-sheet theory #refs(2). A model with separate material labels and sliding interfaces requires appropriate closure, as illustrated by Barton and Drikakis #refs(5). Bothe derives more general interfacial balances with surface mass #refs(6). Roubíček treats existence in a different multipolar, quasistatic setting #refs(7). For slip we impose a massless material sheet with normal surface force and prove an implication from specified local laws.]

Bothe and Dreyer #refs(14) derive constituent and summed thermal balances, including work by interaction forces. Their fluid model also uses pairwise friction. Ferrari and coauthors #refs(15) give a unified multiphase framework with both viscous fluids and elastoplastic solids. Neither construction is assumed here. Our observations sum currents of co-located constituents and retain all their space-time components. We ask which heating integrals these data determine.

The distinction between physical and numerical dissipation has a substantial history. Schranner and coauthors quantify local numerical dissipation in physical space #refs(8). A posteriori estimates for solution errors, for example #refs(9), have additional stability and equation hypotheses. Our result for approximate fields concerns the tested heat residual. For rough limits the distinction between limiting currents and products of limiting fields is essential #refs(3).

#slot[Recovery.][Berdyshev's relative Jung theorem #refs(4) bounds the ratio of an internal covering radius to diameter by $(n-1)/n$ in $ell_infinity^n$. At $delta=0$, taking the closed convex hull preserves the required signs, diameter and sum. Thus the equal-width constant $2(n-1)/n$ follows directly. The coordinate spikes $2r e_i$ show sharpness.]

Ivanov and Pichugov #refs(10) consider different norms for diameter and radius. For positive widths and no sign constraints one can view the exact-total question on the zero-sum hyperplane in two weighted maximum norms. With $b=r$ our full-set test then reduces to $sum_i r_i <= 2 max_i r_i$, consistent with the characterization of injective hyperplanes #refs(11). Interval probabilities #refs(12) and computational optimal recovery #refs(13) are related to the fixed-report calculation.

#slot[What is being put forward.][We propose three results for comparison. These are equality of six families of currents despite a change in the heating split, the exact effect of extra sensors, and the complete tolerance region for uncertain totals and mixed sign constraints. Sections 18–21 give two interaction laws. Sections 22–24 extend the test to constituent selection on the moving partitions of WP 29. We make no priority claim. A formal proof establishes the implications in the model. It cannot establish that no earlier work obtained an equivalent theorem.]

#sc(18,"A mixture with drag between every pair")

The previous obstruction adds constituents that are mechanically independent. Is this independence essential to the hidden allocation? Consider a second experiment. Keep the four pairs of Section 8 and assign one member of the zero-modulus pair to gas and one to liquid. Both use the same barotropic pressure law. Fix *any* strictly positive $C^1$ drag profile $kappa(y)$, with $y=x_2$, and a number $mu_0>0$. Set
$ mu(y)=mu_0+integral_0^y 2 s kappa(s) dif s, quad P(y)=mu(y)+2 kappa(y)y^2. $
The integral is nonnegative on either side of zero. The viscosity is chosen for this drag profile. They cannot be prescribed independently in this construction.

#slot[Constitutive choices.][For constituent $i$ of signed shear rate $a_i$ and velocity $v_i=(U+a_i y,0,0)$ retain the deformation, pressure, density, stored energy and zero conductive flux. Replace the stress, transfer force, input and thermal energy by]
$ tau_i=mu(y)(L_i+L_i^top), quad R_(i j)=kappa(y)/4 (v_j-v_i), $
$ f_i=sum_j R_(i j), quad h_i=U f_(i 1), quad e_i=1+t a_i^2 P(y). $
The mean velocity is $(U,0,0)$. Each pair coefficient is positive. The signed supplies sum to zero and vanish individually when $U=0$. Thermal energy is positive for $t>=0$.

#lead[Theorem 8. Interacting carriers.][Fix the profile and all material assignments. The fields satisfy the bulk equations. All six summed currents and the total drag density agree for any two choices with the same $U$ and $L_0=b^2+c^2$. The fluid and solid viscous powers are $2b^2 mu$ and $(2b^2+4c^2)mu$.]

#proof[The axial force is $-2 kappa(y)a_i y$. The extra term in the divergence of the momentum current is $-a_i mu'(y)$, exactly that force. The viscous power is $mu a_i^2$ and $h_i-v_i dot f_i=2 kappa a_i^2 y^2$. Their sum gives the material thermal rate, so Lemma 1 applies. The total drag density is $8 L_0 kappa y^2$. Changes to the observed currents are polynomials of degree at most three in each rate, independent of the modulus and zero at rate zero. Pairing opposite rates leaves only a multiple of $a_i^2$. Apply Lemma 3.]

#mini[The force law is fixed, while its individual values change. An instrument that resolved all the pair forces would see more than our observation. The eight carriers interact with one another. In the next experiment they still exert no force on the separate shock and sliding pair.]

#sc(19,"What any array of thermal sensors can resolve")

Join the carriers of Section 18 with $U=M$ to the shock and two sliding fluids of Section 10. Use the same nonnegative test. Write $V=integral phi$, $W=integral mu(y) phi>0$. For fixed $D>0$ choose, for each $0<=u<=D$,
$ b^2=(D+u)/(2W), quad c^2=(2D-u)/(2W). $
Choose both roots positive. All five heats are positive and the six aggregate currents agree. The only varying entries are
$ V_f=2V+D+u, quad V_s=5D-u. $
For either zero-modulus carrier paired with the opposite rate in the last pair, the drag work density is $kappa(y)b^2 y^2$. Its integral is strictly positive since $phi>0$ near the front event, including points with $y!=0$. The formal example checks these two edges. All sixteen opposite-sign pairs have positive tested work by the same calculation. Some equal-velocity pairs have zero work.

#slot[Extra data.][At any points indexed by a set $J$ with nonnegative times, observe the sum of the thermal densities of the two zero-modulus carriers. The true readings and allowed reported values are]
$ s_j (u)=2+g_j (D+u), quad g_j=t_j P(y_j)/W, quad abs(z_j-s_j (u))<=epsilon_j. $
The error set is the product of these intervals, with $epsilon_j>=0$. The other six entries and background are fixed.

#lead[Theorem 9. Arbitrary sensor arrays.][There exists a decoder of all eight entries with worst absolute error at most $B$ if and only if
$ forall d in [0,D], quad (forall j in J, g_j d<=2 epsilon_j) ==> d<=2 B. $
This includes infinite arrays and the empty set. Equivalently, the minimax radius is $min(D/2, inf_(j : g_j>0) epsilon_j / g_j)$, with an empty infimum interpreted as positive infinity.]

#proof[For necessity, report the midpoint of the two reading vectors at $0,d$. Both are possible under the premise. Their fluid entries differ by $d$. Conversely, let $A$ be the nonempty set of compatible parameters for a report. Every pair in $A$ differs by at most $2B$, since each reading differs by at most twice its error. Return the vector at $max(0,sup A-B)$. This parameter lies in $[0,D]$ and is within $B$ of every member of $A$. The maximum difference of the eight entries is the parameter difference. The selected parameter need not reproduce the readings.]

#mini[The code checks the quantified criterion. The infimum formula follows by taking the largest admissible separation. No inference about a general temperature probe or correlated noise is made.]

#sc(20,"Coupling all eleven constituents")

Return to Section 10. We now add drag between *all* pairs, including the shock gas. This third model allows a normal reaction stress. It is separate from the variable-viscosity model in Section 18. Write $r=x_1-s t$, $w_i=v_i dot e_1$, $s=M-Q$. In each cell $partial_1 w_i=0$. Choose any positive $C^1$ function $k(t,x_2,x_3)$, common to the two sides. Select one sliding constituent $l$, gaseous on the minus side and liquid on the plus side.

#slot[Additional interaction.][For $n$ constituents put]
$ Delta R_(i j)=k(w_j-w_i)e_1, quad f_i^*=k sum_j (w_j-w_i), $
$ Omega=-sum_i w_i f_i^*=k/2 sum_(i,j) (w_i-w_j)^2, quad H_i=delta_(i l) Omega. $
Add $w_i f_i^*+H_i$ to the total energy supply. The new forces sum to zero and so do the added supplies. Preserve velocities and thermal energies by setting
$ Delta tau_i=-r f_i^* e_1 e_1^top, quad Delta q_i=r H_i e_1. $

#lead[Lemma 4. Axial coupling.][This operation preserves the local equations, transmission laws, kinematic compatibility and weak balance of any admissible flow with $C^1$ axial velocities independent of $x_1$ and cuts on $r=0$. Bulk drag increases by $Omega$. The other seven entries agree with their pre-coupling values for the same three numerical readings.]

#proof[The new axial momentum flux has derivative $f_i^* e_1$. The energy flux correction is $r(w_i f_i^*+H_i)e_1$ and its divergence is the added supply. All trace corrections vanish. The stress correction contributes $-r f_i^* partial_1 w_i=0$ to strain power. Each pair gains $k(w_j-w_i)^2$ in relative work. The thermal density is unchanged. The added volume term is integrable against the compact test.]

For the receiver the resulting conductive flux in each open cell is $-(1+2 abs(r)Omega)nabla_x e_l$, with positive multiplier. This relates the flux to specific thermal energy. We do not derive a temperature law from it.

#slot[Energy bookkeeping.][On summing over the labels, the change in conductive flux is canceled in the total energy current by the stress work. In the thermal current the change survives. The increase in tested drag is balanced by an equal increase in thermal outflow, with unchanged storage and compression.]

#mini[The reaction is a special closure. It can carry energy through the boundary of a window even with zero strain power. We calculate that power here. A general workless-reaction assumption in dissipative mechanics requires care #refs(16).]

#sc(21,"A connected family with the same observations")

Use the eleven fields, test and amplitudes of Theorem 3 with the interaction of Section 20. The laboratory Mach number $M>=0$, normal Mach number relative to the shock $Q>1$, incident tangential vorticity, event time $t>0$ and interval width $D_0>0$ are free as in Sections 9–10.

#lead[Theorem 10. Connected ambiguity.][For every such choice and every allowed $k$, the conclusions of Theorem 3 hold after coupling. The tested drag strictly increases. At each point of each cell, any two labels are linked by at most two edges with strictly positive *additional* dissipative work. Across the resulting family the geometry, phase tags, transmission modes, stored energies as functions of deformation, densities, pressures and even the individual conductive fluxes agree.]

#proof[The shock gas has axial speed strictly above $s$ on either side and the receiver has speed $s$. Equal-speed labels can use one of these two labels as an intermediate. This gives connectivity and $Omega>0$ everywhere. Its integral against the common test is positive. For the eight shears, the two speed moments are
$ sum w_i=8 M, quad sum w_i^2=8 M^2+4(b^2+c^2)x_2^2. $
Thus $Omega=k(n sum w_i^2-(sum w_i)^2)$ for the entire mixture is independent of $u$. The changes in summed momentum and total energy currents cancel. The summed spatial thermal flux changes by the same $r Omega e_1$ at every allocation. The remaining currents and the sensor of Section 11 are unchanged by the operation.]

#lead[Theorem 11. Any extra report.][Let $A_y subset.eq [0,D_0]$ be the set of parameters compatible with report $y$, with an arbitrary relation between reports and parameters. An estimator of the eight entries with uniform error $B>=0$ exists exactly when $abs(u-v)<=2 B$ for every $u,v in A_y$ and every $y$. One can return the ledger of a member of this family.]

#proof[The maximum coordinate distance is $abs(u-v)$, attained in the fluid entry. Necessity follows by the triangle inequality. For a nonempty set use $sup A_y-B$ clipped to the parameter interval. This lies within $B$ of every candidate. It need not belong to $A_y$. For $A_y=\{0,D_0\}$, only the midpoint can achieve $D_0/2$ in the fluid entry. The sharp bounds are $D_0/2$ for the common data and $min(D_0/2,epsilon V/t)$ with the tagged liquid reading of Section 11.]

#mini[Individual forces, supplies and initial velocities may differ. The shock and slip still share a plane. This is a counterexample for aggregate observations under the specified closure, with no claim of nonuniqueness for fixed initial data.]

#sc(22,"Measuring constituents across moving interfaces")

Return to the general setting of Sections 2–5. A sensor may select a constituent, combine signed channels or follow a phase whose labels change at a cut. Let $a_i$ be arbitrary scalar weights with $C^1$ extensions on each cell. Their traces can jump. For one of the currents $J_i$ write $d_i=D J_i$ in the bulk, $F_i=N dot J_i$ on each face and $j_i=[F_i]$. Denote a two-sided arithmetic mean by a bar.

#lead[Theorem 12. Selected equations.][For all seventeen equations and the thermal equation, the weak action on $sum_i a_i J_i$ equals the volume and sheet integrals against $phi$ of the following densities, respectively,
$ sum_i (a_i d_i+J_i dot nabla_(t,x) a_i), quad
sum_i (overline(a)_i j_i + [a_i] overline(F)_i). $
Each combined density is integrable against the test. For a single fixed label the rule recovers its constituent momentum and total energy balances with bulk sources $f_i,h_i$ and the prescribed surface force and work with the signs of Section 5.]

#proof[Form the selected current within each cell before applying the scalar formula in Section 5. Use the product rule for its divergence and $[a F]=overline(a)[F]+[a]overline(F)$ on the cut #refs(17). Integrability follows from compact testing of the current derivatives and the finite variation integrals of Section 5. It is not required separately for every summand. Substitute the constituent bulk equations and transmission laws.]

#slot[How labels enter the heat equation.][Allocate half the dissipative power of each pair to each endpoint as an accounting convention. Write]
$ D_i=1/2 sum_j (v_j-v_i) dot R_(i j), quad E_i=h_i-v_i dot f_i-D_i. $
Then $D_i>=0$, $sum_i D_i=D_"drag"$ and $sum_i E_i=0$. The thermal volume source for one constituent is $-p_i #trc L_i + tau_i:L_i + D_i+E_i$. The sheet term is the sum of reference compression, shock heating and slip heating for that label.

#slot[Example.][Suppose a label crosses a sheet with common nonzero flux $F_i$ and a sensor retains this label only on the plus side. Its physical flux jump is zero. The two sensor traces are zero and one, respectively. The measured sheet contribution is precisely $F_i$. In particular, a phase change in the list of measured labels can affect even a mass balance.]

#mini[The signed exchange $E_i$ can survive selection. Even if the unweighted mass, Piola or deformation jump vanishes, changing the selection at a front leaves the term with $[a_i]$. A phase measurement can therefore have a source at a transparent sheet.]

#sc(23,"Conservative exchange and a tested error bound")

Suppose the estimated exchange $hat(E)$ sums to zero and $abs(E_i-hat(E)_i)<=r_i$. At one point define $C(z)=sum_i r_i abs(a_i-z)$. All weights and widths in this section may vary in space and time.

#lead[Theorem 13. Exchange radius.][Over the entire error box subject to conservation, the smallest worst absolute error in the selected exchange is $min_z C(z)$. For the indicator of a label set $S$ the answer is
$ min(sum_(i in S) r_i, sum_(i in I without S) r_i). $]

#proof[For a zero-sum error $v$, subtract $z$ from every coefficient in $sum_i a_i v_i$. The absolute value is at most $C(z)$. Choose a weighted median $z$ of $a_i$ with weights $r_i$ #refs(18). Let $L,U,T$ be the weights below, above and tied at $z$. Use errors $-r_i$ below and $+r_i$ above. On ties take $r_i (L-U)/T$ when $T>0$, zero otherwise. The median condition $abs(L-U)<=T$ makes this feasible and the bound is attained. Negation attains the other endpoint. For an indicator choose the heavier of the two levels.]

#slot[Theorem 14. A computable allowance.][For a reconstruction as in Section 7, predict the two densities of Theorem 12 for the thermal current using $hat(E)$ and the prescribed thermal jump. Retain the gradient and jump of the weights using the reconstructed currents. Call the weak thermal action minus this tested prediction $B_a$. Suppose each residual is bounded in magnitude by $epsilon_(i l)$ and each thermal jump defect by $beta_i$. With residual coefficients $c_(i l)$ as in Section 7, for any $z$,]
$ abs(B_a) <= sum_C integral_C abs(phi) (sum_i abs(a_i) sum_l abs(c_(i l)) epsilon_(i l)+C(z))
 + integral abs(phi) sum_i abs(overline(a)_i) beta_i dif mu. $

#proof[The selection corrections cancel when subtracting the prediction. Apply Lemma 1 in each cell. Bound the conservative exchange by Theorem 13 and the jump defects by the absolute mean weights. Integrate using the triangle inequality, assuming integrability of the predictions and allowances.]

#slot[Four labels.][With $a=(1,0,1,0)$ and $r=(4,2,3,1)$ the selected widths sum to seven and their complement to three. The exchange errors $(12/7,-2,9/7,-1)$ sum to zero and attain three in the selected labels. The #mono[exchange] operation of #mono[general.py] returns both a median and an attaining vector using rational arithmetic.]

#mini[Sharpness is pointwise for the exchange error box. A particular flow may restrict the errors further. This certifies a tested balance discrepancy. It gives no error estimate for the position of a shock or the complete solution field.]

#sc(24,"From moving graph arrangements to the full system")

The geometric assumption in Section 5 can be discharged for many intersecting graphs. Use the finite binary trees of WP 29. Take any open space-time domain $U$. At a node split by $ell=x_j-h(t,x_l,x_m)$, with any spatial axis $j$ and any globally $C^1$ height. Select the left child on $ell<=0$ and the right child otherwise. Leaves use a finite label set. A cell is the part of $U$ selecting a given label. Labels can repeat.

#slot[Visible surfaces.][At a node reached on an open set $A$, keep the part of the graph in $A$ with measure $abs(nabla_x ell)$ times parameter volume. Send the children to $A inter \{ell<0\}$ and $A inter \{ell>0\}$. The two neighboring labels are the limiting leaves along the two graph-coordinate directions almost everywhere on the chart. Use the spatial Jacobian of Section 5.]

#lead[Theorem 15. Finite arrangements.][The scalar integration formula of Section 5 holds for this construction. The cells cover the domain uniquely. Almost everywhere on each measured chart the normal has length one. Any differentiable path remaining on that chart with time component advancing at unit speed has the stated normal velocity. The local volume equations and transmission laws on the visible faces therefore imply Theorem 12. With a nonnegative test and the integrability assumptions, they also give the five signs and eight-entry identity of Section 6.]

#proof[WP 29 supplies the outer traces and distributional identity for a tree, with density per graph parameter volume. Put the chart measures on pairs of a node and a parameter. At each split add the two clipped descendant measures and the node measure. Multiplying the normalized jump by the spatial Jacobian recovers the parameter density. Induction identifies the resulting integral with the recursive surface account.

For each coordinate $k$ take a current with the single component $psi_C$ in slot $k$. Choose a compactly supported test equal to one on the finite union of their supports inside $U$. The product rule combines the volume term and the test derivative into $partial_k psi_C$. Partition that integral by selected cell. This gives the scalar formula, so all the current identities apply.]

#slot[Orientation.][At any face event we may interchange the two labels and reverse both normal and speed. The two signs in $N_k [psi]$ cancel. All constituents share this choice. Wave transmission still requires nonnegative relative mass flux in the chosen direction. Piola and deformation jumps remain as sources unless compatibility holds.]

#mini[Crossings and shared patches do not require a transversality condition. A repeated sheet is counted at the outer cut using its actual neighbors. We assume global $C^1$ current extensions per label and no separate lower-dimensional junction source. The construction assigns no unique velocity to an intersection. The surfaces and local fields are supplied. The theorem does not solve for their motion.]

#sc(25,"Verification map")

#set par(leading:7pt,spacing:9pt)
#set text(size:11.5pt)

The main development uses #mono[Kasumi.General] under #mono[research/proofs/formal]. The table omits the file prefix #mono[General]. The full mappings in #mono[records/general/claims.tsv] and #mono[examples.tsv] list each new named result once, including supporting lemmas.

#tbl((.65fr,1.6fr,1.65fr),[Section],[Modules or families],[Selected results],
  [2–3],[BulkFlux, Bulk, Network, Face, Trace],[#mono[residual, laws_of_heat, local_heat, mechanical]],
  [4],[Contact],[#mono[required, locked_velocity, solid_fluid_source]],
  [5],[Cut, Graph, Distribution],[#mono[diffuse_variation, realization, distribute]],
  [5–6],[System, Weak, Heat, Conservative],[#mono[weak_system, five_heat, eight_balance]],
  [7],[BulkBounds, Defect, Allowance, Compact, Limit],[#mono[defect_work, tested_bound, convergence]],
  [8],[Shear, Hidden],[#mono[same_iff, joint_range, optimal]],
  [8–11],[Overlay, Ambiguity, Radius, Obstruction, Join],[#mono[radial_minimax, witnesses, impossibility]],
  [9–10],[Shock, Slide, Active],[#mono[prescribed, detected_slip, all_positive]],
  [10–11],[Fibre, Sensor],[#mono[continuum, minimax]],
  [12],[Recovery, Dual, Certification],[#mono[guarded_iff, separation_iff, measured]],
  [13–14],[RecoveryBudget, RecoveryNoisy, Sweep, Uniform],[#mono[noisy_sections_iff, full_test, sharp_eight]],
  [15],[SlabRange, SlabCenter, Slab],[#mono[attained_iff, reconstruct_iff, scan_iff]])
#caption[Table 7.][Module families include companion files. Reuse of previous local mathematical infrastructure is included in the import closure.]

#slot[Replay.][Run #mono[python3 -B verify.py general] from the research directory with the pinned Lean 4.19.0 and mathlib environment. The main proof has 64 new modules and 490 named results. Its 101-module closure has 876 named theorems and lemmas. The kernel replay agrees with the audit on 1,681 theorems, including generated declarations. Only propositional extensionality, quotient soundness and classical choice occur in the axiom audit.]

Run #mono[python3 -B verify_example.py] with one of the following arguments. Each example is rebuilt with its imports. Counts in the last column include dependencies and overlap across rows.

#tbl((1.45fr,1fr,1.1fr,1.4fr),[Example],[Section],[New results],[Kernel theorems],
[#mono[general_arc]],[16],[9],[167],
[#mono[general_drag]],[18–19],[45],[1,548],
[#mono[general_link]],[20–21],[70],[1,577],
[#mono[general_mask]],[22–24],[52],[1,341])
#caption[Table 8.][The last file includes #mono[Window.certificate] and #mono[Arrangement.coupled] under #mono[Kasumi.General].]

#mini[AI tools assisted the research, software, formalization and writing. Human review of model choice, interpretation and the literature remains necessary.]

#sc(26,"References")

#set par(leading:6.5pt,spacing:7.4pt)
#set text(size:11pt)
#let ref(no,body) = block(above:11pt, below:11pt, width:100%,
  grid(columns:(25pt,1fr),[#head("[" + str(no) + "]")],[#body]))
#ref(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones. #link("https://arxiv.org/pdf/astro-ph/0305164#page=9")[Cosmological shock waves and their role in the large scale structure of the universe]. 2003. See the thermal flux in Eq. (3).]
#ref(2)[R. M. Chen, J. Hu and D. Wang. #link("https://arxiv.org/pdf/1509.02611#page=5")[Linear stability of compressible vortex sheets in two-dimensional elastodynamics]. Equations (2.3)–(2.5), arXiv 1509.02611.]
#ref(3)[G. L. Eyink and T. D. Drivas. #link("https://doi.org/10.1103/PhysRevX.8.011022")[Cascades and dissipative anomalies in compressible fluid turbulence]. _Physical Review X_ 8, 011022, 2018.]
#ref(4)[S. V. Berdyshev. #link("https://www.mathnet.ru/php/archive.phtml?jrnid=timm&option_lang=eng&paperid=469&wshow=paper")[The relative Jung constant in the space $ell_infinity^n$]. _Trudy Inst. Mat. i Mekh. UrO RAN_ 5, 97–103, 1998. See the theorem on p. 99.]
#ref(5)[P. T. Barton and D. Drikakis. #link("https://doi.org/10.1016/j.jcp.2010.04.012")[An Eulerian method for multi-component problems in non-linear elasticity with sliding interfaces]. _Journal of Computational Physics_, 2010.]
#ref(6)[D. Bothe. #link("https://arxiv.org/abs/2010.05989")[Sharp-interface continuum thermodynamics of multicomponent fluid systems with interfacial mass]. See the interfacial internal energy balance in Eq. (49).]
#ref(7)[T. Roubíček. #link("https://arxiv.org/abs/2205.10814")[Interaction of finitely-strained viscoelastic multipolar solids and fluids by an Eulerian approach]. See Proposition 4.3.]
#ref(8)[F. S. Schranner and coauthors. #link("https://doi.org/10.1016/j.compfluid.2015.02.011")[Assessing the numerical dissipation rate and viscosity in numerical simulations of fluid flows]. _Computers & Fluids_ 114, 84–97, 2015.]
#ref(9)[J. Giesselmann and A. Sikstel. #link("https://arxiv.org/abs/2305.01340")[A-posteriori error estimates for systems of hyperbolic conservation laws]. arXiv 2305.01340.]
#ref(10)[V. I. Ivanov and S. A. Pichugov. #link("https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=3350&wshow=paper")[Jung constants of the $ell_p^n$ spaces]. _Math. Notes_ 48, 997–1004, 1990.]
#ref(11)[M. Pavón. #link("https://arxiv.org/pdf/1410.7306#page=5")[Injective convex polyhedra]. Theorem 2.2, arXiv 1410.7306.]
#ref(12)[L. M. de Campos, J. F. Huete and S. Moral. #link("https://doi.org/10.1142/S0218488594000146")[Probability intervals]. 1994.]
#ref(13)[M. Ettehad and S. Foucart. #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery. Dealing with observation errors]. arXiv 2004.00192.]
#ref(14)[D. Bothe and W. Dreyer. #link("https://arxiv.org/pdf/1401.5991#page=8")[Continuum thermodynamics of chemically reacting fluid mixtures]. Equations (20)–(22) and (98)–(99), arXiv 1401.5991.]
#ref(15)[D. Ferrari, I. Peshkov, E. Romenski and M. Dumbser. #link("https://arxiv.org/abs/2403.19298")[A unified SHTC multiphase model of continuum mechanics]. arXiv 2403.19298.]
#ref(16)[K. R. Rajagopal and G. Saccomandi. #link("https://ftp.gwdg.de/pub/EMIS/journals/HOA/DENM/Volume2006/18572.pdf")[On internal constraints in continuum mechanics]. 2006, article 18572.]
#ref(17)[S. Rhebergen, O. Bokhove and J. J. W. van der Vegt. #link("https://research.utwente.nl/files/5099961/twoFluidSTDGFEM.pdf#page=10")[Discontinuous Galerkin finite element method for shallow two-phase flows]. Eq. (3).]
#ref(18)[M. Babaioff, M. Feldman and M. Tennenholtz. #link("https://theory.epfl.ch/moranfe/Publications/ITCS2015.pdf")[Mechanism design with strategic mediators]. Observation 2.2, 2015.]
