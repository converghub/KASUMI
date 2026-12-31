#import "style.typ": *
#show: paper.with(
  id: "WP 48",
  title: "Recovering thermal histories at a shock from one entropy field",
  short: "Entropy and identification at a moving shock",
  date: "31 December 2026",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let tbl(cols,..xs) = tight(text(size:10.6pt,table(columns:cols,inset:(x:5pt,y:6pt),..xs)))
#let refs(..xs) = text(fill:teal, size:9pt, "["+xs.pos().map(str).join(", ")+"]")
#let verified(..xs) = block(above:10pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(xs.pos().join("  /  "))
])
#let bar(y,x1,x2,color) = place(top+left,dx:x1,dy:y,rect(width:x2 - x1,height:7pt,fill:color,stroke:none))
#let tag(x,y,s,ink:grey) = place(top+left,dx:x,dy:y,text(size:10.5pt,fill:ink,s))
#set text(size:13.1pt)
#set par(leading:11.5pt,spacing:12pt)
#show math.equation: set text(size:12.25pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)

#label[Abstract] \
In a connected gas, liquid and solid mixture, two positive solutions can share all the constituent data at the initial time and lateral wall, all aggregate balance currents and every term of an eight-part heat budget. Both produce entropy strictly. We classify the ambiguity along material paths and show how a scalar measurement changes the answer. A noisy final entropy field determines sharp bounds for the entire earlier thermal history. The lower bound holds even for estimators using the full spatial record. We formalize these statements in Lean 4.

= 1#h(.65em)What information is missing?

Consider a liquid and a deforming solid in a flow with an actual gas shock. Both move with the same velocity. A unit of excess energy can remain in the hot solid or pass in part to the liquid. The energy conservation law sees their sum. The entropy density also sees how far apart the two temperatures are.

#lead[Main result.][For the prescribed mechanics and the exchange law in §5, forward uniqueness holds precisely for $0 < delta <= 1/4$ within the parameter range $[0,1/4]$. At zero, even strict production of total entropy permits a continuum of thermal states. A single final *spatial field* of total entropy density then determines every earlier physical state in this class.]

#tbl((1.25fr,1.7fr),
 [*Given information*],[*Conclusion at $delta = 0$*],
 [Heat budget and summed currents],[At the shock event the transfer can be any number in $[0,1/64]$.],
 [A single admissible estimate],[The smallest simultaneous error in energy and power is $(sqrt(5)-1)/2$ of their respective widths.],
 [Final entropy with error $eta$],[The exact worst error in transferred energy is the inverse interval half-width in §14.])

The front, loads, conduction and mechanical motion are specified. The unknowns are two thermal fields and the supplies they induce. We do not infer a general moving interface from an entropy image.

#sc(2,"The constituent equations")

Write $x=(t,x_1,x_2,x_3)$ and use nondimensional variables. A constituent has density $rho$, velocity $v$, specific internal energy $e$, conductive flux $q$, pressure $p$, deformation $F$, stored energy $W(F)$ and additional stress $tau$. Its Cauchy stress and total specific energy are
$ S=-p I+tau+rho W_F F^top, quad E=e+W(F)+abs(v)^2/2. $
For each component, let $f$ be its resultant force and $h$ its total energy supply. Inside each cell we require the following seventeen scalar equations. Spatial indices run from one to three and repeated spatial indices are summed.
$ partial_t rho + partial_j (rho v_j) &= 0, \
  partial_t (rho v_i) + partial_j (rho v_i v_j-S_(i j)) &= f_i, \
  partial_t (rho E)+partial_j (rho E v_j + q_j - v_i S_(i j)) &= h, \
  partial_j (rho F_(j a)) &= 0, \
  partial_t (rho F_(i a))+partial_j (rho F_(i a) v_j - rho F_(j a) v_i) &= 0. $

#slot[Interfaces.][Each finite cell has smooth current extensions. Its first variation is represented by a shared surface measure, normal, speed and two trace maps. A constituent either passes through with matching traces, obeys the compressive wave laws, or satisfies the material contact laws. The same surface can carry different modes. Bulk identities hold almost everywhere. The interface laws hold almost everywhere for the surface measure.]

#slot[Heat.][Pair forces are antisymmetric, their relative work is dissipative, and the supplies sum to zero. Each viscous loss is nonnegative. Summing the internal energy identities gives five irreversible contributions. Using any common test window and three supplied readings $d_s,d_t,d_f$ gives]
$ H_"shock"+H_"drag"+H_"fluid"+H_"solid"+H_"slip"
    + (d_s-G)+(d_t-d_s)+(d_f-d_t) = d_f+O-C. $
Here $G,O,C$ are the tested storage, outflow and reversible compression. The last three differences compare spatial, temporal and stopped computations. Their interpretation requires compatible readings. WP 42 proves the underlying identity. We track which fields it can distinguish.

#verified("balance_rows","interior_iff","surface_heat","universal")

#sc(3,"A shock, two sliding fluids and eight shears")

Choose a laboratory Mach number $M>=0$, a relative Mach number $Q>1$ and tangential vorticity parameters $Y,Z$ freely. Let $s=M-Q$, $D=x_1-s t$, $r=3 Q^2/(Q^2+2)$ and $f=exp((-Z x_2+Y x_3)/Q)$. The moving plane $D=0$ separates two open cells.

#slot[Gas.][Use $rho=r_i/f^2$, $v=(s+u_i f,0,0)$, $e=h_i f^2$ and $p=r_i h_i$. The upstream constants are $(1,Q,1/2)$, the downstream constants are $(r,Q/r,(3r-1)Q^2/(4r^2))$. On the axis of the front the laboratory and relative Mach numbers are $M$ and $Q$. The one-sided curls there are $(0,Y,Z)$ and $(0,Y/r,Z/r)$. The shock heat per unit area there is $(r-1)^3 Q^3/(4r^2)$. This exact family resolves arbitrary transverse vorticity at the event. It does not describe an arbitrary incident vortex.]

#slot[Moving matter.][Two sliding fluids have axial velocity $s$ and transverse velocities $D+o_i ± exp(-2t)$, where the offset $o_i$ is $-1/2$ or $1/2$ on the respective sides. Four pairs of unit-density shears have stiffnesses $0,1,1,2$ and paired slopes $± b,± a,± a,± b$, with $a,b>=0$. The positive-slope members of the first and last pairs are the selected liquid and solid. The latter has the material placement]
$ chi(t,L)=(L_1+(M+b L_2)t,L_2,L_3). $
Its gradient is the field $F=I+b t e_1 e_2^top$ and $det F=1$. It deforms when $b t>0$.

#slot[Connection.][For axial velocities $U_i$, add the pair force $(U_j-U_i)e_1$. If $f_i$ is its resultant axial component, deposit $-sum_i U_i f_i$ in one slider and zero in the others, denoting the deposits by $h_i^+$. Add $-D f_i$ to the axial normal stress, $D h_i^+$ to the axial heat flux and $U_i f_i+h_i^+$ to the supply. These corrections preserve the field equations. The graph of strict gains in relative pair dissipation has paths of length at most two.]

#block(width:100%, height:110pt,[
  #place(top+left,dx:14pt,dy:6pt,line(start:(0pt,0pt),end:(403pt,0pt),stroke:rule+.5pt))
  #place(top+left,dx:14pt,dy:36pt,line(start:(0pt,0pt),end:(403pt,0pt),stroke:teal+1.6pt))
  #place(top+left,dx:14pt,dy:66pt,line(start:(0pt,0pt),end:(403pt,0pt),stroke:rule+.5pt))
  #place(top+left,dx:14pt,dy:6pt,line(start:(0pt,90pt),end:(400pt,10pt),stroke:rust+1.45pt))
  #place(top+left,dx:311pt,dy:33pt,circle(radius:3.4pt,fill:ink))
  #tag(20pt,19pt,[Particle at $x_1-M t=-2$],ink:teal)
  #tag(92pt,91pt,[Gas shock],ink:rust)
  #tag(313pt,44pt,[$t=1$],ink:ink)
  #tag(345pt,85pt,[time $arrow.r$])
])
#caption[Figure 1.][In coordinates translating with $M$, the centre particle meets the shock at unit time. Here $Q=2$ and $x_2=x_3=0$. Thin lines mark the axial walls of the material tube. The vertical coordinate is $x_1-M t$, increasing downwards.]

#verified("phases","connected","realize","event","material")

#sc(4,"Positive temperatures and the entropy test")

A linear temperature drop on an infinite half-space eventually violates positivity. In the sliding components replace the profile of WP 42 by
$ T_i=2+t-exp(-4t)/2-o_i arctan D. $
The correction $o_i (D-arctan D)$ is constant along slider trajectories. Its value and first derivative vanish on the sheet. It changes the initial profile away from the sheet. It leaves all five integrated heat channels unchanged. For $t>=0$ we have $T_i>1/2+t$. Both sliders obey Fourier's law, with conductivity $1+D^2$ multiplied by $1+2 abs(D) h_i^+$ where the drag power is received.

#slot[Entropy convention.][The gas uses $sigma=ln(p/rho^2)$, where the logarithm is natural. The other constituents use $sigma=ln e$. With temperature equal to specific energy, the total entropy current is]
$ cal(S)=sum_i (rho_i sigma_i, rho_i sigma_i v_i+q_i/e_i). $

#lead[Theorem 1.][For each smooth history constructed in §7, the divergence of $cal(S)$ is positive inside each physical cell at forward times. Its jump in relative normal flux is positive on the moving plane. Every nonzero, nonnegative compactly supported $C^1$ test with support in forward time has strictly positive entropy production.]

#proof[The smooth gas contribution vanishes. Each slider contributes its thermal production divided by temperature and a nonnegative conductive term. The eight shears contribute their squared rates divided by their temperatures, plus $J (1/T_c - 1/T_h)$ for the exchange in §5. At the sheet the entropy jump is
$ (Q/f) ln((h_"down"/r)/h_"up") + 2/(2+t-exp(-4t)/2)>0. $
Localized integration by parts adds the bulk and sheet measures. The proof needs smoothness only near the support of the test, so no positivity at negative times is used.]

#verified("sliding_lower","physical_eq","fourier","bulk","surface","weak_positive")

#sc(5,"A law driven by the two actual energies")

Let the material label and clock for the two selected constituents be
$ y&=(x_1-(M+b x_2)t+Q,x_2,x_3), \
  beta(y)&=1/4 product_(j=1)^3 ((1-y_j^2)/(1+y_j^2))^2, \
  A&=beta t^2/(1+t^2), quad V=(2 beta t)/(1+t^2)^2. $
The operator $cal(D)=partial_t+(M+b x_2)partial_1$ preserves $y$. Thus $cal(D) A=V$. The side walls $abs(y_i)=1$ travel with this pair. They need not be impermeable to the other constituents.

Both shear temperatures initially follow the common formula $B=1+b^2 t$ before adding a unit to the solid. The initial temperatures in our problem are $1$ and $2$. Write $C,H$ for the evolving cold and hot specific energies. Add opposite supplies $+J$ and $-J$ using the local constitutive relation
$ z=(C-H+1)/2, quad [z]=min(1,max(z,0)), \
  J_delta (x,C,H)=2 V sqrt(delta^2+[z]) [2(H-C)]. $
This formula uses neither an unknown start time nor a reference solution. It vanishes at the initial instant and on the lateral walls. It transfers no heat when $H<=C$. At forward times it is nonnegative.

#lead[Sharp regularity.][For $0<delta<=1/4$ the smallest uniform Lipschitz bound with the maximum norm on $(C,H)$ is
$ (3 sqrt(3))/16 max(1/(2 delta),4 sqrt(delta^2+1/2)). $]

#proof[Opposite unit increments in the energies change $z$ by one and attain the scalar input norm. The increasing slope at onset and the decreasing slope at cutoff force the two terms. The largest $abs(V)$ occurs at $abs(t)=1/sqrt(3)$ on a central line. At $delta=0$, no finite pointwise Lipschitz bound exists where $V!=0$.]

#verified("law_shape","minimum_lipschitz","law_singular","uniform_sharp")

#sc(6,"Thermal transmission on measurable cells")

The reduction does not require planar geometry. Take a finite measurable partition of space-time up to null sets with the first-variation identity of §2. A cell is physically present at a point when its intersection with every ball about the point has positive four-volume. These closed supports cover the space. They remove isolated choices of a cell label.

#lead[Lemma 2.][Suppose each cell carries a continuous scalar extension and the two values agree almost everywhere on the measured interfaces. Extensions agree at every point in the intersection of two physical supports. No interior-density assumption is required.]

#proof[At a fixed point, mark cells according to whether their value there equals one chosen value. Finiteness and continuity give a ball on which opposite classes have distinct values. Any interface joining the classes inside this ball is a null set. The first variation then makes each distributional derivative of the class indicator zero in the ball.

Convolving the indicator with smooth kernels of small support gives constant functions on a smaller ball. The limit is constant almost everywhere. Two classes meeting the point with positive volume in each neighbourhood would contradict that constancy. The proof also admits Hausdorff target spaces by using local separation of the finitely many values.]

#slot[Transport through many crossings.][Each pullback of a physical support to a characteristic is closed. If all branches present at a time have the same derivative along the line, the derivative within the union is that value. The finite union covers the line. The argument admits infinitely many switching times, including accumulation. Continuity of the glued value follows from the same finite closed cover.]

The first variation is a substantive hypothesis. For context on integration across irregular boundaries see Chen and Torres #refs(1). Our lemma uses the supplied variation for the entire family of cells. It does not construct that geometry.

#verified("glue_local","glue_support","fill","pasting","transport")

#sc(7,"Deriving the scalar evolution from energy")

The larger class #mono[Free] fixes the geometry and the density, motion, stresses, stored energy and conductive flux of the selected pair. It imposes their initial energies, through transmission and the two feedback supplies almost everywhere. Other constituents can vary subject to all balance equations. In particular, the sum of the two unknown energies is not prescribed.

#slot[Reduction.][Let $w=C-B$ and $v=H-B$. Unit density makes temperature a time component of the thermal current, giving the required cellwise regularity. Subtract the original constituent energy rows to obtain $cal(D) w=J$ and $cal(D) v=-J$. The right sides have continuous extensions. The identities extend from almost everywhere to each physical support. Lemma 2 gives continuous values there. The derivative argument now gives $w+v=1$ from the initial data.]

#lead[Theorem 3.][On every material line at forward times,
$ 0<=w<= A^2+2 delta A<=3/16. $
For $0<delta<=1/4$, $w=A^2+2 delta A$ uniquely. For $delta=0$ all possibilities have the form
$ w=(A-theta)_+^2, quad J=2V (A-theta)_+ $
for a fixed threshold $theta in [0,1/4]$ along that line.]

#proof[Monotonicity gives the lower bound. Compare $sqrt(w+epsilon^2)$ with $A+epsilon$ for $epsilon>delta$, then decrease $epsilon$ to $delta$. Neither cutoff acts in this range. When $delta>0$, the derivative of $sqrt(w+delta^2)$ equals $V$. At zero the same argument works on the set where $w>0$. This set is a final interval. Continuity identifies the clock value at its beginning. A line that never starts can use threshold $1/4$.]

Conversely, every nonnegative $C^1$ threshold field in the material label defines a global $C^1$ history by this formula. Constant thresholds realize all pointwise values in $[0,A^2]$.

#verified("energy_smooth","rates","sum_law","classify","waiting","possible")

#sc(8,"The balance data do not select a history")

For the concrete construction, #mono[Closed] fixes the nine remaining fields, all mechanics and both phase assignments and interface modes. It requires the same complete initial and lateral data, the two logarithmic entropy coordinates, the supply law at every point and all the equations. It also requires forward positivity, the weak system for every test and the strict entropy inequality of Theorem 1.

#lead[Theorem 4.][For $b>0$, $a>=0$ and $delta=0$, take the stopped history $w=0$ and the active history $w=A^2$. Both belong to #mono[Closed]. Their sums of mass, momentum, total energy, thermal, Piola and deformation currents coincide as functions. Every tested eight-part budget agrees. There is a nonnegative window equal to one at the shock event in which *all five physical integrals are positive*.]

#proof[The added energy is split as $w$ and $1-w$. The two mass currents agree, so summation removes $w$ from the thermal and total energy currents. The resulting extra current transports one unit along a divergence-free shear. Its tested storage and outflow terms vanish separately. No force, deformation or stress depends on the split. The entropy and wall assertions follow from §§4–7. A localized window and the positive axial drag preserve strict positivity of the five terms.]

The central label reaches the shock at $t=1$. Here $A=V=1/8$. The energy and power gaps reach $1/64$ and $1/32$. In every open neighbourhood of that event, on *each* side, a set of positive four-volume inside the material tube exceeds both prescribed thresholds whenever these are strictly below the gaps. Thus ignoring the front as a null set does not cure the ambiguity.

For $0<delta<=1/4$ all solutions of #mono[Closed] agree throughout both closed physical half-spaces for $t>=0$. Their artificial extensions across the front need not agree. The equivalence between uniqueness and a uniform Lipschitz law here concerns this family alone.

#verified("obstruction","bifurcation","complete","criterion")


#sc(9,"Small residuals near a change of uniqueness")

Suppose the model has a positive seed $delta$. Keep the initial temperatures on their uncoupled evolution $C=B$, $H=B+1$ for a trial computation. Evaluate its supplies from the *same* feedback as for the exact solution. This gives $J=2 delta V$. The derivative of the trial transfer is zero.

#lead[Theorem 5.][For $0<delta<=1/4$ the essential supremum of the absolute constituent residual over all 187 bulk rows of this trial is exactly
$ (3 sqrt(3))/16 delta. $
All summed weak balances, the complete initial and wall data and every tested eight-part budget are exact. The trial fails the constituent equations.]

#proof[Shifting both temperatures with opposite increments preserves every mass, momentum and deformation equation. Of the energy rows only two can have errors. Their residuals are $cal(D) w-J$ and its negative, so the sum vanishes. The cancellation also holds in the integrated formulation because the currents coincide in sum and the shifts agree across the sheet. Continuity and full measure of the union of the two open cells promote any almost everywhere bound on the residual to a bound at the central peak of $V$.]

#slot[Consequence.][At the front event of §3 the exact cold energy exceeds this trial by $1/64+delta/4$. In every neighbourhood the discrepancy exceeds $1/64$ on a set of positive volume in each flank of the tube. For *any* tolerance $epsilon>0$, taking $delta=min(epsilon,1/4)$ makes the constituent residual at most $epsilon$ while retaining these sets.]

This is a failure of a uniform error estimate tending to zero as the residual vanishes over the entire positive-seed family. The constitutive parameters vary in this example. For any one fixed positive seed, the Lipschitz constant of §5 is finite. A stability bound can depend on that constant. The example also explains why exact recovery of separate heat integrals does not by itself validate every temperature.

#verified("row_bound","within_univ_iff","rest_error","near_miss")

#sc(10,"Estimating two fields with one history")

On $0<=t<=1$, $abs(y_i)<=1$, let $e$ bound $64 abs(w-hat(w))$ and $p$ bound $32 abs(J-hat(J))$ almost everywhere in the physical cells for every solution in #mono[Closed] at $delta=0$. The errors are identical in absolute value for the other member of the pair.

#lead[Theorem 6.][Separate estimates for the two liquid fields are possible exactly when $e>=1/2$ and $p>=1/2$. If both estimates must come from one admissible solution, the exact region is
$ e>=1/2, quad p>=c/(1+c), quad e+p^2>=1, quad c=(3 sqrt(3))/4. $
The smallest common normalized error is $(sqrt(5)-1)/2$.]

#proof[The two extreme histories attain both widths at the front event, in the limiting sense of §8. Midpoints of their ranges give the separate bounds. For an admissible centre choose a number $k in [1/2,1]$ and take the constant waiting threshold $(1-k)/8$. Comparing with the extreme histories yields the sufficient conditions
$ e>=max(k^2,1-k^2), quad p>=max(k,c(1-k)). $
Indeed $A<=1/8$, $2 V A<=1/32$, and $V<=3 sqrt(3)/32$. The energy difference from the active branch is increasing in $A$.

For necessity put $h=8 sqrt(hat(w)(1))$ on the centre line and set $k=max(h,1/2)$. At the terminal event both extremes force the energy bound above. The stopped history forces $p>=h$, and the separate lower bound gives $p>=1/2$. At $t=1/sqrt(3)$ the same line has $A=1/16$ and maximal $V$. Theorem 3 fixes the earlier transfer on that line and gives a normalized power deficit $c(1-k)$ against the active history. Continuity on the tube recovers both comparisons from the almost everywhere bounds. Eliminating $k$ gives the stated region.]

For example, minimizing the worst energy error alone requires $k=1/sqrt(2)$ and a power allowance of at least $1/sqrt(2)$. Equal weights instead select the positive root of $k^2+k=1$.

#verified("trial_bounds","required","restriction","sharp_region","sharp_radius")

#sc(11,"Calibrating the entropy measurement")

The remaining sections use $delta=0$. Subtract from the time component of the entropy current the nine prescribed contributions and $ln B+ln(B+1)$. This uses only the known parameters, cell and location. Denote the resulting increment by $h$.

#slot[Response.][With $P_B (w)=(B+w)(B+1-w)$ the calibration is
$ h=H_B (w)=ln(P_B (w)/P_B (0)), quad P_B (w)-P_B (0)=w(1-w). $
The hot component remains hotter. Thus $0<=w<=A^2<=1/16$ selects the smaller root without ambiguity.]

#lead[Lemma 7.][For $B>0$ and $0<=w<=S<=1/2$ the complete inverse image of a measured interval $[l,u]$ is
$ [G_B (max(0,l)), G_B (min(H_B (S),u))], $
where
$ G_B (h)=(1-sqrt(1-4 P_B (0)(exp(h)-1)))/2. $
If the clipped lower reading exceeds the clipped upper reading, the interval is empty.]

#proof[The product increases strictly up to $1/2$. Solve its quadratic identity after exponentiating the increment. Intersecting the measured interval with the image of $[0,S]$ before inversion ensures that the square root is real and lies between zero and one.]

#slot[Sharp slopes.][The slope $sigma_B (w)=(1-2w)/P_B (w)$ decreases. Hence on a nondegenerate interval $[0,S]$ the best lower and upper secant slopes are $sigma_B (S)$ and $sigma_B (0)$. On the moving tube through unit time, the sharp uniform bounds for differences of increments per difference of transfer are]
$ sigma_(1+b^2)(1/64) quad "and" quad 1/2. $

The terminal centre gives the limiting lower slope. At arbitrarily early positive times the reachable interval is nontrivial and $B$ approaches one, giving the upper slope. Both conclusions survive removal of null sets from the physical cells.

#verified("baseline_eq","calibrated","strip","tube_best")

#sc(12,"Backwards along a material trajectory")

Fix a terminal time $T>=0$. For a current spacetime point $x$ at time $t in [0,T]$, let $r$ be the point at time $T$ carrying the same label. Set $D=A(r)-A(x)>=0$ and denote by $m$ the terminal transfer at $r$.

#lead[Theorem 8.][For every solution in #mono[Closed], the earlier transfer and the positive supply are
$ w(x)=L_D (m)=(sqrt(m)-D)_+^2, quad J(x)=2 V(x)(sqrt(m)-D)_+. $
For any $m,n>=0$ we have $abs(L_D (m)-L_D (n))<=abs(m-n)$.]

#proof[The same waiting threshold applies at both times. Subtracting $D$ and clipping at zero gives the earlier positive part even when the line has never started. For the contraction, order the two roots. After subtracting $D$ and clipping, the difference of roots cannot increase and neither can their sum. Multiply these bounds.]

Write
$ B_T=1+b^2 T, quad R_T=(T^2/(4(1+T^2)))^2. $
Suppose two solutions differ in total entropy density at time $T$ by at most $epsilon$ almost everywhere in space in the physical cells. Their calibrated increments differ by the same amount. These increments extend continuously through the plane since the pair of temperatures does. The front at a fixed time is spatially null and every open ball has positive measure. The bound therefore holds everywhere.

For $r_0=epsilon/sigma_(B_T)(R_T)$, the absolute differences at *all* earlier sites of both closed cells satisfy
$ abs(Delta e_i)<=r_0, quad abs(Delta sigma_i)<=r_0, quad
 abs(Delta h_i)<=(3 sqrt(3))/16 sqrt(r_0). $
Use Lemma 7 and the contraction, then the logarithm on $[1,infinity)$ and the square-root inequality. All mechanical fields are fixed. When $epsilon=0$, both one-sided states and supplies agree even where the raw entropy density jumps.

#verified("back_exact","back_gain","slice_unique","resolved")


#sc(13,"An observation defined almost everywhere")

Take a single function $d$ on three-dimensional space. At time $T$ require the following, for almost every position $u$ and every cell containing $(T,u)$,
$ abs(cal(S)_0(T,u)-"baseline"(T,u)-d(u))<=eta. $
Here $eta>=0$. Sensor error and calibration error can share this allowance. The inequality imposes no pointwise constraint on values stored on the plane itself. Reading a raw array entry there would be unjustified.

#slot[Representative.][Define $N(d)(u)$ to be the supremum of all real $r$ such that some open neighbourhood of $u$ has $r<=d$ almost everywhere. This definition is invariant under changes on a null set.]

#lead[Lemma 9.][For every compatible solution, at every position $u$ including the front,
$ abs(H_(B_T)(w(T,u))-N(d)(u))<=eta. $]

#proof[The calibrated true signal is continuous across the front. Its value at $u$ less $eta$ and any further positive margin is a local essential lower bound for $d$. Any purported local essential lower bound strictly above the value plus $eta$ fails on a smaller open ball, which has positive volume.]

#slot[Estimator.][Take the terminal point $r$ of §12 with position $u$. Apply Lemma 7 to $[N(d)(u)-eta,N(d)(u)+eta]$ with $B=B_T$ and $S=A(r)^2$. Propagate the midpoint of the resulting interval by $L_D$. This estimator depends only on the equivalence class of the record. For $eta=0$ it reconstructs all physical states and supplies on the entire closed slab.]

The essential lower limit is an operation on a continuum of measurements. The proof does not provide it from a finite grid. With noise, the estimator follows a possible history on each material line. No global differentiability of the collection of estimated lines is asserted.

#verified("clean_bound","identity","sound","infer_bounds","reconstruct","exact_record")

#sc(14,"The exact worst error for a spatial record")

Let $B=B_T$, $R=R_T$. Allow *every* map from the full observed function $d$ to a spacetime estimate of the transfer. Measure the largest absolute error over compatible pairs of solutions and records and over both closed cells, including all $0<=t<=T$. This is also the error in the recovered liquid energy.

#lead[Theorem 10.][The least possible bound on that error is attained and equals
$ W=(R-ell)/2, quad ell=G_B (max(0,H_B (R)-2 eta)). $
It equals $R/2$ exactly when $2 eta>=H_B (R)$. For each $T>0$, as $eta$ decreases to zero, $W/eta$ tends to $1/sigma_B (R)$.]

#proof[The derivative of $H_B$ decreases. For a given transfer difference the smallest reading difference occurs at the top of the range. Thus no compatible interval in §13 can have length exceeding $R-ell$. Theorem 8 preserves the midpoint error at all earlier times.

For the converse let $R>0$ and $k=ell/R$. Take the active history and the waiting field $theta(y)=(1-sqrt(k))A(T,y)$, writing the clock in material coordinates. At every terminal position their transfers are $S=A(T,y)^2$ and $k S$. The reading difference is increasing in $S$ on $[0,1/16]$. Indeed for $0<=u<=v<=1/16$,
$ P_B (v)P_B (k u)-P_B (u)P_B (k v)
   &= (1-k)(v-u) dot \
   &quad (P_B (0)(1-(1+k)(u+v))-k u v)>=0. $
The *same spatial record* $d=H_B (S)-eta$ fits both solutions everywhere off the plane. At the terminal centre the two transfers differ by $R-ell$. Any one estimate incurs at least half this error on one of them. At $T=0$ the transfer is fixed. The saturation test follows by strict increase and the limit by the one-sided derivative at $R$.]

The preceding proof permits an estimator to use observations arbitrarily far from the requested point. The constructed ambiguity persists across the whole field simultaneously.

#verified("width_bound","scaled","common_record","nonlocal","asymptotic")

#sc(15,"A second experiment with local sensors")

There is a different measurement protocol with the same worst radius at unit time. A sensor at a spacetime site gives the calibrated increment *at that site* with error at most $eta$. Each estimate may depend on cell, time, location and this one reading. Require the error bound almost everywhere in the physical tube for each smooth fitted history and for every reading in its error interval.

#lead[Theorem 11.][The least uniform error for this local protocol is the value of $W$ in §14 with $T=1$. Its limiting ratio to small sensor error is
$ (32/31)(1+b^2+1/64)(1+b^2+63/64). $]

#proof[Apply the midpoint rule locally with cap $A^2$. Both the cap and the temperature baseline are bounded by their terminal centre values. The worst width increases with each, giving the upper bound. If an estimator had a smaller error, choose two attainable transfers at the terminal centre separated by more than twice that error, with reading difference strictly below $2 eta$. Continuity leaves a neighbourhood with both strict inequalities. Their feasible readings overlap there. On the intersection of the two full-measure success sets, an estimate for a shared reading cannot satisfy both bounds. The zero-noise case follows by exact inversion.]

#tbl((.8fr,1.6fr,1.6fr),
 [Experiment],[Input available to estimator],[Where success is required],
 [Local],[One reading per query],[Almost everywhere in the moving tube],
 [Terminal],[One final field, arbitrary nonlocal use],[Every point in each closed cell throughout the slab])

The numerical equality concerns a worst absolute error. Local intervals at earlier times can be different in the two experiments. In either one the inverse sensitivity grows like $b^4$ for large $b$ at unit time. More shear raises the common baseline, making a given split harder to detect.

#verified("site_lower","site_minimax","site_limit")

#sc(16,"Computing one consistent material history")

Take $M=0$, $Q=2$, $b=1$, label $y=0$ and $T=1$. The particle stays at $x_1=-2$ and the front reaches it at $T$. Assume the calibrated reading there lies in $[0,1/1000]$, supplied pointwise or after the operation in §13. This is an interval for the true increment. It gives an upper bound on $w(T)$ slightly above $0.00603947$.

#tbl((.6fr,1fr,1fr,1fr,1fr),
 [$t$],[Upper $w$],[Upper $J$],[Trial $w$],[Trial $J$],
 [$0$],[0],[0],[0],[0],
 [$1/2$],[0.00000737],[0.000869],[0],[0],
 [$1$],[0.006040],[0.019429],[0.003020],[0.013738])
#caption[Table 1.][Upper bounds are rounded outwards. Trial values are rounded to nearest. All lower bounds on $w$ and $J$ are zero in this example. The trial propagates one terminal midpoint to all times.]

At $t=1/2$ the midpoint of the local transfer range is positive. But the square root of the terminal midpoint is less than $D=3/40$, so its earlier transfer is zero. Joining the local midpoints would violate the evolution. Moreover, at $t=1$ the supply of the transfer midpoint is different from the midpoint of the supply interval.

#slot[Reproduction.][From the research directory run] \
#mono[python3 -B examples/onset.py 0 1/1000 --time 1 --at 0 1/2 1 --bits 40]

The program uses rational arithmetic, Taylor bounds on the exponential and dyadic bounds on square roots. It distinguishes disjoint readings, feasible readings and an unresolved comparison at the chosen precision. The JSON output gives the rational enclosures separately from physical widths and radii. Additional digits can tighten numerical enclosures without changing the prescribed interval.

This computation treats one label. An interval for a point sensor must already be justified. The input is neither a spatial average nor a raw value selected from an almost everywhere record. The executable and rounding code are independently tested. The Lean statements concern exact real arithmetic.


#sc(17,"What the result depends on")

#slot[Constitutive law.][Waiting at a non-Lipschitz equilibrium is classical #refs(2). Here the relative heat supply is evaluated on the evolving temperatures, and its cancellation in the aggregate is exact. The derivation in §§6–7 lets us test uniqueness against a class larger than the explicitly constructed histories. This matters for both the upper bounds and the impossibility statements.]

#slot[Admissibility.][Nonuniqueness with entropy conditions is also known for the two-dimensional full Euler system with certain shock data #refs(3). The constructions have different causes. Our mechanical shock is prescribed. The ambiguity is in the smooth thermal variables of two other constituents. The aggregate entropy production test does not prescribe individual entropy source terms or a microscopic heat-transfer model.]

#slot[Geometry.][Three-dimensional compressible fluid interaction with a viscoelastic bulk solid has a distinct formulation in moving domains #refs(4). Thermally coupled elastic boundaries admit local well-posedness results under appropriate smoothness assumptions #refs(5). Here the solid is a constituent of a mixture. Its placement is an explicit volume-preserving shear. The thermal transmission lemma allows general partitions satisfying the stated hypotheses. It does not solve a free-boundary existence problem for arbitrary solids.]

#slot[Information.][Worst-case estimation by the radius of the set compatible with measurements is a basic principle of optimal recovery #refs(6). The new calculation here is the exact set of errors for one admissible joint estimate and a spatial pair of histories attaining the lower bound for a final entropy record. Optimality is relative to the class and data specified in each experiment.]

#lead[Scope of the obstruction.][Any uniqueness statement covering every member of this constitutive class fails at the zero seed, even with full initial and lateral traces, all the listed physical heat integrals and a strict total entropy test. A narrower class can still have uniqueness. A different observation, such as the final calibrated entropy field, changes what can be proved about the past.]

#sc(18,"Formal record and references")

#tbl((1.1fr, .34fr, 1.6fr),
 [Lean modules],[New],[Role],
 [#mono[carrier], #mono[positive_slide]],[94],[Field shifts, constituent residuals and positive temperatures],
 [#mono[trigger], #mono[ignition], #mono[ignition_fit]],[170],[Constitutive law, waiting times and two-field recovery],
 [#mono[contact_values], #mono[ignition_cells]],[51],[Physical supports and reduction to one continuous track],
 [#mono[onset_base], #mono[onset_entropy]],[61],[Connected example and strict entropy production],
 [#mono[onset_readout], #mono[onset_noise]],[68],[Calibration, sharp slopes and local minimax bounds],
 [#mono[onset_bounds], #mono[onset_slab], #mono[onset]],[85],[Closed class, reconstruction and the spatial lower bound])

There are 529 named results in the fourteen modules. The dependency graph also uses #mono[general_link] and #mono[evolve_shear] from earlier papers. From the research directory, #mono[python3 -B verify_example.py onset] rebuilds the graph with Lean 4.19.0 and rechecks the generated declarations. See #mono[records/onset/] for the theorem index, source digest and kernel report.

== References
#tight[
#set text(size:10.7pt)
#set par(leading:5pt,spacing:5pt)
#ref(1)[G.-Q. G. Chen and M. Torres. #link("https://arxiv.org/abs/2005.10949")[Divergence-Measure Fields: Gauss-Green Formulas and Normal Traces]. arXiv 2005.10949.]
#ref(2)[Duke University, Math 131. #link("https://sites.math.duke.edu/~wka/math131/unique.pdf")[An example of nonuniqueness]. Course note on scalar initial value problems.]
#ref(3)[H. Al Baba, C. Klingenberg, O. Kreml, V. Mácha and S. Markfelder. #link("https://arxiv.org/abs/1805.11354")[Non-uniqueness of admissible weak solution to the Riemann problem for the full Euler system in 2D]. arXiv 1805.11354.]
#ref(4)[D. Breit, M. Kampschulte and S. Schwarzacher. #link("https://arxiv.org/abs/2108.03042")[Compressible fluids interacting with 3D visco-elastic bulk solids]. arXiv 2108.03042.]
#ref(5)[D. Breit and P. M. Ngougoue Ngougoue. #link("https://arxiv.org/abs/2607.04752")[Well-posedness and regularity in thermodynamics of compressible fluid-structure interactions]. arXiv 2607.04752.]
#ref(6)[A. Cohen, W. Dahmen and R. DeVore. #link("https://link.springer.com/chapter/10.1007/978-3-030-86236-7_4")[State Estimation—The Role of Reduced Models]. SEMA SIMAI Springer Series, vol. 1.]
]
