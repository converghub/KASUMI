#import "style.typ": *
#show: paper.with(
  id: "WP 43",
  title: "Three-dimensional field guarantees for heating and moving interfaces",
  short: "Uniqueness, measurement and field error",
  date: "31 December 2026",
)
#let sc(n, title) = linebreak-section(str(n), title)
#let tbl(cols,..xs) = tight(table(columns:cols,inset:(x:5pt,y:5pt),..xs))
#let refs(..xs) = text(fill:teal, size:9pt, "["+xs.pos().map(str).join(", ")+"]")
#let verified(..xs) = block(above:10pt,breakable:false,[
  #label[Lean] #h(5pt) #mono(xs.pos().join("  /  "))
])
#let key(body) = text(weight:"bold",fill:rust,body)
#let trc = math.op("tr")
#let dista = math.op("dist")
#set text(size:12.55pt)
#set par(leading:10.25pt,spacing:13pt)
#show math.equation: set text(size:11.7pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)

#label[Abstract] \
A conservative three-constituent model admits a continuum of energy histories with identical initial and boundary data. We determine exactly which initial partitions give uniqueness. For an arbitrary set of space-time gas readings we characterize every attainable error tolerance for all three energies. Finitely many parallel measurement planes leave a worst-case error of one half. A continuous fit through a central terminal reading can double that error. These results include sharp bounds for a reconstructed energy field. Separately, when velocity depends on the moving boundary itself, we certify one deformation to within 1/2000 in dimensionless units. The proofs use Lean 4.

= 1#h(.65em)A field guarantee needs a solution class

#tbl((1.03fr,2.23fr),[Which information is given?],[What can be guaranteed?],
  [The local balances and one exchange law],[Existence and uniqueness tests at rest and in simple shear. Theorems 1 to 3 and 12.],
  [Any set of exact readings],[A necessary and sufficient pointwise accuracy test and two sharp uniform radii. Theorems 4 and 5.],
  [A computed field],[A transformed residual estimate, a sharp example and an interpolation bound. Theorems 6 and 7.],
  [A prescribed velocity],[Material boundaries, particle locations, transported fields and solid mass. Theorems 8 to 10.],
  [A coupled residual operator],[A conditional existence, uniqueness and error test in a product of closed balls. Theorem 11.],
  [A law driven by a moving boundary],[Unique motion, phase regions and weak conservation laws. Theorems 13 to 16.])

#slot[Why this example matters.][A zero mixture residual can coexist with a large error in a single phase. We isolate the missing information and show exactly how much accuracy a given measurement set buys.]

#lead[Scope.][The counterexample already occurs at rest. A universal uniqueness claim covering this law therefore fails. The motion and thermal examples use separate laws. Deriving velocities, stresses and free surfaces from general coupled data remains open.]

#sc(2,"A closed thermal problem inside the balance laws")

Let $Q=[0,1] times [-1,1]^3$. Write $x=(t,y)$ and define
$ beta(y)=product_(j=1)^3 (1-y_j^2), quad B=(1,4,1), quad d=(1,-1,0). $
The gas, liquid and solid occupy one common cell. For each constituent fix $rho=p=1$, $v=q=0$, $F=I$, zero extra stress, zero stored energy and zero interaction force. Entropy labels are zero. There are no internal faces. The solid is an undeformed constituent. The only unknown fields are the specific thermal energies and the powers they induce.

#lead[One constitutive prescription.][Use the same local exchange law for every candidate,
$ h_i (x,e)=2d_i sqrt(max(0,beta(y)(e_g - 1))). $
The sum of the supplies vanishes. The law is continuous, with unbounded difference quotients at $e_g=1$ in the interior. Different solutions may receive different powers at the same point because the input is a function of the state.]

Take a nonnegative, time-independent seed $u(y)$ with a $C^1$ extension. Prescribe $e=B+d beta u^2$ at the initial time and on the lateral wall. The latter always gives $B$. All fields are restrictions of extensions to space-time, as in WP 42. Solutions are compared only on $Q$.

== Theorem 1. Reduction in both directions

Every solution of this problem in the WP 42 class satisfies, pointwise,
$ w=e_g - 1, quad e=B+d w, quad partial_t w=2 sqrt(beta w), quad w(0,y)=beta u^2. $
Here and below the square root uses the nonnegative part. Conversely a $C^1$ extension solving the scalar equation with the prescribed traces lifts to a solution of all constituent balances.

#proof[The total current of each constituent has time component $e_i$ and zero spatial flux. Current regularity gives $C^1$ energy. Its time derivative and the constitutive source agree almost everywhere. Continuity and density of the interior give equality throughout the closed box. The derivative of $e_i - d_i w$ vanishes, so its initial value propagates. In the reverse direction the mechanical currents are constant. The energy equation is the scalar identity times $d_i$. Integration by parts for supported tests verifies the one-cell geometry. The full set of 17 local balances per constituent follows.]

#verified("lift_medium", "energy_from_initial", "reduce", "lift_system")

#sc(3,"Initial partitions that select one solution")

At one position write $b=beta(y)$. For zero initial increment every solution has a waiting time $a in [0,1]$ such that
$ w(t)=b (t-a)_+^2, quad r_+ = max(r,0). $

#proof[Nonnegative derivative implies monotonicity. Take the last zero on the compact interval. Before it the solution vanishes. After it, $sqrt(w)$ has derivative $sqrt(b)$. Continuity extends the affine formula to the last zero. If $b=0$ the increment stays zero. No division by zero enters this argument.]

A nonnegative $C^1$ spatial function $a$ realizes such a solution even if the waiting time varies across the cube. The positive part squared has continuous derivative $2r_+$. This construction gives sufficient regularity. The pointwise classification does not assert that every waiting time field is differentiable.

#lead[Theorem 2. Existence and exact uniqueness criterion.][For every admissible seed a solution exists. All attained fields and exchange powers agree between every two solutions exactly when
$ Q subset.eq overline({(t,y) in Q : beta(y)=0 " or " u(y)>0}). $
Under this condition every solution has $w=beta(y)(t+u(y))^2$.]

#proof[The displayed trajectory is a solution for every seed. When $b>0$ and $u>0$ the square root is positive from the start and the affine formula forces it. At $b=0$ the power vanishes. Density and continuity then determine all fields. Conversely, take a point outside the indicated closure. In a spatial ball around it the seed vanishes and $b>0$. Take a nonnegative $C^1$ bump $psi$ supported there with value one at the point. The second solution
$ w=beta(t+u-psi)_+^2 $
has the same initial and wall values. At the chosen position its terminal increment vanishes while the first equals $b$.]

#slot[Admissibility.][The algebraic class does not impose positivity of all three energies. Below, $0<=u<=1/2$ suffices for positive energies under the density condition. At zero seed all branches have $0<=w<=1$. A prescribed wall history $e_g=1+t^2$ is impossible even though its initial value and first derivative agree with the resting trace.]

#verified("classify", "seeded_ibvp", "positive_partition", "impossible_wall")

#sc(4,"Stability depends on which branches are allowed")

Suppose both seeds $u,v$ satisfy Theorem 2's density condition. If their initial gas energies differ everywhere by at most $delta$, then for every $t$, every spatial position and each of the three constituents,
#lead[Theorem 3. Sharp modulus for selected solutions.][
$ abs(e_i^u - e_i^v) <= delta + 2t sqrt(delta). $
For gas and liquid with $delta>0$ the right side can be approached by data with both seeds strictly positive. This sharpness statement uses the algebraic class.]

#proof[The first difference in the expansion of the two squares is bounded by $delta$. For the cross term use
$ abs(beta(u-v))^2 <= abs(beta(u^2-v^2)) <= delta. $
Indeed $beta<=1$ and $abs(u-v)<=u+v$. At the centre take constant seeds $a>0$ and $sqrt(a^2+delta)$. The attained difference is at least $delta+2t sqrt(delta)-2t a$.]

== What fails for an arbitrary comparison field?

For any $delta>0$ take $c=min(delta,1/2)$. The true data use seed $c$ and select one solution. Use the resting zero-seed branch as the comparison field. Both satisfy the same balance equations and exchange law exactly. Both have positive energies. Lateral traces agree and the initial energy discrepancy in every constituent is at most $c^2<=delta$. At the terminal centre the gas discrepancy is $(1+c)^2>1$.

This excludes a uniform estimate tending to zero with the original balance defects and trace error alone, over this family and these comparison fields. The comparison data here admit multiple solutions. The positive result above requires both data sets to select a unique branch.

#slot[What a mixture measurement misses.][For any two lifted increments, the sums of the mass, momentum, total energy, thermal, Piola and deformation currents coincide everywhere. The five irreversible terms vanish, and the three numerical differences coincide for identical readouts. The exchange transfers energy between phases. It makes no contribution to the sum.]

#verified("continuous_dependence", "near_sharp", "no_uniform_modulus")
#verified("lift_snapshot", "lift_eight", "observation_lower")

#sc(5,"A test for any pattern of exact measurements")

Return to zero seed. Let $S subset.eq Q$ be arbitrary. A record gives $e_g$ at every point in $S$. Form the closed set
$ P = overline( ({0} times [-1,1]^3) union
  {(s,y) in Q : exists (t,y) in S, s <= t} ). $
A late reading determines earlier values on its vertical line. If the reading is 1, then all earlier values are 1. If it exceeds 1, the positive part of the trajectory determines the waiting time. Continuity gives equality on $P$ whenever two records agree. At a wall, the data alone already fix the value.

#lead[Theorem 4. Pointwise minimax criterion.][Let $r:Q arrow [0,infinity)$ be arbitrary. A single rule taking only the record can achieve
$ |hat(e)_i (t,y)-e_i (t,y)| <= r(t,y) $
simultaneously for all solutions, all three energies and all points exactly when
$ beta(y)(t-s)^2 <= 2r(t,y) quad "whenever" quad
  0 <= s <= t, quad (s,y) in.not P. $]

#slot[Necessity.][If $(s,y)$ lies outside $P$, choose a small open ball about it disjoint from the backward traces. Let $psi$ be a nonnegative spatial bump supported in the corresponding spatial ball with $psi(y)=1$. Compare a uniform delay $s$ with the delay field
$ a(z)=s+(t-s)psi(z). $
A reading at or before $s$ sees no change. Any later reading lies outside the bump. Yet at the target the gas values differ by $beta(y)(t-s)^2$. A common estimate must accommodate both.]

#slot[Sufficiency.][Suppose two compatible gas values differ at $(t,y)$. At that position the larger branch began at some $a<t$ and was strictly larger throughout $(a,t]$. This interval misses $P$. Pass to the limit $s arrow.b a$ in the test. The gap cannot exceed $2r$. At each point take the midpoint of the infimum and supremum of feasible gas values. Subtract its increment from 4 for the liquid and keep 1 for the solid. The sum is 6. #box[$square.stroked.small$]]

This rule on realizable records need not be continuous, computable or a solution. The observations are exact. The proof requires no finite list of candidate fields. If the whole final slice is measured, then $P=Q$ and the earlier histories are determined. Knowing only the initial slice gives radius $beta(y)t^2/2$ at each point.

#verified("hidden", "determined", "diameter", "minimax")

#sc(6,"How exact interpolation can double the error")

Assume the first spatial coordinates of the sensors belong to a finite set. Every sensor may record for the entire interval. This includes observations on finitely many planes parallel to $y_1=0$ and arbitrary subsets of them.

#lead[Theorem 5. Two different optimal guarantees.][For the supremum of the absolute error over all three fields and all of $Q$, the optimal uniform radius is $1/2$. If the measurements include the terminal centre and a continuous gas estimate must match the measured gas values, the optimal uniform radius is $1$.]

#let chart = {
  let w = 390pt
  let h = 131pt
  let px(r) = (r + 1)*w/2
  let py(z) = (1 - z)*h
  let series(f, clr, size:1.7pt) = {
    for i in range(200) {
      let a=i / 100 - 1
      let b=(i+1) / 100 - 1
      place(top+left, line(start:(px(a),py(f(a))),end:(px(b),py(f(b))),stroke:(paint:clr,thickness:size,cap:"round")))
    }
  }
  align(center,box(width:w+22pt,height:h+22pt,{
    place(top+left, dx:12pt,dy:3pt,box(width:w,height:h,{
      for x in (-.56,0,.56) {
        place(top+left,line(start:(px(x),0pt),end:(px(x),h),stroke:(paint:grey,thickness:.55pt,dash:"dashed")))
      }
      for z in (0,.5,1) {
        place(top+left,line(start:(0pt,py(z)),end:(w,py(z)),stroke:.4pt+rule))
        place(top+left,dx:-17pt,dy:py(z)-3pt,mini(str(z)))
      }
      for x in (-1,0,1) {
        place(top+left,dx:px(x)-3pt,dy:h+4pt,mini(str(x)))
      }
      let f(x) = 1-x*x
      let g(x) = f(x)*calc.pow(1-calc.pow(calc.max(0,1-calc.pow((x - .21)/.17,2)),2),2)
      series(f,teal,size:2.8pt)
      series(g,rust,size:1.4pt)
      for x in (-.56,0,.56) {
        place(top+left,dx:px(x)-2.6pt,dy:py(f(x))-2.6pt,circle(radius:2.6pt,fill:ink))
      }
      place(top+left,dx:px(.595),dy:py(.175),text(size:9pt,fill:rust)[Delayed branch])
      place(top+left,dx:px(-.97),dy:py(.93),text(size:9pt,fill:teal)[Immediate branch])
    }))
  }))
}
#chart
#caption[Figure 1.][Gas increment at $t=1$, $y_2=y_3=0$ against $y_1$. A $C^1$ local change of delay creates a dip between the three sensor planes. All readings, including their earlier histories, agree. The dip can be moved arbitrarily close to the centre.]

#proof[Off the planes, a bump with value one at any selected point produces a dormant alternative to the immediate branch. At a terminal point $(s,0,0)$ in space the two increments differ by $1-s^2$. Approach $s=0$ from outside the finite set. Every common estimate pays at least $1/2$. The interval $0<=w<=beta t^2$ gives the matching midpoint bound.

On the immediate record, an exact continuous fit has gas value 2 at the terminal centre. Nearby off-plane alternatives have gas value 1 at the selected point. Continuity forces radius at least 1. Selecting any feasible solution attains this bound. The formal selection uses choice.]

#verified("finite_radius", "continuous_fit", "select_branch")

#sc(7,"A certificate for a numerical reconstruction")

Assume the density condition of Theorem 2. The selected branch has amplitude $t+u$. Let $z$ be a computed amplitude. On every fixed spatial line require a derivative within the time interval, and assume
$ |z(0,y)-u(y)| <= delta, quad |partial_t z-1|<=epsilon. $
The derivative bound is needed for $0<=t<1$. Write $D(t)=delta+t epsilon$. The estimates below concern functions on the entire cylinder. A residual checked only at output times does not establish these hypotheses.

#lead[Theorem 6. An error envelope in physical variables.][For independent numerical energies $E_i$ with
$ |E_i-(B_i+d_i beta z^2)| <= eta, $
the following inequalities hold throughout $Q$,
$ |E_i-e_i| <= eta+beta D(t)(2 abs(z)+D(t)), $
$ |2d_i beta z-h_i| <= 2 beta D(t). $]

#proof[Apply the mean value inequality to $z-t$ along each time line. The amplitude error is bounded by $D(t)$. Factor the difference of squares and use $abs(d_i)<=1$. Substitution into the exchange law gives the power bound. Neither bound divides by the amplitude or by $beta$.]

== A sharp uniform example

If $0<=u<=1/2$ and $eta=0$, use $t+u<=3/2$ in the same argument. With $D=delta+epsilon$ the uniform bound is $D(3+D)$. Consider
$ z(t,y)=u(y)+t + beta(y)(b+c t). $
The error inputs are $delta=abs(b)$ and $epsilon=abs(c)$. For $u=1/2$ and $b,c>=0$, equality holds for gas at the terminal centre.

#tbl((1.7fr,1fr,1.5fr),[Chosen defects],[Amplitude bound],[Optimal energy bound],
  [$b=1/2048$, $c=1/1024$],[$3/2048$],[$18441/4194304$])

This is a certificate for a transformed evolution law. The numerical calculation uses the prescribed seed and the rate 1. No stored reference solution is an input. The estimate gives no general conversion of a conservative PDE residual into these two errors.

#verified("energy_error", "power_error", "uniform_energy", "certified_trial")

#sc(8,"From sixteen vertices to a full cell")

Set $u=1/2$. A cell is a product of four closed intervals of positive length. Its 16 corners carry scalar amplitude values. Reconstruct the amplitude by linear interpolation in each coordinate. Evaluate $beta$ at the queried point and reconstruct all three energies with $E=B+d beta z^2$.

#lead[Theorem 7. Sharp interpolation bound.][Suppose every corner value $z_j$ of every cell obeys
$ |z_j-(t_j+1/2)|<=D. $
Any selector taking each point of $Q$ to a containing cell then gives
$ sup_(x in Q, i) |E_i (x)-e_i (x)| <= D(3+D). $
The cells may differ in width. This assertion requires no derivative of the interpolant at a shared face.]

#proof[Within one edge the interpolation weights are nonnegative and add to one. The difference between two interpolants is therefore bounded by the larger endpoint difference. Apply this fact in each of the four directions. Spatial interpolation preserves constants. Time interpolation reproduces $t+1/2$. Hence the amplitude error is at most $D$ everywhere. The difference of squares gives the result.]

== An attained error and a data check

Take a single cell covering $Q$. For each spatial corner $(i,j,k) in {-1,1}^3$, use the amplitudes
$ z(0,i,j,k)=1/2+(4i+2j+k)D/7, quad z(1,i,j,k)=3/2+D. $
At the final time the interpolant is constant. The centre has $beta=1$, so the gas error equals $D(3+D)$. With $D=1/1024$ the maximum over the cylinder is exactly $3073/1048576$.

The accompanying CSV tool reads rational values on a Cartesian product and constructs one Lean cell for every combination of adjacent intervals. Its proof output checks each cell, proves coverage of the box and bounds the error for every containing cell. The bound for a general input can be conservative. The theorem is about the embedded values and real interpolation. Rounding in a separate solver and fidelity of its export require their own checks.

#verified("Grid.grid_sup", "Grid.sample_sup", "Grid.rational_grid")
#verified("Case.valid", "Case.cover", "Case.guarantee")

#sc(9,"Motion of an arbitrary material boundary")

We now leave the stationary example. Fix $[a,b]$ and a velocity $v(t,y)$ on the entire ambient space. Assume time continuity at each position and one spatial Lipschitz constant $K>=0$ throughout. In three dimensions the formal specialization uses the maximum coordinate norm. No spatial speed ceiling is assumed.

#lead[Theorem 8. Material transport and position error.][There is a jointly continuous flow $X_t$ starting at the identity. Every trajectory is unique on the interval. For $h=t-a$, each time slice is a homeomorphism with
$ exp(-K h) norm(p-q) <= norm(X_t (p)-X_t (q)) <= exp(K h) norm(p-q). $
For any set $A$, $X_t (partial A) = partial(X_t (A))$.]

#proof[On short intervals, time continuity bounds speed at the initial point. The Lipschitz estimate bounds speed in a ball around it. Picard iteration gives local motion and a finite concatenation gives motion over the given interval. Forward and time-reversed Grönwall estimates yield the two distance inequalities. Solving backwards from any terminal point gives surjectivity. The boundary identity follows from the homeomorphism.]

== Error of the entire interface

For an initial displacement $delta$ and a derivative defect $epsilon$ define
$ G(delta,K,epsilon,h)=cases(
  delta + epsilon h & quad K=0,
  delta exp(K h)+epsilon/K (exp(K h)-1) & quad K>0.
) $
Suppose every point of $partial A$ is within $delta$ of a marker and every marker within $delta$ of the initial boundary. Require continuous marker paths with right derivatives differing from $v$ there by at most $epsilon$. The Hausdorff error at time $t$ is at most $G(delta,K,epsilon,h)$. All particles have the analogous bound.

For an initial particle at distance $l$ from the boundary, its computed distance to each computed marker is at least $l exp(-K h)-G_1-G_2$, subtracting the two error bounds. This compares samples transported by the same velocity. Contact, fracture and a phase boundary with nonzero mass flux need separate laws.

#verified("slice_homeomorph", "shape_error", "material_3d")

#sc(10,"Comparing fields at the same spatial position")

Following two particles from the same initial label typically ends at two different locations. To compare Eulerian fields, fix the terminal location first. Trace two characteristics backwards from it.

#lead[Theorem 9. Eulerian transport estimate.][Let $v$ and $w$ satisfy the velocity hypotheses of Theorem 8, with constants $K$ and $K'$. Assume $norm(v-w)<=eta$ for $a<t<=b$. On the space-time strip let $U,V$ be differentiable within the strip, with values in a real normed space. Assume
$ norm(D U (1,v))<=epsilon, quad norm(D V (1,w))<=rho $
up to but excluding the final time. Let $U(a,dot)$ have Lipschitz constant $L$ and let the uniform initial discrepancy be at most $delta$. For every $y$ and $t in [a,b]$, with $h=t-a$,
$ norm(U(t,y)-V(t,y)) <= delta + L G(0,K,eta,h) + (epsilon+rho)h. $]

#proof[Existence from a prescribed endpoint gives paths $X,Y$ with $X(t)=Y(t)=y$. Reverse time. Relative to $v$, the second path has derivative defect bounded by $eta$. Grönwall bounds the distance between the feet $X(a)$ and $Y(a)$ by $G(0,K,eta,h)$. The chain rule and the mean value inequality bound the variation along each path by its material derivative bound times $h$. At the initial time use
$ norm(U(a,X(a))-V(a,Y(a))) <= L norm(X(a)-Y(a))+delta. $
Adding the three inequalities proves the claim. Only the initial field $U$ needs a spatial Lipschitz bound.]

#slot[What is recovered.][This controls the transported quantity at every position. The estimate accepts a velocity discrepancy supplied by another argument. A passive scalar is a direct example. In a compressible mixture, density has a dilation source and a thermal energy equation includes work and heat exchange. These terms must enter the material residual. The differentiability assumption also excludes a shock cutting through the strip.]

#verified("footpoint_error", "along_track", "eulerian_error")

#sc(11,"Deformation and mass of a solid parcel")

Let $chi(t,A)$ be the position of a material label $A in RR^3$. Require joint $C^2$ regularity at the point in question, the velocity equation $partial_t chi=v(t,chi)$ at that time for nearby labels, and spatial differentiability of $v$ at the attained position. Define $F=D_A chi$, $J=det F$, $L=D_y v(t,chi)$ and $d=#trc L$.

#lead[Theorem 10. Kinematics and the mass defect.][For a space-time differentiable density at the path point,
$ partial_t F=L F, quad partial_t J=d J, $
$ partial_t (rho(t,chi) J) = (partial_t rho + nabla dot (rho v))(t,chi) J. $
If the hypotheses hold along the path and $d$ is continuous there, then
$ J(q)=J(p) exp(integral_p^q d(s) dif s). $]

#proof[Commute the time derivative with the derivative in a label direction, then differentiate the velocity equation in that direction. Apply the determinant derivative to the actual three columns. The continuity residual follows by product and chain rules. The scalar integrating factor gives the exponential formula, preserving orientation for positive initial determinant.]

For any measurable label set $S$, assume initial injectivity on $S$, positive initial determinant, integrable initial density on the image, the path hypotheses above, a uniform spatial Lipschitz constant for $v$ and zero continuity residual. Backward separation preserves injectivity. The change of variables theorem gives measurable images, final integrability and, for $p<=q$,
$ integral_(chi(q,S)) rho(q,y) dif y = integral_(chi(p,S)) rho(p,y) dif y. $

#slot[An admissible motion.][Index the three axes by $0,1,2$. For $chi=e^t (A+t A_1 e_0)$ and $v(y)=y+y_1 e_0$, one has $J=e^(3t)$. With $rho=e^(-3t)$ every measurable parcel of finite initial volume retains that mass.]

#slot[A forbidden gradient.][At rest the time-independent tensor $I+A_2 e_0 ⊗ e_1$ satisfies the rate equation and has determinant one. It cannot be the derivative of any $C^2$ motion on an open neighbourhood. The mixed derivatives of its first row disagree.]

#verified("gradient_rate", "parcel_mass", "expanding_parcel", "twisted_impossible")

#sc(12,"A conditional test for a coupled operator")

Consider $R:X arrow Y$ between real normed spaces. Let $X$ be a finite product of Banach spaces, possibly spaces of whole fields on different domains. Take a continuous linear correction $B:Y arrow X$, a computed centre $c$ and the closed product
$ D={x : norm(x_i - c_i) <= r_i " for every " i}, quad r_i>=0. $
Set $T(x)=x-B R(x)$. All imposed equations and data must be encoded in $R$. Assume on $D$ that $B R(x)=0$ implies $R(x)=0$.

#lead[Theorem 11. A block validation criterion.][Let $A$ be a nonnegative matrix. Suppose $R$ has derivative $J(x)$ within $D$ and for every $x in D$ and direction $v$,
$ norm(v_i - (B J(x)v)_i) <= sum_j A_(i j) norm(v_j). $
Assume $norm((B R(c))_i)+(A r)_i <= r_i$ and, for some natural $n$,
$ A^n bold(1) <= k bold(1), quad 0<= k<1. $
There is exactly one zero $u$ in $D$. For any new $z in D$, any vector $b$ satisfying $norm((B R(z))_i) + (A b)_i <= b_i$ bounds $norm(u_i-z_i)$ by $b_i$ for every block.]

#proof[Apply the mean value inequality along each segment in the convex product. This gives an influence inequality for differences under $T$. The centre test maps $D$ into itself. Iteration gives contraction of $T^n$ in the maximum norm. Its unique fixed point is also fixed by $T$ and the implication above rules out a hidden residual.

For the improved bound put $d_i=norm(u_i-z_i)$. Then $d-b<=A(d-b)$. If the largest difference were positive, iteration $n$ times would make it at most $k$ times itself. This is impossible.]

The criterion admits one-step amplification. For example, rows $(0,2)$ and $(1/4,0)$ give $A^2=I/2$. For bounded continuous field blocks the norm controls every argument. The discrete topology also admits bounded discontinuous fields. Actual derivative bounds in these spaces are still required.

#verified("existence_box", "posterior", "validate", "all_points")

#sc(13,"Thermal uniqueness on a shearing domain")

We return to the constituent balances. Use zero-based spatial indices and unit vectors $bold(e)_j$ in Sections 13 to 16. Let $a,U$ be any signed real numbers and let the material cube move by
$ X_t (p)=p+t(U+a p_1)bold(e)_0, quad v(x)=(U+a x_1)bold(e)_0. $
The inverse subtracts the same shift. The material derivative of position is the prescribed velocity. The gradient is $F=I+a t bold(e)_0 ⊗ bold(e)_1$, with determinant one. The third component of curl is $-a$.

All three constituents still share one cell. Keep the unit densities and pressures. Put $W_i (F)=G_i norm(F)_F^2/2$ with stiffnesses $(0,0,1)$ and take the extra viscous stress $a(bold(e)_0 ⊗ bold(e)_1+bold(e)_1 ⊗ bold(e)_0)$. Viscous power is $a^2$ per constituent. For $p=X_t^(-1)(x)$ seek fields of the form
$ e_i (t,x)=B_i+d_i w(t,p)+a^2t. $
Use the exchange law from Section 2 at $p$ with gas argument $e_g (t,x)-a^2t$. At the initial time and moving wall prescribe gas energy $1+beta(p)u(p)^2+a^2t$. The other traces follow.

#lead[Theorem 12. Moving three-constituent solutions.][Within this family, existence and the exact uniqueness criterion of Theorem 2 hold for every $a,U$. With zero seed the same two branches remain separated by 1 at $X_1(0)$.]

#proof[Composition with the inverse motion cancels spatial advection. The resulting thermal divergence is $d_i partial_t w+a^2$. The mechanical laws hold with the stated stresses. Conversely the conserved thermal current gives a $C^1$ extension of $w$. The gas balance, first almost everywhere and then everywhere by continuity, gives the scalar equation in Section 2.]

For a unique seed with $u<=1/2$ replace $w$ by $beta z^2$. If $|z-(t+u)|<=D$, the errors in energy and power are bounded by $D(3+D)$ and $2D$. The reconstructed power is $2d_i beta |z|$ even for signed $z$. The other primitive fields are exact by construction. The generated grid proof checks this on the moving cells.

#slot[One check in physical coordinates.][Use the sample from Section 8 with $a=2$, $U=-3$ and $D=1/1024$. At $t=1$ the centre has moved to $(-3,0,0)$. The two reconstructed quantities below reach their bounds there.]

#tbl((1.35fr,1fr,1.45fr,1.24fr),[Quantity],[Exact],[Reconstructed],[Absolute error],
  [Gas energy],[$29/4$],[$7605249/1048576$],[$3073/1048576$],
  [Gas power],[$3$],[$1537/512$],[$1/512$])

#verified("moving_ibvp", "moving_state", "moving_sharp", "Case.guarantee_moving")

#sc(14,"When velocity depends on the moving body")

Let $E$ be a real Banach space of positions and $F$ a Banach space of internal states. Use the maximum norm on
$ Z=C_b (E,E) times F, quad z=(d,q), quad X_z (p)=p+d(p). $
Here $C_b$ is the space of bounded continuous maps in the uniform norm. An input law $A(t,z)=(v_(t,z),r_(t,z)) in Z$ returns a velocity on physical space and a material rate. Assume continuity in time at each state, a global state Lipschitz constant $L$ for $A$, and a spatial Lipschitz constant $K$ for every velocity. All estimates hold throughout a finite interval $[a,b]$.

#lead[Theorem 13. Coupled motion.][The initial value problem in $Z$
$ dot(z)=(v_(t,z) compose X_z, r_(t,z)), quad z(a)=(0,q_0) $
has a unique solution on the interval. Each placement is a bi-Lipschitz homeomorphism with both constants bounded by $exp(K(t-a))$.]

#proof[For two configurations the change in velocity at the same point costs at most $L$ times their distance. Evaluation at different placements costs at most $K$ times that distance. The resulting vector field on $Z$ is Lipschitz with constant $K+L$ and continuous in time. Apply the finite-interval construction of Theorem 8. Evaluation at a label is continuous linear on the displacement space. The induced paths solve the velocity equation, now with a known state history, so Theorem 8 applies again in physical space.]

== A bound on the complete configuration

Let $y$ be a continuous reconstruction in $Z$ with initial error at most $delta$. Its right derivative in $Z$ must have residual at most $epsilon$ throughout $[a,b)$, tested at all labels and on the internal rate. Write
$ R=G(delta,K+L,epsilon,t-a). $
Then $norm(z-y)<=R$ and the velocities at any common physical point differ by at most $L R$. If the internal readout at each label is $N$-Lipschitz in $q$, and an $M$-Lipschitz spatial reconstruction matches the computed readout to within $eta$ at every computed position, its full spatial error is at most $(N+M)R+eta$. Compare at the true label, which exists by surjectivity.

#verified("self_consistent", "uniform_configuration", "velocity_error", "eulerian")

#sc(15,"What a position error means at a jump")

Let $H$ and $Y$ be the exact and computed placements at one time, both homeomorphisms. Assume $norm(H(p)-Y(p))<=R$ for every ambient label $p$. Theorem 13 provides such a radius. Neither the initial phase $S$ nor its boundary needs a smooth chart. Define the band
$ B_R (C)={x : exists w in partial C, norm(x-w)<=R}. $

#lead[Theorem 14. A bound using the computed boundary.][For every initial set $S$,
$ d_H (partial H(S), partial Y(S))<=R, $
$ H(S) triangle.t Y(S) subset.eq B_R (Y(S)). $
The triangle denotes symmetric difference. The measure of misclassified points is at most the measure of this band whenever a measure is specified. The band uses only the computed boundary and the certified radius.]

#proof[Both boundaries are images of the same initial boundary. Pair equal labels. For the second assertion take $p=H^(-1)(x)$. If the two phase labels at $x$ differ, $x$ and $Y(p)$ are on opposite sides of the computed set. The closed ball of radius $R$ about $x$ contains both. Connectedness forces the ball to meet the computed boundary.]

#slot[How to check the computed map.][A displacement $d$ of Lipschitz constant $m<1$ suffices. For each target $x$ the contraction $p arrow.r x-d(p)$ gives its unique preimage and the inverse has constant at most $1/(1-m)$. Direct verification also permits larger deformations.]

#slot[Why a uniform field norm can fail.][Translate the half-space $x_0<=0$ by any $epsilon>0$ along axis zero. The displacement is exactly $epsilon$. On the strip $0<x_0<epsilon$ the two indicator functions differ by 1. The strip has positive volume. The supremum remains 1 for every positive displacement, however small.]

Consequently the phase guarantee identifies every point outside a reported band. A bound on its volume requires geometric information. For an irregular boundary the band can cover the entire region of interest.

#align(center,block(width:390pt,height:92pt,above:12pt,below:5pt,{
  let note(x,y,s,clr:ink) = place(top+left,dx:x*1pt,dy:y*1pt,text(size:9.5pt,fill:clr,s))
  place(top+left,dx:110pt,dy:16pt,rect(width:136pt,height:58pt,fill:rgb("#f8e9dc")))
  note(143,1,[Computed band],clr:rust)
  note(4,30,[True phase])
  note(4,55,[Computed phase])
  for (y,x) in ((26,139),(51,178)) {
    place(top+left,dx:86pt,dy:y*1pt,rect(width:294pt,height:14pt,fill:rgb("#e3ebec")))
    place(top+left,dx:86pt,dy:y*1pt,rect(width:(x - 86)*1pt,height:14pt,fill:teal))
  }
  for x in (110,178,246) {
    place(top+left,line(start:(x*1pt,15pt),end:(x*1pt,75pt),stroke:(paint:rust,thickness:.75pt,dash:"dashed")))
  }
  place(top+left,dx:139pt,dy:26pt,rect(width:39pt,height:14pt,fill:rust))
  note(95,78,[$c-R$])
  note(176,78,[$c$])
  note(232,78,[$c+R$])
  note(279,78,[Position along the normal],clr:grey)
}))
#caption[Figure 2.][A planar section. Dark green denotes the phase. Only the rust segment has different labels, while the pale vertical band covers every possible disagreement given just the computed boundary $c$ and the bound $R$.]

#verified("classify_phase", "coupled_bounds", "phase_measure", "jump_positive", "sharp_jump")

#sc(16,"An error of at most one part in two thousand")

Use the maximum norm on $RR^3$, a probe at $bold(e)_0$ and the bounded shear $g(x)=min(1,max(-1,x_2))bold(e)_1/2$. Consider the unknown velocity and scalar drift given by
$ v(t,x)=g(x)+q(t)bold(e)_0, quad dot(q)=#dista (bold(e)_0,partial X_t (S)), quad q(0)=0. $
The law uses distance to the image of the initial boundary, equal to the actual boundary along a solution. This distance varies by at most the uniform change in placement. Thus $K=1/2$ and $L=1$ work in Theorem 13. Motion exists uniquely for every $S$. Distance to the empty set follows the library convention of zero.

#lead[Theorem 15. A certified deformation.][Assume $0 in partial S$ and $p_0<=0$ for all $p in partial S$. For $0<=t<=1$ set
$ l(t)=t^2/2-t^4/24+t^6/720, $
$ c(t)=t-t^3/6+t^5/120-t^7/5040, $
$ Y_t (p)=p+t g(p)+l(t)bold(e)_0, quad hat(v)(t,x)=g(x)+c(t)bold(e)_0. $
Position, scalar drift, velocity at every physical point and boundary Hausdorff distance each have error at most $1/2000$. Outside the computed band of this radius the phase label is correct.]

#proof[Shear leaves coordinate 2 fixed. The nearest moved boundary distance in the reconstruction is $1-l(t)$, attained at the image of zero. This equals $c'(t)$. The reconstructed path derivative differs from $hat(v)(t,Y_t (p))$ by $t^7 bold(e)_0/5040$. The displacement is spatially $1/2$-Lipschitz and both initial errors vanish. Theorems 13 and 14 give
$ R <= (exp(3/2)-1)/7560 <= 1/2000, $
where Lean bounds $exp(1/2)$ by $33/20$ using its series.]

For the exact motion $X_t (p)=p+t g(p)+X_t (0)$. Indeed the third coordinate is constant and subtracting two trajectories cancels the common drift. Thus on $|p_2|<1$ the computed material gradient is exact. Its $(1,2)$ entry is $t/2$ and its determinant is 1. This law is a model of boundary feedback. It imposes no elastic traction balance.

#verified("controlled", "TestBody.scheme", "TestBody.guarantee", "TestBody.strain")

#sc(17,"Conservation across a discontinuous phase")

For the solution of Section 16 let $S$ be any initial feedback set. Write $b(t)=dot(q)(t)bold(e)_0$ for the resulting uniform force per unit mass. Track any bounded measurable label set $U$, which may be $S$ itself if it meets those conditions. Put $W_t=X_t (U)$, $rho_t=bold(1)_(W_t)$. We keep the actual set $S$ as data. Its topological boundary can change if the set is modified on a null set.

#lead[Theorem 16. Weak moment laws.][For any $C^1$ velocity observable $m:RR^3 arrow RR$ the solution satisfies
$ partial_t (rho m(v))+nabla dot (rho v m(v)) = rho D m(v) b. $
In detail, for any $C^1$ space-time test $phi$ and $0<=s<=1$,
$ [integral_(W_t) phi m(v) dif x]_(t=0)^(t=s)
  = integral_0^s integral_(W_t) (D phi (1,v)m(v)+phi D m(v)b) dif x dif t. $
The initial velocity is $g$. Taking $m(v)=1$, $v_j$ and $(sum_j v_j^2)/2$ yields the mass, momentum and kinetic energy laws of pressureless flow.]

#proof[At fixed third coordinate the shear translates the first two coordinates. Fubini shows this preserves volume. Adding a common displacement also preserves it. Along a label the shear is constant and the velocity derivative is $b$. Apply the product rule to $phi(t,X_t)m(v(t,X_t))$ and integrate in time. The pulled back integrand is continuous on the compact time interval times the closure of $U$. Fubini and the volume identity give the claim, with both endpoints.]

== Integrated observables without a boundary area estimate

Assume the initial boundary condition of Theorem 15. For any $M$-Lipschitz $f(x,v)$ in the product maximum norm,
$ abs(integral_(W_s) f(x,v(s,x)) dif x -
  integral_(Y_s (U)) f(x,hat(v)(s,x)) dif x)
  <= M/2000 "vol"(U). $
Pull both integrals back to $U$. At equal labels, positions differ by at most $1/2000$. Velocities obey the same bound since both shears sample the same third coordinate. Kinetic energy requires a separate estimate as it is quadratic. With $R=1/2000$, $|c|<=1$ and $|q-c|<=R$, equal shear components leave a difference of at most $R(2+R)/2$ per label. Thus the kinetic energy integral has error at most $(4001/8000000)"vol"(U)$.

The motion is unique in the displacement system. The balance identity alone does not establish uniqueness among all weak solutions.

#verified("coupled_solution", "moment_balance", "kinetic_work", "moment_error", "kinetic_error")

#sc(18,"What the proofs leave to a coupled solver")

#tbl((1.25fr,2.55fr),[Result],[Additional work for a general computation],
  [Thermal classification],[Justify the material laws and entropy production. Include conduction, phase change and state-dependent pressure and stresses.],
  [Surface transport],[Derive velocities and interface speeds from the jump and traction laws. Determine what happens at impact or a change of topology.],
  [Deformation],[Construct a regular solid motion. Check the compatibility of initial gradients, boundary tractions and fluid coupling.],
  [Residual validation],[Choose the function spaces and prove equivalence to the physical initial and boundary value problem. Verify the correction, derivative and radius tests on the entire enclosure.],
  [A code output],[Enclose rounding, mesh geometry, unresolved modes, data errors and the actual reconstruction between stored states.])

== Relation to prior work

The scalar waiting-time mechanism is classical #refs(1). The thermal result here pairs an exact reduction to that mechanism with a criterion for spatial uniqueness, arbitrary measurement sets and the continuity constraint on recovery. The guarantee is a worst-case statement in the sense of optimal recovery #refs(2). It makes no statistical assumption.

Other failures of uniqueness depend on different models and solution notions. For example, admissible weak solutions of the two-dimensional isentropic Euler equations can be nonunique #refs(3). That result supplies no direct counterexample to a particular three-dimensional solid model. Three-dimensional moving elastic shells #refs(4) and finitely strained viscoelastic solids #refs(5) have existence theories under specific constitutive and regularity hypotheses.

Existence and uniqueness for fronts with nonlocal velocities have also been studied in a level-set framework #refs(8). Here the feedback acts on the displacement and internal state. The model retains the topology of the initial sets. Carrillo et al. #refs(9) treat nonlocal interaction and alignment forces in Euler systems. Our law uses distance to the transported boundary.

Theorem 11 belongs to the family of validated fixed point methods. There is already a Lean framework for radii polynomials #refs(6). A posteriori estimates for hyperbolic systems also exist in more specialized settings #refs(7). We claim neither general well-posedness at shocks nor priority for proof by contraction.

#lead[Where the guarantees meet.][The thermal counterexample rules out unconditional uniqueness in the WP 42 class with this law. A specific closed system with stronger constitutive laws could admit a stronger theorem. No computation in this paper verifies the block conditions for the complete KASUMI solver.]

#sc(19,"Proof record and references")

The 29 new core modules contain 232 named results. The article imports 58 local modules in total. Rebuilding them from source with Lean 4.19.0 and replaying the declarations gave 516 named results and 1,000 kernel checks including generated theorems. The audit found only propositional extensionality, classical choice and quotient soundness.

Three independent audits include their respective dependencies, which overlap. Interpolation adds 16 named results (44 modules, 890 kernel checks), thermal shear 37 (45 modules, 921 checks) and boundary feedback with transport 80 (10 modules, 355 checks). The generated grid application passed a separate audit of 47 modules and 975 kernel checks. CSV parsing and the Python interpreter are outside the formal model.

#tbl((1.25fr,1.87fr),[Material in the repository],[Location under #mono[research/]],
  [Proofs and theorem index],[#mono[proofs/formal/Evolve\*.lean] #linebreak() #mono[records/evolve/claims.tsv]],
  [Examples and input],[#mono[records/evolve/examples.tsv] #linebreak() #mono[records/evolve/grid.csv]],
  [Verifiers and case generator],[#mono[verify.py] and #mono[verify_example.py] #linebreak() #mono[verify_evolve.py] and #mono[examples/evolve.py]],
  [Reproduction instructions],[#mono[records/evolve/README.md]])

== References

#tight[
#ref(1)[J. T. Wong. #link("https://services.math.duke.edu/~jtwong/math353-2018/lectures/Notes-ODEs2.pdf#page=2")[Math 353 lecture notes], Duke University. The nonunique square root equation, example (d).]
#ref(2)[S. Foucart. #link("https://arxiv.org/abs/2209.04985")[Full recovery from point values]. Optimal recovery with a Chebyshev approximability prior. arXiv 2209.04985.]
#ref(3)[E. Chiodaroli, C. De Lellis and O. Kreml. #link("https://arxiv.org/abs/1304.0123")[Global ill-posedness of the isentropic system of gas dynamics]. arXiv 1304.0123.]
#ref(4)[D. Breit and S. Schwarzacher. #link("https://arxiv.org/abs/2101.00824")[Navier-Stokes-Fourier fluids interacting with elastic shells]. arXiv 2101.00824.]
#ref(5)[T. Roubíček. #link("https://arxiv.org/abs/2205.10814")[Interaction of finitely-strained viscoelastic multipolar solids and fluids by an Eulerian approach]. arXiv 2205.10814.]
#ref(6)[F. Wang, K. Mischaikow and M. Gameiro. #link("https://arxiv.org/abs/2610.02335")[A Lean 4 framework for the radii polynomial method]. arXiv 2610.02335.]
#ref(7)[J. Giesselmann and A. Sikstel. #link("https://arxiv.org/abs/2305.01340")[A-posteriori error estimates for systems of hyperbolic conservation laws]. arXiv 2305.01340.]
#ref(8)[D. Slepčev. #link("https://www.math.cmu.edu/users/slepcev/nonlocal.pdf#page=1")[Approximation schemes for propagation of fronts with nonlocal velocities and Neumann boundary conditions]. Nonlinear Analysis 52, 79–115 (2003).]
#ref(9)[J. A. Carrillo, E. Feireisl, P. Gwiazda and A. Świerczewska-Gwiazda. #link("https://arxiv.org/abs/1512.03116")[Weak solutions for Euler systems with non-local interactions]. arXiv 1512.03116.]
]
