#import "style.typ": *
#show: paper.with(
  id: "WP 49",
  title: "What does it cost to reconstruct a shock with a single solution?",
  short: "Reconstructing a moving shock",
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
A pressure trace, an irreversible heating rate and an uncertain mixing weight define an inverse problem for an eleven-constituent flow. We solve it for a family of planar shocks. Optimal simultaneous errors normalized by the observed ranges in wave strength and heat fill an open interval whose upper endpoint solves $r^3+r=1$. We determine the exact cost of requiring a physical pressure estimate in a three-dimensional box. Rational computations certify both problems. We also prove bounds for the full state in space-time and on every time slice. The proofs are checked in Lean 4.

= 1#h(.65em)Two decisions after one reading

A sensor returns a range of admissible shock strengths. Which member of the family should a simulation display? The answer depends on what the estimate will be used for.

#tbl((1.1fr,1.6fr),
 [*Desired output*],[*Optimal choice under worst-case loss*],
 [Wave speed alone],[The midpoint of the speed interval.],
 [One wave for strength and heat],[A point above the strength midpoint, determined by the nonlinear heat response (§5).],
 [A pressure field],[The pointwise average of the outer profiles. This generally has two jumps (§11).],
 [One physical pressure field],[A wave balancing two integrals over the box. In §13 the squared error rises by $31.25%$.])

#slot[Model boundary.][All data and objectives here are nondimensional. The geometry and constitutive choices in §2 are part of the inverse model. We infer the strength, the moving plane and two thermal histories subject to these choices.]

#lead[Reading guide.][Sections 2–4 give the identified set. Sections 5–9 turn that set into a certified estimate, including a stopping count. Sections 10–14 quantify the error after reconstruction in physical space. Commands and sources are in §§15–16.]

#sc(2,"The model and the measured quantity")

Fix a laboratory Mach number $M>=0$, two vorticity parameters $Y,Z$ and two nonnegative shear rates $b,a$. In the family of WP 48 let the relative upstream Mach number $x>1$ vary. Write $t$ for time and $X$ for position. At $X_1=(M-x)t$ a gas shock separates two smooth fields. Put
$ r=3x^2/(x^2+2), quad f=exp((-Z X_2+Y X_3)/x). $
In the gas, $(rho,v_1,e,p)=(R/f^2,M-x+u f,h f^2,R h)$ with $(R,u,h)$ equal to $(1,x,1/2)$ on the left and $(r,x/r,(3r-1)x^2/(4r^2))$ on the right. There is no transverse velocity. On the front axis the upstream sound speed is one, the upstream curl is $(0,Y,Z)$ and the downstream curl is $(0,Y/r,Z/r)$. The pressure ratio agrees with the normal shock formula for $gamma=2$ #refs(1).

#slot[Remaining constituents.][The gas is coupled to two sliding fluids and eight shears with pair forces, stress corrections, power deposits and conductive currents as in WP 48. The designated liquid and solid share axial velocity $M+b X_2$. The solid placement gradient is $I+b t e_1 e_2^top$. A change of strength moves the front relative to these constituents. The constitutive law for their energy exchange is fixed at onset offset $delta=1/8$.]

#lead[Observation.][Use the downstream pressure trace and the irreversible sheet heating per projected area at the axial front at time one. With coefficient $k>=0$ the output is]
$ P(x)=(4x^2-1)/6, quad H(x)=(2(x^2-1)^3)/(9x(x^2+2)), \
   F_k (x)=P(x)+k H(x). $

These two trace values follow from the actual flow and the shock loss $(r-1)^3 x^3/(4r^2)$. The heat is defined by the model's irreversible energy split. Standard pressure and temperature jump ratios alone do not specify that split.

#verified("pressure_of_strength","heat_of_strength","channels","measured")

#sc(3,"Existence and identifiability")

For each $x$ allow all solutions of the closed thermal problem of WP 48 with the stated mechanical data. The selected cold and hot energies are unknown. They start at one and two, have opposite exchange supplies and must satisfy their local equations throughout forward time. The bounded difference variable $z=(C-H_"hot"+1)/2$ along each material line solves
$ z'=2 V sqrt(delta^2+z), quad z(0)=0, quad
   z=A^2+2 delta A. $
Here $A=beta t^2/(1+t^2)$, $V=partial_t A$ along that line, and $beta$ is the prescribed weight in $[0,1/4]$ of WP 48, §5. The knowledge of $x$ fixes the material labels. Positivity of $delta$ gives uniqueness along the lines, hence equality of the forward fields and both supplies for every allowed representative.

#lead[Theorem 1.][Given $k>=0$, an observed solution exists precisely for a reading $d>1/2$. The strength and all forward physical states are unique. The laboratory Mach number can be zero. The compression condition on the *relative* Mach number remains strict.]

#proof[For $1<=l<=x<=y<=u$, differentiate the two rational functions to get
$ (4l)/3 (y-x) <= F_k (y)-F_k (x)
  <= ((4u)/3+k (2u^2)/3)(y-x). $
The bounds use $0<=H'(x)<=2x^2/3$. The extension at one has value $1/2$ and $F_k (1+d)>d$ for $d>1/2$. Strict increase and continuity give a unique root. The forward construction realizes it and the preceding thermal classification exhausts the representatives. The unused cell extensions need not be determined by the data.]

#slot[Residual test.][For any trial $y>=1$ and actual root $x$, the secant bound gives $abs(y-x)<=3 abs(F_k (y)-d)/4$. This one-sided use of a global slope bound is independent of a reference solution.]

#verified("secant","residual_bound","complete_family","identify","possible_mach")

#sc(4,"Interval data including the sonic limit")

Let $0<=alpha<=beta$, $ell<=u$ and allow independent uncertainty $k in [alpha,beta]$, $d in [ell,u]$. The weight $beta$ in this section denotes an instrument limit. Define $R(k,d)$ by solving $F_k (x)=max(d,1/2)$ on $[1,infinity)$. This convention keeps the sonic limit available for endpoint calculations.

#lead[Theorem 2.][The feasible set $S$ is empty for $u<=1/2$. Otherwise
$ L=R(beta,ell), quad U=R(alpha,u), quad
   S=[L,U] ∩ (1,infinity). $
The lower endpoint is absent exactly for $ell<=1/2$. The closure is $[L,U]$ in both cases.]

#proof[At $x>1$, the attainable readings form $[F_alpha (x),F_beta (x)]$. Their intersection with the measurement interval is nonempty precisely when $F_beta (x)>=ell$ and $F_alpha (x)<=u$. The two inequalities give the quoted interval by strict monotonicity. For a feasible strength the smallest usable weight and its realized reading are
$ k_x=max(alpha,(ell-P(x))/H(x)), quad d_x=max(F_alpha (x),ell). $
These are rational when the inputs and the requested strength are rational.]

#slot[Individual minimax errors.][For a scalar range with closure $[v,w]$ the least worst absolute error is $(w-v)/2$, uniquely achieved at $(w+v)/2$. Any smaller radius misses a neighborhood of one of the extremes. Apply this successively to]

#tbl((1fr,1fr,1fr),
 [*Quantity*],[*Lower limit*],[*Upper limit*],
 [Relative Mach number],[$L$],[$U$],
 [Sheet heating],[$H(L)$],[$H(U)$],
 [Plane velocity],[$M-U$],[$M-L$])

The three individual choices need not correspond to the same flow. Strict convexity of $H$ separates the choices as soon as $L<U$.

#verified("feasible_iff","closed_range","mach_minimax","heat_minimax","front_minimax")

#sc(5,"One wave for both strength and heat")

Take $L<U$ and set $p(r)=L+r(U-L)$. Define the scaled heat gain
$ h(r)=(H(p(r))-H(L))/(H(U)-H(L)). $
A candidate $p(r)$ must protect against the two extreme strengths and the two extreme heating rates. Its larger normalized error is
$ max(r,1-r,h(r),1-h(r))=max(r,1-h(r)), $
since the heat curve is strictly increasing and strictly convex.

#lead[Theorem 3.][There is a unique best feasible wave $p(r_⋆)$. Its error as a fraction of each full range is bounded by $r_⋆$, where
$ h(r_⋆)+r_⋆=1, quad 1/2<r_⋆<rho, quad rho^3+rho=1. $
The same estimate controls the front velocity with its own range. The constant satisfies $0.6823278038<rho<0.6823278039$.]

#proof[The functions $r$ and $1-h(r)$ are respectively strictly increasing and strictly decreasing. The first is smaller at $1/2$. For $0<r<1$ we claim
$ r^3<h(r)<r. $
The upper inequality is the strict chord inequality. For the other direction write $H'(x)=(x-1)^2 w(x)$ with
$ w(x)= (2(x+1)^2 (3x^4+13x^2+2))/(9x^2(x^2+2)^2). $
Differentiation gives $w>0$ and $w'<0$ for $x>=1$. For $y>L$ we have $L+r(y-L)-1>=r(y-1)$ and a strictly larger weight at the inner point. Hence $r H'(L+r(y-L))>r^3 H'(y)$. Compare increments from $L$ to $U$ to get the claim. It forces $1-h(rho)<rho$. Continuity gives the crossing, and moving either way from that point increases one of the two errors.]

The proof extends to an unattained lower endpoint by continuity. The optimal point always lies strictly inside the feasible interval.

#verified("cubic_below","threshold_bounds","joint","fitted_center","front_cover")

#sc(6,"All intermediate error rates occur")

For every fixed $k>=0$ and every $epsilon>0$, consider the intervals of readings strictly above $1/2$ whose largest feasible strength is below $1+epsilon$.

#lead[Theorem 4.][As the reading interval varies, the set of optimal rates is exactly $(1/2,rho)$. For rational $k$ even rational intervals approach the upper bound.]

#proof[Define the unscaled crossing residual
$ G(L,U,r)=H(L+r(U-L))-H(U)+r (H(U)-H(L)). $
For $L=1+t^2$, $U=1+t$, the factorization
$ H(x)=(x-1)^3 (2(x+1)^3)/(9 x(x^2+2)) $
shows that $G/t^3$ extends continuously to $t=0$ with value $(16/27)(r^3+r-1)$. For any prescribed $r<rho$, take a sufficiently small positive rational $t$. The residual is negative, so the optimum exceeds $r$. The strengths are rational and so are their readings for rational $k$.

For $r>1/2$ and a fixed $U>1$, as $L$ rises towards $U$ the first-order coefficient of $G$ in $U-L$ is $(2r-1) H'(U)>0$. Thus moving the lower strength towards the upper strength changes the sign. Choose a zero by continuity and take the readings at these endpoints. This realizes every claimed rate. The strict bounds in §5 exclude both ends.]

#slot[Interpretation.][Small absolute uncertainty can coexist with a substantial penalty for requiring one wave. Near the sonic limit the heat itself can be tiny. Dividing by its full range makes that objective count. Using a common absolute tolerance in physical units would give a different loss function.]

#verified("near_sonic","near_diagonal","attain_rate","rates_exact","sharp")

#sc(7,"A finite certificate from rational data")

Let the inputs be rational and the interval nonempty with positive width. This means $u>1/2$ and either $ell<u$ or $alpha<beta$. Bisect the two endpoint equations starting at $[1,1+d]$ for $d>1/2$, or use $[1,1]$ otherwise. A proposed endpoint bracket $[v,w]$ is valid exactly when
$ 1<=v<=w, quad F_k (v)<=max(1/2,d)<=F_k (w). $
This permits checking shorter brackets obtained by a different algorithm. Write the resulting bounds as $1<=A<=L<=B<C<=U<=D$. For the inner interval $[B,C]$, bisect $G(B,C,r)$ starting at $[1/2,3/4]$ and obtain $[r_0,r_1]$.

#lead[Theorem 5.][Define the retained fraction and the certified rates by
$ lambda=min((C-B)/(D-A), (H(C)-H(B))/(H(D)-H(A))), \
   a_0=lambda r_0, quad a_1=1-lambda(1-r_1). $
Then $a_0<=r_⋆<=a_1$. The strength $B+r_1(C-B)$ belongs to $S$ and achieves rate at most $a_1$. Both this estimate and the exact optimum lie between $A+a_0(C-A)$ and $B+a_1(D-B)$.]

#proof[For the lower bound restrict the endpoint errors to the inner interval, clipping a trial to that interval if needed. For the upper bound the new parts of each range can cost at most their full length. Interpolating the extreme endpoints then encloses both strength choices. The weight $k_x$ in §4 certifies the computed wave directly.]

#slot[How much can clipping cost?][Writing $w=(B-A)+(D-C)$, one has
$ (1-lambda)(D-A)<=3w. $
The cubic comparison of §5 bounds the retained heat from below by the cube of the retained relative length. The coefficient three cannot be reduced even for sufficiently late bisections near the sonic limit.]

#verified("accepts_iff","loss_bound","loss_sharp","make_joint_spec","witness_spec")

#sc(8,"Choosing the number of steps")

Set $K(k,y)=4y/3+2 k y^2/3$. Let $s(d)=d$ when $d>1/2$ and zero otherwise. Put
$ nu &=1+(u-1/2)/K(alpha,1+u), \
   g &=(u-max(ell,1/2)+(beta-alpha) H(nu))/K(beta,1+u). $
The secant bounds give $nu<=U$ and $0<g<=U-L$. The term with $beta-alpha$ is essential when the reading is exact and all uncertainty is in the weight. For $w_0=s(ell)+s(u)$ define
$ C_r=3 w_0/g+1/4, quad C_x=4 w_0+u/4, quad C_h=(2 (1+u)^2)/3 C_x. $

#lead[Finite precision.][Take the least positive integer $n$ with
$ 2^n>max(C_r,C_x,C_h)/min(1,epsilon), quad epsilon>0. $
Use $n$ steps in each bisection. The endpoint intervals separate. The resulting enclosures of optimal rate, strength and sheet heat all have widths strictly below $epsilon$. The returned wave is within $epsilon$ of the optimum in strength and heat, and its normalized error is below $r_⋆+epsilon$.]

#proof[The total width of the endpoint brackets is $w_0/2^n$. The inner rate bracket has width $1/(4 dot 2^n)$. Apply §7 using $D-A>=g$, the strength interpolation inequalities, then the upper bound on $H'$ on $[1,1+u]$. This gives widths at most $C_r/2^n$, $C_x/2^n$ and $C_h/2^n$.]

#slot[Example.][For $[ell,u]=[2,3]$, $[alpha,beta]=[1/2,2]$ and $epsilon=1/1000$, the program uses 19 steps per bisection. Outward rounding gives]
#tbl((1fr,1.6fr),
 [Optimal rate],[$[0.551609931355, 0.55163645261]$],
 [Optimal strength],[$[1.89043654381, 1.89045215327]$],
 [Optimal heating],[$[0.359564755334, 0.359582714428]$])

#verified("gap_spec","issue_widths","solve_iff","solve_joint","precision_spec")

#sc(9,"A validated solution for one exact reading")

Take $d>1/2$ and a fixed $k>=0$. Let $0<=r<=s$ with $c-s>1$, and write $m=4(c-s)/3$, $K=K(k,c+s)$ in the notation of §8. A candidate centre passes the following test.
$ abs(F_k (c)-d)<=m r. $

#lead[Theorem 6.][The update $T(x)=x-(F_k (x)-d)/K$ satisfies the validation conditions of WP 47. There is a solution within $r$ of $c$, unique within $s$ up to forward equivalence.]

#proof[On the larger interval the secants of $T$ lie between zero and $q=1-m/K<1$. The test implies $abs(T(c)-c)<=(1-q)r$, so the smaller closed interval maps into itself. For every trial strength the canonical field already satisfies all bulk and transmission laws almost everywhere. The sets on which these hold serve as the validation sites. The extra scalar row is the sensor residual. Thus the full test is equivalent to the fixed point equation. Theorem 1 extends the result to all representatives.]

For rational inputs and any positive rational tolerance $epsilon$, put
$ K_0=K(k,1+d), quad r=s=min(epsilon,(d-1/2)/(4 K_0)). $
Take the midpoint after $n$ bisections of $[1,1+d]$, where $2^n>K_0 d/r$ and $n>=1$. The secant bounds keep the smaller endpoint above one and imply the centre test. This constructs a passing interval without a reference field. The operator acts on the single free strength. No contraction of arbitrary perturbations to the constituent equations has been assumed or derived.

#slot[Heat balance.][For every nonnegative test, let $G,O,C$ be storage, outflow and reversible compression. With spatial, temporal and stopped storage readings $d_s,d_t,d_f$, the five physical integrals and three signed differences satisfy
$ H_"shock"+H_"drag"+H_"fluid"+H_"solid"+H_"slip" \
   +(d_s-G)+(d_t-d_s)+(d_f-d_t)=d_f+O-C. $ For $b>0$ there is a test centred on the shock event with all five physical terms strictly positive. A scalar sensor does not measure the three signed differences individually.]

#verified("validated","run_spec","budget_identity","active_budget")

#sc(10,"Full-state error on a moving partition")

Consider a compact forward space-time window $W$. Enclose all possible strengths in $[c-r,c+r]$ with $c-r>1$. The output per constituent has twelve entries, including vectors, tensors and the array of pair forces,
$ (rho,v,e,p,q,F,W(F),tau,S,h,sigma,(f_(i j))_j). $
Use the maximum norm over scaled coordinates. Compare the actual assembled field with the field at $c$.

#lead[Theorem 7.][Finite $K,J>=0$ exist with the following properties. Put $E=K r$. Away from the band $abs(X_1-(M-c)t)<=abs(t)r$ the error is at most $E$ almost everywhere. On the full window, for each positive integer $n$,
$ norm("error")_(L^n)^n<=E^n abs(W)+((E+J)^n-E^n) min(abs(W),D). $
Here $D=r integral_(pi W) abs(t) dif t dif X_2 dif X_3$ with $pi$ dropping $X_1$. On *each* time slice use the slice volume in place of $abs(W)$ and $D=r abs(t) abs((pi W)_t)$.]

#proof[Both cell extensions are jointly $C^1$ in strength and space-time near the relevant compact set. Majorize the strength derivatives by $K$ and all cross-cell differences at equal strength by $J$. A segment in strength at a fixed space-time point suffices, so $W$ need not be convex. On each axial fibre the two classifications disagree only between the two planes. The interval has length at most $abs(t)r$, half the width of the uncertainty band. The one-dimensional bound integrates over the projection and independently over every spatial slice. Off that set use $E$, on it use $E+J$. Forward equivalence transfers the result to every observed solution.]

The error scales as $O(r^(1/n))$ on bounded windows with fixed controls. The corresponding maximum over points need not converge inside the band. Moving a discontinuity by even a small amount exchanges the two traces on an entire strip.

The constants in this compactness argument are existential. Sections 11–14 give fully evaluable pressure bounds even at a sonic endpoint.

#verified("bulkC1","field_bounds","swept_slice","run_realized","uncertain_region")

#sc(11,"Optimal pressure on a three-dimensional box")

Fix $t>=0$ and a box $(l,r] times (y_0,y_1] times (z_0,z_1]$ of transverse area $A$. Let $g_x$ equal $1/2$ for $X_1<=(M-x)t$ and $P(x)$ beyond it. This equals the actual gas pressure almost everywhere for $x>1$. Use $g_1=1/2$ for the limit. For integer $n>=1$ let $D(x,y)=integral abs(g_x-g_y)^n$. Set $s=(M-x)t$, $q=(M-y)t$ and $[v]_+=max(v,0)$. Splitting the interval at the two fronts gives

$ D(x,y)/A &= abs(P(x)-1/2)^n [min(r,q)-max(l,s)]_+ \
    &+abs(P(y)-1/2)^n [min(r,s)-max(l,q)]_+ \
    &+abs(P(x)-P(y))^n [r-max(l,s,q)]_+. $

For a zero-area box the integral is zero. The same formula with independent values of $q$ and $P(y)$ evaluates an approximate step with separate errors in front position and plateau value.

#lead[Theorem 8.][Among measurable pressure estimates $w$ the exact least worst error is
$ min_w sup_(x in S) norm(g_x-w)_(L^n)=D(L,U)^(1/n)/2. $
The field $(g_L+g_U)/2$ realizes this minimum.]

#proof[As strength increases the front moves left or stays still and the downstream level increases. Thus $g_L<=g_x<=g_U$ pointwise. The displayed field has absolute error bounded by half their difference. Conversely a radius covering any two profiles is at least half their distance by the triangle inequality. The clipped length formula is continuous in both strengths, so pairs approach the diameter even when $L=1$ is absent.]

This choice may have two steps. A simulation required to return one admissible member of the family has an additional constraint.

#verified("actual_ae","actual_error","proxy_bound","response_lp_minimax")

#sc(12,"Restricting the display to a physical wave")

Write $D$ for the $n$th power of the distance as in §11. Monotonicity of the profiles and $(a+b)^n>=a^n+b^n$ for $a,b>=0$ give the ordered splitting inequality
$ D(x,y)+D(y,z)<=D(x,z), quad 1<=x<=y<=z. $

#lead[Theorem 9.][There exists $m in S$ with $D(L,m)=D(m,U)$. Every such $m$ is optimal among single admissible waves. Its worst $n$th power error satisfies
$ D(L,U)/2^n <= D(L,m) <= D(L,U)/2. $
For $n=1$ the two designs have equal cost.]

#proof[For fixed feasible $y$ the worst cost is $max(D(L,y),D(y,U))$. The two terms are continuous, one increasing weakly and the other decreasing weakly. They cross, possibly on a whole interval. If the diameter is positive the crossing can be chosen in the interior. If it is zero any feasible strength works. The crossing minimizes the maximum. The lower bound comes from Theorem 8, the upper bound from the splitting inequality.]

#slot[Stopping based on imbalance.][At any admissible trial $z$ the excess of its worst cost over the optimum is at most
$ abs(D(L,z)-D(z,U)). $
Indeed the smaller of the two trial costs cannot exceed the balanced cost. On a window seeing only the upstream gas, all profiles agree and no unique minimizer is required.]

#slot[Different losses.][Strength changes affect both the location of the discontinuity and the amplitude of the pressure jump. Even with exact knowledge of the family, a good estimate for speed can be an inefficient estimate for pressure on a particular box. The position of the box enters the problem through three clipped lengths.]

#verified("discrepancy_split","balance_gap","response_balance","fit_price","fit_L1")

#sc(13,"A strict gap in squared error")

Take $M=3$, $t=1$ and $k=0$. Let $d in [5/2,35/6]$. The possible strengths are exactly $[2,3]$. Observe the volume $(11/32,1] times (0,1]^2$. The extreme fronts lie at one and zero. Their gas pressures on this box are respectively $1/2$ and $35/6$ almost everywhere.

#block(width:100%,height:181pt,[
  #let seg(x,y,u,v,col,width:1.6pt) = place(top+left,dx:x,dy:y,line(start:(0pt,0pt),end:(u - x,v - y),stroke:col+width))
  #seg(58pt,5pt,58pt,148pt,rule,width:.6pt)
  #seg(58pt,148pt,409pt,148pt,rule,width:.6pt)
  #seg(58pt,15pt,394pt,15pt,grey,width:.9pt)
  #seg(58pt,135pt,394pt,135pt,grey,width:.9pt)
  #seg(58pt,75pt,394pt,75pt,teal)
  #seg(58pt,135pt,138pt,135pt,rust)
  #seg(138pt,135pt,138pt,56.25pt,rust)
  #seg(138pt,56.25pt,394pt,56.25pt,rust)
  #tag(16pt,8pt,[$35/6$])
  #tag(32pt,50pt,[$4$],ink:rust)
  #tag(16pt,68pt,[$19/6$],ink:teal)
  #tag(24pt,127pt,[$1/2$])
  #tag(42pt,155pt,[$11/32$])
  #tag(127pt,155pt,[$1/2$])
  #tag(389pt,155pt,[$1$])
  #tag(413pt,141pt,[$X_1$])
  #tag(206pt,37pt,[Best single shock],ink:rust)
  #tag(198pt,84pt,[Best unrestricted estimate],ink:teal)
])
#caption[Figure 1.][The upper and lower grey lines give the two extreme pressures. The green mean covers every feasible profile. The red wave balances the two integrated squared errors. The vertical segment represents the jump.]

The best free estimate is $19/6$. A balancing wave is $m=5/2$. It has a front at $1/2$ and downstream pressure four. Direct integration gives
$ D(2,3)/4 &=(21/32)(8/3)^2=14/3, \
   D(2,m) &=(1/2)(7/2)^2=49/8, \
   D(m,3) &=(5/32)(16/3)^2+(1/2)(11/6)^2=49/8. $

#lead[Cost of feasibility.][Requiring a single solution multiplies the optimal integrated squared error by $21/16$. The factor for the $L^2$ norm itself is $sqrt(21/16)$. Both answers hold for every choice of the transverse vorticity and every allowed pair of shear rates.]

#verified("candidates_eq","prices","strict_L2")

#sc(14,"Checking finite pressure estimates")

Use the brackets $A<=L<=B<=C<=U<=D$ of §7. To avoid confusion denote the integrated cost by $d_n$ and let $z in [B,C]$ with $z>1$. The following statements use no evaluation at an unknown endpoint.

#lead[Theorem 10.][For the optimal worst $n$th power errors $R_f$ and $R_s$ under free and single-wave estimation, respectively,
$ (d_n (B,C))/2^n &<= R_f <= (d_n (A,D))/2^n, \
   R_s &>= max((d_n (B,C))/2^n,min(d_n (B,z),d_n (z,C))), \
   R_s &<=max(d_n (A,z),d_n (z,D)). $
The upper bounds apply directly to the estimates $(g_A+g_D)/2$ and $g_z$. The wave $z$ is feasible.]

#proof[The ordered splitting inequality gives monotonicity under interval enlargement. If a competing wave is to the left of $z$ its worst cost is at least $d_n (z,C)$. If it is to the right the cost is at least $d_n (B,z)$. Combine with the unrestricted lower bound. Order of the profiles gives both upper bounds.]

#slot[Evaluation.][The program bisects the outer balance equation over the inner interval. Even if the outer crossing lies outside it, the inequalities hold for every returned feasible trial. They report the remaining uncertainty in the costs. The bisection count in §8 guarantees separation of brackets. It does not prescribe the size of the final pressure interval.]

#slot[One exact measurement.][When both input intervals are singletons and $d>1/2$, both optimal errors are zero. Finite arithmetic still produces a trial $c$. For a passing validation radius $r$ from §9 its integrated error is bounded by $max(d_n (c-r,c),d_n (c,c+r))$.]

#verified("nested","candidate_bracket","pressure_report","finite_envelopes")

#sc(15,"Reproducibility and scope")

From the research directory, run
#block(inset:8pt,fill:tint,width:100%,[
#set par(leading:4pt)
#mono[python3 -B verify_example.py drive_report] \
#mono[python3 examples/drive.py 2 3 --k 1/2 2 --joint 1/1000] \
#mono[python3 examples/drive_window.py 5/2 35/6 --mach 3 --box 11/32 1 0 1 0 1]
])
The first command rebuilds the graph and rechecks its declarations. The other two use rational arithmetic. Add #mono[--json] for exact fractions. The Python programs, input conversion and displayed decimals are tested separately. The Lean statements concern the mathematical model and the rational algorithms or inequalities they specify.

#tbl((1.03fr,.27fr,1.17fr),
 [*Modules under examples*],[*New*],[*Result*],
 [#mono[drive, drive_joint, drive_cert]],[159],[Inverse map, joint radius and finite certificates],
 [#mono[drive_regular, drive_field]],[37],[Cell regularity and uniform controls],
 [#mono[drive_pressure, drive_pressure_fit]],[68],[Exact errors and minimax pressure],
 [#mono[drive_solution, drive_motion, drive_report]],[76],[Flow realization, moving fields and finite pressure bounds])

#slot[What is conditional?][There are 340 new named results. The theorem index and audit report are in #mono[records/drive_report/]. The parameterization fixes the plane orientation, thermodynamics and mechanical couplings. The data are trace quantities at a known sheet parameter, so acquisition may require tracking the sheet. The program does not estimate these data from raw sensor signals. General free boundaries, arbitrary equation residuals and discretization consistency lie outside the proof.]

#slot[Choice of output.][Use the mean profile for a pressure image under the loss of §11. If a subsequent calculation needs a consistent velocity and deformation, choose a certified wave. Re-evaluate the cost for the intended box and time. The increase in §13 is specific to that experiment.]

#sc(16,"Connections to earlier work")

The normal shock relations #refs(1) supply the classical gas setting. Our sensor uses the particular split of the work and heating in this mixture. The model is manufactured to permit exact interrogation of the inverse problem.

State estimation over nonlinear reduced families #refs(2) provides a useful setting for comparing the diameter of a feasible set with the errors attainable by a restricted estimator. Here order and continuity permit exact radii, including for an open feasible set. Transported subspaces #refs(3) and shock shifts in a posteriori analysis #refs(4) motivate retaining front position as a separate source of uncertainty. Our field estimates concern changes within a family of exact solutions. Extending them to independent finite-volume residuals requires a further stability argument.

Machine-checked validation by radii polynomials #refs(5) addresses existence near a numerical approximation. Here the remaining nonlinear equation is scalar, so two secant estimates and a rational residual test suffice. The value of the construction is that a successful test implies statements about a specified flow, all its forward representatives, and its heat ledger.

== References
#tight[
#set text(size:10.9pt)
#set par(leading:5pt,spacing:7pt)
#ref(1)[NASA Glenn Research Center. #link("https://www.grc.nasa.gov/www/BGH/normal.html")[Normal Shock Wave Equations]. Beginner’s Guide to Aeronautics.]
#ref(2)[A. Cohen, W. Dahmen, O. Mula and J. Nichols. #link("https://arxiv.org/abs/2009.02687")[Nonlinear reduced models for state and parameter estimation]. arXiv 2009.02687.]
#ref(3)[D. Rim, B. Peherstorfer and K. T. Mandli. #link("https://arxiv.org/abs/1912.13024")[Manifold Approximations via Transported Subspaces]. arXiv 1912.13024.]
#ref(4)[J. Giesselmann and S. G. Krupa. #link("https://arxiv.org/abs/2306.06538")[Theory of shifts, shocks, and the intimate connections to $L^2$-type a posteriori error analysis of numerical schemes for hyperbolic problems]. arXiv 2306.06538.]
#ref(5)[F. Wang, K. Mischaikow and M. Gameiro. #link("https://arxiv.org/abs/2610.02335")[A Lean 4 Framework for the Radii Polynomial Method]. arXiv 2610.02335.]
]
