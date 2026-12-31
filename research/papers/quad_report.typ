#import "style.typ": *
#show: paper.with(
  id: "WP 54",
  title: "Computing eight heat entries from a moving shock",
  short: "Integration and field error",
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
#set text(size:12.85pt)
#set par(leading:10.3pt,spacing:12pt)
#show math.equation: set text(size:12.25pt)
#show math.equation.where(block:true): set block(above:8pt,below:8pt)


#let overlay-plot(w,h,fs,ts,labels) = block(width:w+64pt,height:h+38pt,above:9pt,below:6pt,breakable:false,{
  let pos(t,z) = (w*t+36pt,h*(1-z)+9pt)
  for (z,l) in labels {
    place(top+left,line(start:pos(0,z),end:pos(1,z),stroke:0.45pt+rule))
    tag(0pt,h*(1-z)+5pt,l)
  }
  for (t,l) in ts {
    place(top+left,line(start:pos(t,0),end:pos(t,1),stroke:(thickness:0.45pt,paint:rule,dash:"dashed")))
    tag(w*t+29pt,h+17pt,l)
  }
  for (f,color) in fs {
    for i in range(160) {
      place(top+left,line(start:pos(i/160,f(i/160)),end:pos((i+1)/160,f((i+1)/160)),
        stroke:(paint:color,thickness:1.5pt,cap:"round")))
    }
  }
})
#let ticks = ((0,[0]),(0.25,[¼]),(0.5,[½]),(0.75,[¾]),(1,[1]))
#let ticks-y = ((0,[0]),(0.5,[½]),(1,[1]))

#label[Abstract] \
We compute a relative Mach number and eight signed integrals for a three-dimensional wave with eleven constituents. A single rational bound covers their combined absolute error. The same trial controls the forward bulk state on every time slice. A centered quartic test reduces the integrations to three real numbers. Their integer precision budgets are optimized jointly. We give a rounded inverse with a uniform quadratic estimate, and a separate integration rule for less structured tests.

= 1#h(.65em)Why compute the entries separately?

Suppose a pressure reading is $5/2$. In the axial example of §28, two entries require a time integral involving an exponential. Their sum is rational. Consequently a solver could reproduce the entire balance exactly and still report both entries incorrectly.

#lead[Result.][For the wave family in §2 the procedure returns all eight rational centers with error bars. For an exact signal it always meets the prescribed positive tolerance. It needs no reference simulation and no exact values of transcendental functions.]

The zero sum of a pair of signed errors is useful for one purpose and insufficient for another. We quantify this distinction for any linear request and for the simultaneous absolute error. This distinction also determines which integrals the solver can omit.

#verified("end_to_end","net_exact","outward_exact")

#sc(2,"What the measurement determines")

Use nondimensional coordinates $z=(t,p_1,p_2,p_3)$, $M,b,a>=0$ and $Y,Z in RR$. Write $x>1$ for the relative normal Mach number,
$ s=M-x, quad p_1=s t, quad f_x=exp((-Z p_2+Y p_3)/x). $
At the specified upstream event the laboratory Mach number is $M$. It can be zero or arbitrarily large. The front separates two extensions of the gas state. The other ten constituents are two sliding states and eight shear states including a liquid and a deforming solid. Their mechanical laws and the transverse profile are fixed as in WP 48–49.

Use $cal(C)_delta (x)$ for the closed solutions #mono[Onset.Closed]. The feedback $delta$ enters an exchange law between two shear constituents. Their energy sum and aggregate current are fixed at a given strength, even when the partition is ambiguous. WP 48 gives distinct solutions with a common initial state for $delta=0$ and $b>0$. WP 53 proves that they agree on the tested heat entries.

#slot[Sensor.][At $(t,p_2,p_3)=(1,0,0)$ on the front take the downstream gas pressure plus $k>=0$ times the shock heating density. The signal is
$ F(x)=P(x)+k H(x), quad P(x)=(4x^2-1)/6, $
$ H(x)=2(x^2-1)^3/(9 x (x^2+2)). $]

The function increases from $1/2$ to infinity with slope at least $4/3$. Given a reading $d$ with absolute error $epsilon>=0$, there is a matching solution at $delta=1/8$ exactly when $d+epsilon>1/2$. Necessity follows from the strict lower endpoint. For sufficiency use the canonical solution at reading $d+epsilon$. Exact data fix a unique strength.
#verified("realization","possible","unique_strength")

#sc(3,"A common guarantee for heat and bulk fields")

Let $R>0$ and take the centered product test $phi$ defined in §5. Use the forward box $B_R=[0,R] times [-R,R]^3$ for fields. The tested integrals extend to negative time. Readouts $e=(e_s,e_t,e_m)$ are supplied in the order space, time and stopped.

#lead[Theorem 1.][Take rational data as in §2 with $d>1/2$, rational $R,e$ and a rational target $tau>0$. Choose an integer order $n>=1$ and any nonnegative refinement index $j$. For any finite list of rational trials the algorithm returns $c>1$, $r>=0$ and rational vectors $y,h$ of length eight. Every $A in cal(C)_delta (x)$ matching the signal satisfies
$ abs(x-c)<=r, quad abs(L_i (A,e)-y_i)<=h_i, $
$ abs(x-c)+sum_i abs(L_i (A,e)-y_i) <= r+sum_i h_i < tau. $
At $delta=1/8$, the difference between the Eulerian bulk fields of $A$ and the canonical solution at $c$ has $L^n$ norm at most $tau$ on $B_R$ and on every spatial slice. Off $abs(p_1-(M-c)t)<=r abs(t)$ its maximum component is at most $tau$ almost everywhere for each of these measures.]

The field norm takes the maximum over all components of twelve blocks per constituent. These include density, velocity, specific energy, pressure, heat flux, deformation gradient, stored energy, viscous and total stress, scalar supply, entropy and pair forces. Singular surface measures are evaluated separately.

#slot[Proof route.][Sections 4–14 compute the ledger at $c$. Sections 15–17 invert the observation. Sections 18–20 combine these two controls with the bulk estimates of WP 53. The theorem also supplies the weak equations for every admissible test.]
#verified("planned","accepted","adaptive_valid","norm")

#sc(4,"A balance with five physical entries")

Let $G$ denote weak thermal growth, $O$ outward transport and $C$ reversible work. Adopt the sign convention of WP 48. For any admissible test the balance reads
$ L=(H_s,H_d,H_f,H_b,H_l,e_s-G,e_t-e_s,e_m-e_t), $
$ sum_i L_i=e_m+O-C. $
The first five entries are shock heat, drag heat, fluid viscosity, solid viscosity and sliding heat. The final three are successive signed differences. Their interpretation requires the three actual readouts. A total energy change alone cannot identify them.

#slot[Five integrals.][Use $lambda= b^2+a^2$. The shock and slip integrands on the sheet are $H(x) f_x phi$ and $2 phi$ with measure $d t thin d p_2 thin d p_3$. Both viscosities use a single bulk integral of $phi$, scaled respectively by $2+2b^2$ and $2b^2+4a^2$. The drag integrand and the weak growth integrand are
$ (4 exp(-4t)+44 lambda p_2^2+N(x,q f_x)) phi, $
$ -E partial_t phi, quad N(x,w)=10w^2-16x w+24x^2. $
Here $q=x$ below the front and $q=(x+2/x)/3$ above it. The aggregate thermal density $E$ is given in §7.]

Thus only five integration problems occur, two on the sheet and three in space-time. For a change from $e$ to $e'$ add the absolute componentwise change of $(0,0,0,0,0,e_s,e_t-e_s,e_m-e_t)$ to the error bars. The exact signal remains fixed in this comparison.
#verified("body_value","shock_value","drag_value","energy_value")

#sc(5,"A test that sees the bulk and the front")

Define the compact quartic by
$ B(u) = max(0,1-(u/R)^2)^2, quad phi(z)= product_(i=0)^3 B(z_i). $
For the maximum metric in space-time the following bounds are used throughout the computation.
#tbl((1.6fr,1fr,1.2fr),
[Quantity],[Bound],[Domain],
[$abs(phi)$],[$1$],[All space-time],
[$norm(D phi)$],[$32/(5R)$],[All space-time],
[Lipschitz constant of $partial_t phi$],[$392/(25 R^2)$],[All space-time],
[Transverse phase],[$(abs(Y)+abs(Z))R$],[Support])

#proof[The derivative of the scalar factor is
$ -4/R dot u/R dot max(0,1-(u/R)^2). $
It vanishes at both endpoints. Its absolute value is at most $8/(5R)$, by the extrema of the cubic on the unit interval and reflection. Its Lipschitz constant is at most $8/R^2$, including point pairs that cross the support boundary. In the time derivative of the product, vary the differentiated factor first, then the other three. This gives $8/R^2+3(8/(5R))^2$. The four first derivatives yield the bound for $D phi$.]

The value at the origin is one. Both $phi$ and its time derivative have rational values at rational tags. These properties allow the same test to be evaluated by the more general grid method in §§21–27.
#verified("test_smooth","envelope_small","time_slope_small","quartic_matches")

#sc(6,"Integrating along the moving sheet")

Write $W=16R/15$, $J=16R^3/105$ and
$ m(q)=integral_RR B(t) exp(q t) dif t. $
Then $W=m(0)$ and $J$ is the integral of $t^2 B(t)$. For $s=M-x$ define the overlap $E(s)=integral_RR B(t) B(s t) dif t$. The upper endpoint in units of $R$ is $h=1/max(1,abs(s))$.
$ E(s)/(2R)= h - 2(1+s^2)/3 h^3 + (1+4s^2+s^4)/5 h^5 $
$ quad quad quad - 2(s^2+s^4)/7 h^7 + s^4/9 h^9. $
This integrates the polynomial product over the intersection of the two supports. It includes a stationary front and the cases $abs(s)=1$.

#let over(t) = {
  let s = 4*t
  let h = 1/calc.max(1,s)
  15/8*(h - 2*(1+s*s)/3*calc.pow(h,3)+(1+4*s*s+calc.pow(s,4))/5*calc.pow(h,5)-2*(s*s+calc.pow(s,4))/7*calc.pow(h,7)+calc.pow(s,4)/9*calc.pow(h,9))
}
#align(center,overlay-plot(310pt,123pt,((over,teal),),((0,[0]),(.25,[1]),(.5,[2]),(.75,[3]),(1,[4])),ticks-y))
#caption[Figure 1.][Overlap $E(s)/W$ against $abs(s)$. At one the front first reaches a wall at the endpoint of the time interval. The overlap stays positive at every finite speed.]

Put $l=-Z/x$, $h_1=Y/x$, $U=m(l)m(h_1)$. The three sheet terms are
$ H_s=H(x) E(s) U, quad H_l=2 E(s) W^2, $
$ C=w(x) E(s) U, quad w(x)=x(x^2-1)/(x^2+2). $
These formulas use the sheet parameter measure in §4. No extra factor from inclination in time is present.
#verified("trace_integral","sheet_profile","slip","shock","closed_work")

#sc(7,"Two symmetries remove the bulk cut")

On the two sides let $P_- =1/2$, $P_+=P(x)$ and use the thermal density
$ E_(±) =13+(2+4 lambda)t - exp(-4t) + P_(±) - arctan abs(p_1-s t). $
The subscript denotes a choice of side. Write $T=m(-4)$ and $I=E(s)W^2$ with the overlap from §6.

#slot[Growth.][Multiply by $-partial_t phi$ and integrate. The map $(t,p_1) ↦ (-t,-p_1)$ preserves volume and reverses the two open cells. The inverse tangent term is even under this map and the time derivative of the test is odd. Their product integrates to zero. For the pressure step, the moving boundary contributes the signed term below. Integration by parts gives
$ G=(2+4 lambda) W^4 + 4 T W^3 - s (P(x)-1/2) I. $]

#slot[Drag.][Put $V=m(2l)m(2h_1)$ and define
$ K(q)=10q^2 V-16x q U+24x^2 W^2. $
For a fixed extension the last term of the drag density in §4 is unchanged by the same reflection. It integrates on its cell to half the full integral. Each extension must be halved separately. Thus
$ H_d = 4T W^3+44 lambda J W^3 $
$ quad + W^2/2 (K(x)+K((x+2/x)/3)). $]

The two bulk viscosity entries are $(2+2b^2)W^4$ and $(2b^2+4a^2)W^4$. These reductions rely on the centered, separable test. A one-sided observation need not cancel the crease or halve the two extensions.
#verified("even_body","crease_integral","pressure_integral","growth","drag")

#sc(8,"Three moment inputs and their exact rank")

At fixed strength, readouts and mechanical parameters, all eight entries are affine in $(U,V,T)$. Put $q_+= (x+2/x)/3$ and
$ A=H(x) E(s), quad B=-8W^2 x(q_+ + x), $
$ C_2=5W^2(q_+^2+x^2), quad D=4W^3. $
In this section $A,B,D$ are response coefficients. The gain estimates of §18 use separate test and phase bounds.

#lead[Theorem 2.][For input differences $(u,v,t)$ the vector of output differences is
$ (A u, B u+C_2 v+D t,0,0,0,-D t,0,0). $
This map has rank three. A linear request with weights $w_i$ is insensitive to the time moment exactly when $w_1=w_5$. It is insensitive to all three inputs exactly when $w_0=w_1=w_5=0$.]

#proof[Subtract the formulas of §§6–7. Strict positivity of $A,C_2,D$ follows from $x>1$, $R>0$ and positivity of the overlap on a neighborhood of zero. The first and sixth entries determine $u$ and $t$, after which the second determines $v$. The weights on the three inputs are
$ a(w)=(A w_0+B w_1,C_2 w_1,D(w_1-w_5)). $
Setting their last component, or all three, to zero gives the stated conditions.]

This is the rank with respect to independent inputs to the affine formula. Varying the physical strength alone cannot vary them independently. The distinction matters for interpreting lower bounds.
#verified("values_difference","injective","temporal_test","kernel")

#sc(9,"The largest simultaneous integration error")

Assume independent bounds $abs(u)<=r_0$, $abs(v)<=r_1$ and $abs(t)<=r_2$ for the three moment errors of §8. For a weight vector $w$ let $a(w)$ be its three coefficients. A separate coefficient $beta$ on $U$ adds $beta$ to $a_0$.

#lead[Theorem 3.][The least uniform error radius of this linear request over the box is $sum_i abs(a_i) r_i$ with the indicated adjustment. The largest possible sum of the eight absolute entry errors is
$ cal(E)(r)=(abs(A)+abs(B))r_0 + abs(C_2)r_1 + 2 abs(D)r_2. $]

#proof[The triangle inequality gives both upper bounds. The signs of the three coefficients of the request prescribe a corner attaining the first bound. For the second choose signs to maximize the drag row. The other two nonzero rows use a single coordinate each, and their magnitudes already reach the individual maxima at that corner.]

#slot[Cancellation.][For the signed total all weights are one. Its exact box radius is $abs(A+B)r_0+abs(C_2)r_1$. The saving against $cal(E)$ is at least $2 abs(D)r_2$. At $Y=Z=0$ we have $U=V=W^2$ exactly, regardless of the precision assigned to them. In this case the net entry, work and transport are rational at any rational strength. Drag and the spatial difference can still have integration errors.]

The worst corner describes a rectangular uncertainty model. The deterministic numerical errors need not realize all possible signs. This is also why the rank calculation does not imply a minimum of three function evaluations for arbitrary algorithms.
#verified("report_iff","joint_corner","optimal","sum_tighter","zero_total")

#sc(10,"Minimum bit allocation")

Let $u_i>=0$ be rational weights and $j_i>=0$ integers. Define
$ D(j)=sum_i u_i / 2^(j_i), quad B(j)=sum_i j_i. $
For all eight entries take $u=(chi(abs(A)+abs(B)),chi abs(C_2),2 abs(D))$, with $chi=0$ when $Y=Z=0$ and one otherwise. For a linear request take absolute adjusted coefficients multiplied by $(chi,chi,1)$ componentwise.

#lead[Theorem 4.][For any positive number of coordinates and any rational $t>0$, a finite integer computation gives the least $B(j)$ such that $D(j)<t$. At this budget the selected vector minimizes $D$ among all vectors with equal or smaller budget.]

#slot[Exchange test.][Set $d_i=u_i 2^(-j_i)$ and $p=max_i d_i/2$. Optimality at a fixed budget is equivalent to $d_i>=p$ for every occupied coordinate $j_i>0$. If one fails this condition, moving one bit from that coordinate to a largest term decreases $D$. Conversely each $j_i$ minimizes $u_i 2^(-r)+p r$ over nonnegative integers $r$, by comparing consecutive differences. Summation proves sufficiency.]

Increment a largest term, choosing the least index in a tie. The exchange test holds initially and survives each increment. This proves fixed-budget optimality. The first feasible vector therefore uses the minimum budget. Section 11 shows how to reach it with few single-bit operations.

This is a discrete resource allocation problem #refs(1). Its objective counts requested moment bits. It excludes guard bits and operation costs.
#verified("balanced_iff","greedy_balanced","greedy_min","minimal","goal_choice")

#sc(11,"Skipping whole levels of the greedy path")

Let $m$ be the number of coordinates. At level $l$ compute each coordinate directly as
$ J_i (l)=min {b in NN : u_i/2^b < t/2^l}. $
Equivalently this is the bit length of $floor(2^l u_i/t)$, assigning zero bits to zero. The strict comparison matters at powers of two.

#proof[At any point before all terms meet the level threshold, a largest term has yet to meet it. No other coordinate can run past its prescribed level. Thus $J(l)$ is exactly the greedy vector at its budget. Neighboring levels differ by at most one bit per component. The level $ceil(log_2 m)$ has total error strictly below $t$.]

Take the last level whose error is at least $t$, or level zero if there is none. No smaller budget than the selected level can work. In the level-zero case each term must individually be less than $t$. At most $m$ more individual increments are necessary, even when the weights differ by thousands of bits.

#tbl((1.3fr,1.35fr,1fr,1fr),
[Weights],[Choice],[Bits],[Bound],
[$(8,1,0)$],[Uniform],[21],[$9/128$],
[$t=1/8$],[Last failure],[11],[$1/8$],
[ ],[Selected $(8,4,0)$],[12],[$3/32$])
#caption[Table 1.][A zero-weight term needs no precision. Uniform here means the same number of bits for every coordinate, including the zero-weight one.]

A skipped coefficient also permits skipping a moment in a linear request. The full ledger computes each of the three inputs once and reuses it across eight components.
#verified("level_eq","level_limit","choose_bracket","choose_optimal","skip_eq")

#sc(12,"An integer exponential evaluator")

For rational $r$ and $j>=0$ return a rational $y$ with $abs(exp(r)-y)<=2^(-j)$. Return one at zero, and zero for nonzero $r<=-j$. Otherwise choose the least $s>=0$ with $abs(r)<=2^s$ and set $b=max(0,ceil(r))$. For a batch, use common bounds and allow $t>=0$ extra halvings.

#slot[Rule.][Put $m=s+t$, $D=j+3+m+2b$, $K=2^D$ and $a/c=abs(r)/2^m$ with $c>0$. Choose the least $N>=1$ satisfying
$ (N+1) 2^D <= 2^(t N) N! N. $
Start at $z=0$. For $i=N,N-1,dots,1$, set $z=K+floor(a z/(c i))$. Then repeat $z=floor(z^2/K)$ exactly $m$ times. Take $z/K$ for nonnegative input or $K/z$ for negative input, rounding down on the mesh $2^(-j-1)$.]

#proof[The tail at the reduced argument is at most $1/K$ by the degree test. The sum of Horner truncations is at most $exp(a/c)/K$. The initial relative deficit is at most $2/K$. Squaring doubles this bound and adds at most $1/K$. After $m$ steps the deficit is at most $(3 dot 2^m-1)/K$. Use $exp(r)<=4^b$ for nonnegative arguments. For negative arguments the approximate positive exponential is at least one, so taking a reciprocal costs at most the preceding relative error. The final rounding fits in the remaining allowance.]

The individual evaluator sets $t=0$. The batch option minimizes $N+m$ under the degree test. For example, it uses 18 stages on $[-12,12]$ at $j=24$, compared with 23 without extra halvings. This criterion counts stages and ignores the varying cost of integer products.
#verified("unit_tail","fixed_step","fixedRise_eq","exponential_spec","grid_cost_iff")

#sc(13,"From exponential errors to moment errors")

Integrating the scalar polynomial against an exponential gives $m(0)=W$. For nonzero $k$ write $a=k R$ and
$ l=a^2-3a+3, quad h=a^2+3a+3, $
$ m(k)=(8R)/a^5 (exp(a)l-exp(-a)h). $
One proof differentiates a polynomial times the exponential and evaluates its primitive at both endpoints. At small $a$ the formula subtracts nearly equal quantities. Fixed floating-point evaluation can therefore lose the desired precision.

#slot[Guard bits.][Set $g(v)=floor(log_2 max(1,floor(v)))+1$ for $v>=0$. Then $v<2^(g(v))$. Two exponential evaluations at precision
$ j+g(abs(8R/a^5)(abs(l)+abs(h))) $
give a rational moment with absolute error at most $2^(-j)$ by the triangle inequality. Subsequent rational arithmetic is exact.]

#slot[Product.][For two moments first compute approximations $a_0,b_0$ at precision zero. The magnitudes of the true factors are at most $abs(a_0)+1$ and $abs(b_0)+1$. Recompute at precision
$ j+g(abs(a_0)+abs(b_0)+3). $
In the difference of products use one exact factor and one computed factor. The latter costs at most one additional unit. This proves the required product error.]

The zero-frequency branch avoids division by zero. Both factors then give an exact product $W^2$. The alternative integration rule of §27 can work with entirely different tests for which no moment formula is available.
#verified("exp_integral","moment_rate","integral_spec","product_spec","evaluated")

#sc(14,"Keeping the physical entries nonnegative")

An error radius larger than a positive integral can permit a negative approximation. For $R=10^(-3)$ and zero requested bits, the direct difference of endpoint terms in §13 gives approximately $-0.136$ for the time moment. We enforce the moment inequalities before forming any entry.

#lead[Proposition.][Write $W=16R/15$. For the exact moments of §8 one has $U>=W^2$, $T>=W$ and $U^2<=W^2 V$. All three inequalities hold for the returned values $(u,v,t)$. The five physical centers are nonnegative, with strict positivity except possibly for solid viscosity.]

#proof[By reflection, $m(k)$ is the integral of the window factor against the average of $exp(k z)$ and $exp(-k z)$. This average is at least one. Integrating $(W exp(k z)-m(k))^2$ against the same factor gives $m(k)^2<= W m(2k)$. Multiply the two transverse inequalities.

For $U$ request one more bit, subtract its new error bound and take the maximum with $W^2$. For $V$ request one more bit and add its new bound. The two products stay exact on the axis. For $T$ take the maximum with $W$. These operations preserve every requested radius. Now $0<u<=U$ and $v>=V$, hence $u^2<=W^2 v$.

The transverse factor of the drag at normal speed $q$ is
$ F = 10q^2 v-16 x q u+24 x^2 W^2. $
By expansion,
$ 5 W^2 F = 50q^2 (W^2 v-u^2)+2(5q u-4x W^2)^2 + 88 x^2 W^4. $
The other signs follow from §§6–7 and the strict positivity of the exposure. A symmetric uncertainty interval can still cross zero.]
#verified("minimum","psd","physical_moments","drag_floor","packet_signs")

#sc(15,"Bracketing the excess above sonic strength")

Put $a=d-1/2>0$ in this section and $z=x-1$. A scale adapted to $a$ and $k$ avoids a fixed absolute starting width. For $b>0$ let $R_n (b)$ be a dyadic number such that
$ b <= R_n (b)^n <= 2^n b. $
For $b>=1$ take exponent $floor(floor(log_2 b)/n)+1$ on the base two. For $b<1$ use $-floor(floor(log_2(1/b))/n)$. Both require only integer bit lengths and division.

#lead[Theorem 5.][Define
$ v=min(3a/4,R_2(3a/2),R_3(9a/(2k))), $
omitting the last argument if $k=0$. Then $v/4<z<=v$. After four ordinary bisections the upper endpoint $y_0$ satisfies $0<=y_0-x<=z/4$.]

#proof[For $u>=0$ direct rational comparison gives
$ 2u^3/9<=H(1+u)<=16u^3/27. $
The pressure increment is $4u/3+2u^2/3$. At $u=v$ at least one of the three lower monomials reaches $a$. The upper monomials at $u=v/4$ are bounded by $a/4$, $a/4$ and $a/3$, respectively. Thus $F(1+v/4)<d<=F(1+v)$. The interval has width $3v/4$, which falls to $3v/64<=z/4$ in four steps.]

For very small $a$ the guarantee scales with $x-1$ even at large heat coefficient. In particular a computed value near one can still resolve the compressive side of the transition.
#verified("roof_bounds","heat_ratio","parts","checked","warmup")

#sc(16,"A uniform Newton inequality")

Let $D=F'$ on $[1,infinity)$. The heat derivative is
$ H'(u)=(2(u^2-1)^2(3u^4+13u^2+2))/(9u^2(u^2+2)^2). $
It increases, and $H'(u)/(u-1)^2$ decreases for $u>1$. To check the signs, cancel the squared factor in the second quotient, differentiate, and expand the numerators in $u-1$. The first has nonnegative coefficients, the second nonpositive coefficients. The pressure slope $4u/3$ has the same two monotonicities.

#lead[Theorem 6.][Let $F(x)=d$, $y>=x>1$ and $N(y)=y-(F(y)-d)/D(y)$. Then
$ 0<=N(y)-x<=(y-x)^2/(y-1). $]

#proof[For $x<=u<=y$ the preceding comparison yields
$ D(y) ((u-1)/(y-1))^2 <= D(u)<= D(y). $
Subtract $D(y)(u-1)^3/(3(y-1)^2)$ from $F(u)$. Its derivative remains nonnegative. Taking the difference at the two endpoints yields
$ (F(y)-F(x))/(D(y)) >= (y-x)(1+q+q^2)/3 $
with $q=(x-1)/(y-1)$. The factor is at least $q$ by $(1-q)^2>=0$. The upper derivative bound gives $(F(y)-F(x))/D(y)<=y-x$. Substitution proves both inequalities.]

This estimate uses the specific rational heat law. The coefficient of $k$ in $D$ can be large, but the relative estimate contains no upper restriction on $k$. Classical multiple-precision Newton algorithms and earlier formal verification provide context #refs(2,3).
#verified("degree_two","minorant_mono","gap_lower","gap_upper","quadratic")

#sc(17,"Directed rounding and a finite count")

Let $b_i=2^(-2^i)$, with $b_0=1/2$ and $b_(i+1)=b_i^2$. At step $i+1$ use mesh $h=v b_(i+1)/16$ and compute
$ y_(i+1)=1+h ceil((N(y_i)-1)/h). $
This is an exact rational operation, including the ceiling. The iterates may repeat. A strict decrease of every rounded iterate is unnecessary.

#lead[Theorem 7.][For all $i>=0$,
$ 0<=y_i-x<= (x-1)b_i/2. $
The least $i$ with $v b_i /2 <r$ suffices for any requested rational radius $r>0$.]

#proof[The initial estimate is Theorem 5. With $z=x-1$ the unrounded error is at most $z b_i^2/4$ by Theorem 6 and $y_i-1>=z$. Rounding adds less than $h<=z b_i^2/4$. Each update remains an upper estimate. The stopping test follows from $z<=v$.]

#tbl((.65fr,1.25fr,2.2fr),
[Step],[Relative bound],[Mesh for the update],
[0],[$2^(-2)$],[Four preliminary bisections],
[1],[$2^(-3)$],[$v 2^(-6)$],
[3],[$2^(-9)$],[$v 2^(-12)$],
[6],[$2^(-65)$],[$v 2^(-68)$],
[9],[$2^(-513)$],[$v 2^(-516)$])
#caption[Table 2.][Bounds relative to the true sonic excess. The count is minimal for the displayed sufficient test. An observed residual may allow earlier termination.]
#verified("raise_bounds","track_bounds","count_iff","value_spec")

#sc(18,"Selecting the radius before iteration")

Set $U_*=1+5v/4$, $S=max(R,M,b,a,U_*)$ and $A_*=(abs(Y)+abs(Z))R$. Use the rational heat gains $g_i$ from WP 53 at strength cap $U_*$ with test bounds $1,32/(5R)$ and phase bound $A_*$. These bounds cover a change of the exact integrals on both sides of the front, including movement of its position. Put $G_*=1+sum_i abs(g_i)$.

#slot[Bulk constants.][Use the common-side Lipschitz bound $L$ and the coarser jump bound $J$ from WP 53 at size $S$, phase $A_*$. Define
$ P_*=(L+J)^n (R+1)((2R)^3+R(2R)^2), $
$ r=min(v/8,tau/(2 G_*),1,tau/(1+L),tau^n/(1+P_*)). $
All denominators are positive. Apply Theorem 7 at this radius and set $c=y_i$. Then $1<c-r$ and $c+r<=U_*$ since $v/4<x-1<=v$ and $0<=c-x<r$.]

#slot[Heat.][Compute the three moments at $c$ with the allocation of §§10–11 for tolerance $tau/2$. For each row add $abs(g_i) r$ to its individual integration cost $l_i$. The resulting rational bars have
$ r + sum_i (abs(g_i)r+l_i) = G_* r + cal(E) < tau. $
The first sum controls physical variation in strength. The second comes from the separate moment errors. Their joint bound is uniform over common readouts.]

The field estimates use the full tolerance $tau$, independently of the sum budget. Section 19 explains the moment bound and the residual test for alternative centers.
#verified("precision_pos","design_spec","budget","covers","within")

#sc(19,"Checking an arbitrary candidate")

Use $r=3(epsilon+abs(F(c)-d))/4$ for a proposed $c>1$. The observation slope in §2 certifies $abs(x-c)<=r$. Use size $S=max(R,M,b,a,c+r)$ for the state, $c+r$ for the heat gains and $G_*=1+sum_i abs(g_i)$. The remaining budget $t=tau-G_* r$ must be positive. Apply §11 at $t$. The resulting packet has budget strictly below $tau$.

#slot[Field check.][For each of the two domains below, take $V$ equal to its volume and $D_0$ an upper bound on the volume of different side assignments. With the refined jump $J_c<=J$ at the trial, require $L r<=tau$ and
$ (L r)^n V+((L r+J_c)^n-(L r)^n)D_0<=tau^n. $]

For time $t'$ let $p_u (t')$ be $(M-u)t'$ clipped to $[-R,R]$. Take $u$ at the two endpoints of $[max(1,c-r),c+r]$. The wrong-side volume at a slice is bounded by $(2R)^2$ times the maximum absolute displacement of $p_u$ from $p_c$. For the uniform slice check take the maximum over time. For space-time integrate each endpoint displacement first, then take the larger integral. Both are piecewise polynomial integrals of clipped lines as in WP 53.

#proof[On matching sides use $L r$. On different sides add $J_c$. Integrating gives the displayed test. The coarser sufficient price in §18 follows from the bounds $r R (2R)^2$ on each slice and $r R^2 (2R)^2$ over space-time, with $r<=1$. Forward agreement transfers these estimates at feedback $1/8$.]

The solver may test a list of candidates. If none passes and the observation is exact, §18 supplies a finite fallback. A failed noisy test leaves accuracy unresolved.
#verified("on_field","from_signal","valid_trial","discounted_budget")

#sc(20,"Work, outflow and the proof of Theorem 1")

For an upper strength $u>=max(x,c)$ bound the transverse exponential by $E_*= (1-A_* /N)^(-N)$ with $N=(floor(A_*)+1)(j+1)$. Then $N>A_*$ and $exp(A_*)<=E_*$. A rational gain for work is
$ G_C=(19/16 E_* + w(u) E_* A_*) (2R)^3 $
$ quad + w(u) E_* 32/(5R) R(2R)^3. $
The first part comes from varying the sheet density. The second accounts for test displacement. WP 53 bounds the derivative of $w$ by $19/16$. The outflow gain is $G_O=G_C+sum_i g_i$.

#slot[One evaluation for the aggregate.][At $c$ set $beta=w(c)E(M-c)$. For work alone use $beta U$. For outflow request the signed total, subtract $e_m$ and add $beta U$. The first coefficient of the adjusted total is $A+B+beta$ from §8. The time coefficient is zero. Use the box cost from §9, then add $G_C r$ or $G_O r$ respectively. These two extra bounds are reported separately from the target on eight entries.]

#proof[For Theorem 1, the canonical solution at the unique strength witnesses consistency. Sections 18–19 certify either branch of the algorithm. Use the triangle inequality with the integral errors in §9, including the readout shift in §4 when necessary. The norm estimate of §19 and the forward agreement from WP 53 give the field result. The closed-solution conditions supply the weak equations and the heat identity. In particular, all assertions use a single trial strength.]

The coating of an arbitrary object, the onset of a new discontinuity or an independently moving free surface would change the equations. These scenarios are outside the class used here.
#verified("reversible_bound","outgoing_bound","transit","net_bound")

#sc(21,"Integrals without the wave symmetries")

Consider the cube $C=[-R,R]^m$ with $R>0$, Lebesgue volume and the maximum distance. For an integer $N>=1$ put $h=R/N$. Divide each axis into $N$ intervals of length $2h$, open on the left and closed on the right. The omitted outer faces are null. With center $z_i$ of each cell $C_i$ and sample $y_i$ use
$ Q=(2h)^m sum_i y_i. $

#slot[Integrated error.][For an integrable $f$, suppose that in each cell, almost everywhere,
$ abs(f(z)-y_i)<=e_i+L_i norm(z-z_i)_infinity + a(z). $
For integrable $a$ the error of $Q$ is bounded by
$ (2h)^m sum_i (e_i+ L_i mu_m (h)) + integral_C a(z) dif z, quad mu_m (h)=m/(m+1) h. $
The last integral can charge an exceptional set where the usual error model fails. A common residual is integrated once.]

#proof[The finite disjoint partition splits the integral. Compare to the constant on each cell, then integrate the error. At radius $s in [0,h]$ the cell volume with distance exceeding $s$ is $(2h)^m-(2s)^m$. Integration of this tail gives $(2h)^m mu_m (h)$. The same argument permits a varying integrable approximation in each cell.]

This first moment improves the bound obtained from $norm(z-z_i)_infinity<=h$. It is also the constant in a worst-case lower bound. No regularity across cells is needed for the integrated estimate itself.
#verified("pieces_ball","cell_moment","integrated_envelope","sharp_weighted")

#sc(22,"The optimal error for noisy point queries")

Take all real functions with Lipschitz constant at most $L>=0$ in the maximum distance. Each sample has arbitrary absolute error at most $epsilon>=0$. A deterministic method may choose its next point using previous answers. It can return any real function of the answers.

#lead[Theorem 8.][With at most $N^m$ samples the least possible uniform absolute integration error is
$ (2R)^m (epsilon+ L mu_m (h)). $
Midpoint sampling attains it. For rational parameters and $m>=1$, a strict bound below $tau$ is possible exactly when
$ t=tau-(2R)^m epsilon > 0, quad N>=1+floor(((2R)^m L m R)/((m+1)t)). $]

#proof[The upper bound is §21. Run any method on all-zero answers and collect the locations $S$. Let $d(z)$ be the distance to $S$ capped at $h$, with constant value $h$ for an empty set. Both functions $plus.minus(epsilon+L d)$ admit the same answers. At radius $s<h$ a union of at most $N^m$ open balls covers volume at most $N^m (2s)^m$. Integrating the complementary volume in the cube gives
$ integral_C d(z) dif z >= (2R)^m mu_m (h). $
At least one integral is missed by its magnitude or more. The strict count follows by solving for the integer $N$.]

The noiseless constant is classical #refs(4). The lower bound permits repeated points and points outside the cube. It does not apply to the much smaller wave family of §2, to derivative queries or to random sampling.
#verified("tent_lb","minimax_lb","midpoint_valid","feasible_iff")

#sc(23,"An amplitude bound changes the weights")

Suppose also $abs(f)<=B$, with $B>=0$. Let $s$ be zero if $epsilon>=B$. Otherwise take $s=h$ if $epsilon+L h<=B$ and $s=(B-epsilon)/L$ in the remaining case. Define
$ cal(B)_m (B,L,epsilon) = N^m ((2h)^m (L s+min(epsilon,B)) + (2s)^m L (mu_m (s)-s)). $

#lead[Theorem 9.][For the same observation model the least worst-case error is $cal(B)_m$. When $epsilon<B$, multiply each center reading by $(2s)^m$ and sum. For $epsilon>=B$, return zero.]

#proof[Use the sample only in the inner cube of radius $s$ and the amplitude bound elsewhere. Integrate as in §21. For the lower bound, replace the function of §22 by $min(epsilon,B)+L min(s,d)$ and its negative. The layer integral ends at $s$. The two calculations give the same expression.]

#let clipcost(t) = {
  let e=1.3*t
  let r=calc.min(1,calc.max(0,(1 - e)/0.7))
  0.7*r+calc.min(1,e)-0.7*calc.pow(r,4)/4
}
#align(center,overlay-plot(292pt,110pt,((clipcost,teal),),((0,[0]),(3/13,[0.3]),(10/13,[1]),(1,[1.3])),ticks-y))
#slot[Error per unit volume.][For $m=3$, $B=h=1$ and $L=0.7$, the optimal weight first decreases at noise $0.3$. It reaches zero at noise $1$. Linear growth of the error has ended before the samples become useless.]
#verified("scalar_iff","cost_full","cost_noise","scalar_rational")

#sc(24,"Cutting cells along a moving graph")

Choose any coordinate in dimension $m+1$. Write $z=(y,s)$ in the resulting order. For $s<=g(y)$ the field has value $a(z)$, elsewhere $b(z)$. In each volume cell $i$ take two values $u_i,v_i$ approximating the respective extensions. In each base cell $k$ take a height $t_k$ approximating the measurable graph.

If the vertical interval in $i$ is $(l_i,r_i]$ use the thickness
$ d_i=max(0,min(r_i,t_k)-l_i). $
The rule sums $(2h)^m (d_i u_i+(2h-d_i)v_i)$. It integrates two constants separated by a coordinate plane exactly at every resolution when the plane height and both states are supplied.

#lead[Theorem 10.][Assume errors on the two sides in cell $i$ are bounded by $L_i$ times center distance plus $e_i$. Use analogous bounds $H_k,eta_k$ in the base for height errors. Take $J_k>=abs(u_i-v_i)$ for every cell over $k$. The absolute integration error is at most
$ sum_i (2h)^(m+1) (L_i mu_(m+1)(h)+e_i) $
$ quad + sum_k (2h)^m J_k (H_k mu_m (h)+eta_k). $]

#proof[First retain the true classification and replace both branches by their samples. Only the active side is charged at each point. The change of decision then costs at most $J_k$ times the affected thickness. On an unrestricted fiber that thickness is $abs(g(y)-t_k)$. Intersection with the box can only decrease it. Apply §21 in the two dimensions indicated by the sums.]

For a moving surface, time can be one of the base coordinates. The theorem uses both branch extensions and a graph reading. A single cell label does not supply this information.
#verified("fibre_volume","cut_value","cut_weighted","planar_exact","cut_rational")

#sc(25,"Optimal integration from height measurements")

Let the two states be known constants $c,d$. Now the only observations are $N^m$ point measurements of height with error at most $eta$. Suppose the graph has Lipschitz bound $H$ on the base cube. Its amplitude need not be bounded there.

#lead[Theorem 11.][The least possible worst-case error is
$ abs(c-d) cal(B)_m (R,H,eta). $
Clip the measured heights to $[-R,R]$ and apply §23 with $B=R$. If the result is $J$, return
$ (2R)^m R(c+d) + (c-d) J. $]

#proof[The lower layer has thickness $R+min(R,max(-R,g))$. Clipping preserves the Lipschitz bound and cannot increase the error of a reading relative to the clipped height. Integrate by fibers and use Theorem 9. For the lower bound restrict true graphs to heights already in the interval. The two opposite functions used in Theorem 9 give the same data. Their integrals differ by twice the proposed error after the affine transformation. This also covers equal states.]

#slot[Four-dimensional example.][Take $R=1$, $N=2$, $m=3$, $c=3$, $d=-2$ and a flat graph at $1/5$. An ordinary center decision returns $8$. The cut rule gives the exact integral $16$. If only $H=4$ and $eta=0$ are promised, the minimax rule returns $9$ for these same readings, with worst error $155/4$ over the class.]

Changing the promised class changes the best rule. In particular, the minimax height theorem makes no assertion of optimality for unknown varying fields on both sides.
#verified("graph_affine","height_attained","height_lower","height_minimax_iff")

#sc(26,"Evaluating the branch samples")

For a fixed rational strength $c>1$ return to the five integrals of §4. The sheet terms use the midpoint rule in three variables. The test integral uses four variables. The drag and energy terms use §24 with exact height $(M-c)t$ at every base tag. Both sides of each volume cell can be evaluated even when the cell is cut.

#slot[Data for the test.][Assume a compactly supported $C^1$ test in the cube with bounds $B,D$ for its value and derivative. Require a Lipschitz bound $H$ for its time derivative on the cube and exact rational evaluations of both the test and that time derivative at rational coordinates. The quartic in §5 meets these requirements.]

Three additional scalar evaluations are needed. Use §12 for the transverse exponential and the factor $exp(-2t)$. For the crease in the energy one needs $arctan abs(p_1-(M-c)t)$. To compute an arctangent first take a nonnegative argument $z$. While $z>1/4$, replace it by
$ (z-1/2)/(1+z/2) $
and add $arctan(1/2)$ to the account. Each step preserves the arctangent identity. It leaves $z>=-1/4$ and the successive upper bounds are $2,3/4,1/4$.

#proof[For error $2^(-j)$ use the odd Taylor polynomial with $floor((j+5)/2)$ terms for $1/2$ and $floor((j+6)/4)$ terms for the final argument. Integer Horner steps with $j+4$ fractional bits, including downward rounding at negative values, bound each evaluation error by $2^(-j-3)$. There are at most four contributions. Rounding their sum down to the grid with step $2^(-j-1)$ completes the bound. Restore the sign.]
#verified("crop_spec","oddEval_eq","residual_spec","angle_spec","samples_valid")

#sc(27,"Choosing a finite integration grid")

For each elementary expression record a bound on magnitude and a bound on the change divided by an input tolerance. If two factors have bounds $(A,L)$ and $(B,G)$, the product uses $(A B,A G+B L)$. We use this rule twice. Vary the position while holding the branch fixed. Then hold position fixed and vary only the three transcendental evaluations of §26. Clip each approximation to its known magnitude range before using the rule.

#slot[Five error bounds.][Let $v_i$ be the resulting error bounds in order of sheet heat, drag, test integral, slip and energy against $partial_t phi$. The sum of the eight bounds is
$ v_0+v_1+(2+4(b^2+a^2))v_2+v_3+v_4. $
For each cut integrand the contrast bound uses twice a common magnitude bound on branch samples. The height error at base tags is zero. The only geometric term in §24 comes from the slope $abs(M-c)$.]

#lead[Theorem 12.][With $N$ cells per axis and tag precision $j$, the above certificate equals $P/N+Q 2^(-j)$ for nonnegative rational costs $P,Q$ independent of $N,j$. Its strict test below $tau$ holds exactly when
$ Q 2^(-j)<tau, quad N>=1+floor(P/(tau-Q 2^(-j))). $]

#proof[Apply §§21 and 24. Each mean distance is proportional to $1/N$. Every point error is a constant times $2^(-j)$. Apply the linear combination above and rearrange. Choosing $j=g(Q/tau)$ with §13 gives a finite grid for every $tau>0$.]

This least count is specific to the sufficient certificate. The cost of visiting $N^4$ cells can make the general rule impractical even when the specialized method of §14 needs only three moments.
#verified("five_errors","propagate","split_total","accuracy_iff","finite_grid")

#sc(28,"A computed three-dimensional example")

Use $d=7/3$, $k=2$, $tau=10^(-6)$, $R=1$ and field order two. Take
$ (M,Y,Z,b,a)=(3,1/4,-1/2,1/3,0), quad e=(3/2,-1/4,13/4). $
The front reconstruction uses four bisections and six Newton updates. The rounded residual passes before the seventh update. The three precisions are $27,26,25$. The upper bound on strength error plus the eight absolute errors is smaller than $9.54 dot 10^(-7)$.

#tbl((1.6fr,1.3fr,1.3fr),
[Output],[Lower],[Upper],
[Relative Mach],[1.75451248708],[1.75451248709],
[Shock heat],[0.1836284389],[0.1836284413],
[Drag heat],[87.95920808],[87.95920971],
[Fluid viscosity],[2.8767517146],[2.8767517147],
[Solid viscosity],[0.2876751714],[0.2876751715],
[Slip heat],[1.6284615799],[1.6284615800],
[Space less growth],[−14.73259238],[−14.73259208],
[Time less space],[−1.75],[−1.75],
[Stopped less time],[3.5],[3.5],
[Signed total],[79.95313290],[79.95313424],
)
The displayed enclosures are rounded outwards. In the forward box at feedback $1/8$, the integral of the squared state error is below $2.05 dot 10^(-13)$. The analogous bound on each slice is $5.11 dot 10^(-13)$. These numbers are squared moments.

#slot[Axial check.][At $k=0$, $d=5/2$, $R=1$ and zero flow parameters and readouts, the rational strength $2$ gives signed total $33188416/354375$. Work is $40064/70875$. With target $10^(-4)$ the drag and spatial entries each have radius $1/27000$. Their common time uncertainty cancels from the total exactly.]

#sc(29,"Iteration counts and local timings")

All cases use $R=1$, order two and zero readouts. The first two cases use the axial and vortex data of §28 respectively. For the weak signal take $k=9$, $d=1/2+10^(-20)$, $tau=10^(-8)$ and flow $(1,10^(-5),0,0,1)$. For the large signal take $k=10^(-4)$, $d=10^9$, $tau=10^(-6)$ and flow $(10,-3,1,2,3)$.

#tbl((1fr,1fr,1fr,1fr,1fr),
[Case],[Halvings],[Newton],[Binary ms],[New ms],
[Axial],[68],[7],[0.574],[0.170],
[Vortex],[82],[7],[0.837],[0.226],
[Weak],[76],[4],[1.068],[0.168],
[Large],[287],[9],[8.771],[0.393],
)
The table compares inversion to the same planned radius. Binary search starts on $[1,1+d]$. The new column includes four initial halvings and the displayed number of rounded Newton updates. Neither column includes selecting the radius.

#tbl((1fr,1.4fr,1.3fr,1.3fr),
[Case],[WP 53 + heat],[Planned],[Adaptive],
[Axial],[1.886],[1.039],[0.440],
[Vortex],[2.679],[1.593],[2.345],
[Weak],[7.395],[2.145],[2.688],
[Large],[27.164],[6.491],[16.815],
)
These are full calculations in milliseconds. WP 53 receives half the tolerance and uses the present heat integrator for the other half. The methods return different auxiliary quantities. Testing every candidate can cost more than completing all planned steps.

Medians of 31 rotated trials after warmup, CPython 3.12.14 on an Apple M4 Max, under shared load. These elapsed times concern the rational estimator only. They measure no mesh simulation or general flow solver.

#sc(30,"What has been checked")

The Lean entry #mono("quad_report") brings 39 new source files and 755 named theorems into one dependency graph. The accompanying table pairs each new result with an article section. The proof starts from the driven, closed family of WP 49. The field constants and the tested change under front displacement are from WP 53.

#slot[Logical scope.][All exact-data statements quantify over permitted rational inputs with no upper bound on their sizes. Termination is for the mathematical algorithm with arbitrary integer resources. The numerical field is the canonical trial at rational strength. Its point values can involve real functions. The rational output consists of the strength, integrals, cost bounds and field error estimates.]

#slot[Finite resources.][The Python implementation guards power sizes and working precision. An optional trial can exceed a guard solely because a residual denominator is large. With noiseless automatic input the solver can then use the planned construction. A requested individual trial, a noisy input or a failure in the planned computation retains its own failure status. Failure to certify does not prove nonexistence.]

#slot[Reproduction.][The example code includes an independent integration check using positive even power series for the true moments. A further development check compared the Lean evaluator and Python on 120 cases, including exact, noisy and near-sonic data. All 5,760 rational output fields agreed. These comparisons cover examples and do not certify the interpreter, input files, numerical transcription or elapsed time.]

In particular the weak equations and heat identity are properties of the supplied wave model. Full boundary data, freely varying front topology and the back reaction of a general elastic solid would require additional equations and estimates.

#sc(31,"Relation to earlier work")

Greedy allocation of integer resources has a substantial literature #refs(1). Here the levels are dyadic and the costs follow from a three-column moment map. Multiple-precision root finding and formal proofs of Newton iteration supply precedents #refs(2,3). We used the measured response to bound both the starting interval and every rounded step.

The integration constant in §22 occurs in optimal integration of Lipschitz functions #refs(4). High-order quadrature on implicit domains #refs(5) addresses much richer geometries. Our cut calculation uses an explicit graph and two branch evaluations. Earlier work includes verified definite integration in Coq #refs(6) and interval arithmetic in Lean #refs(7). The present results concern a specified composition of inversion, evaluation and field estimates. Priority for this combination is unestablished.

== References
#tight[
#set text(size:10.6pt)
#set par(leading:4.9pt,spacing:7pt)
#ref(1)[A. Federgruen and H. Groenevelt. #link("https://business.columbia.edu/sites/default/files-efs/pubfiles/4071/federgruen_greedy_procedure.pdf")[The Greedy Procedure for Resource Allocation Problems. Necessary and Sufficient Conditions for Optimality]. Operations Research 34 (1986).]
#ref(2)[R. P. Brent. #link("https://arxiv.org/abs/1004.3412")[Multiple-precision zero-finding methods and the complexity of elementary function evaluation].]
#ref(3)[N. Julien and I. Paşca. #link("https://www-sop.inria.fr/marelle/Exact_Newton/main.pdf")[Formal verification of exact computations using Newton’s method].]
#ref(4)[E. Novak. #link("https://arxiv.org/abs/1908.05943")[Algorithms and Complexity for Functions on General Domains]. Theorem 2, equation (11).]
#ref(5)[R. I. Saye. #link("https://arxiv.org/abs/2105.08857")[High-Order Quadrature on Multi-Component Domains Implicitly Defined by Multivariate Polynomials].]
#ref(6)[A. Mahboubi, G. Melquiond and T. Sibut-Pinote. #link("https://guillaume.melquiond.fr/doc/16-itp-article.pdf")[Formally Verified Approximations of Definite Integrals].]
#ref(7)[#link("https://github.com/alerad/leancert")[LeanCert]. Lean 4 interval arithmetic and integration software.]
]
