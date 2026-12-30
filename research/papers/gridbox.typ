#import "style.typ": *
#show: paper.with(
  id: "WP 38",
  title: "Resolving the sign of a heat increment",
  short: "Sharp mesh bounds and certified rounding",
  date: "30 December 2026",
)
#set text(size:11.7pt)
#set par(leading:7pt,spacing:9pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let note(body)=block(above:7pt,below:6pt,mini(body))
#let pin(body)=text(font:"DejaVu Sans Mono",size:8.4pt,body)
#label[Abstract] \
A heat balance on a moving slab has three signed numerical errors. Their sum can be tiny even when each term is well resolved. For the reduced experiment we prove sharp lower bounds on the combined drag coefficient, enclose six factors and the forward increment with a prescribed absolute width, and retain relative accuracy for a vanishingly small iteration effect. We classify all rational ties. This gives a terminating comparison with any rational threshold and correct rounding to any positive rational unit. Lean checks the results for every finite grid on the specified clock domain. No second trajectory is needed.

= 1#h(.65em)How many sweeps make the drag bias positive?

A scalar mode decays over a panel of duration $h>0$. Its implicit solve is stopped after $j$ residual corrections. Write $a$ for the net drag bias per unit of exact drag heat, measured against the right-endpoint heat sum. Even its sign depends on how the solve is stopped.

#{
  set text(size:9.7pt)
  let X(u)=35pt+473pt*u
  let Y(v)=110pt-57pt*v
  let curve(h,j)={
    let E=calc.exp(2*h)
    let x=(1+ h*calc.pow(h/(1+h),j))/(1+h)
    ((1-x*x)*E - 2*h)/(E - 1)*(1+h)*(1+h)/h
  }
  box(width:100%,height:177pt)[
    #place(top+left,head[Scaled bias #h(3pt) $a (1+h)^2/h$])
    #place(top+left,dx:232pt,text(fill:rust,weight:"bold")[One sweep])
    #place(top+left,dx:336pt,text(fill:teal,weight:"bold")[Two sweeps])
    #for v in (-.5,0,.5,1,1.5) {
      place(top+left,dx:0pt,dy:Y(v)-5pt,box(width:28pt,align(right,text(fill:grey,str(v)))))
      place(top+left,line(start:(X(0),Y(v)),end:(X(.8),Y(v)),stroke:if v==0 {.8pt+grey} else {.46pt+rule}))
    }
    #for v in (0,.2,.4,.6,.8) {
      place(top+left,dx:X(v)-12pt,dy:146pt,box(width:24pt,align(center,text(fill:grey,str(v)))))
      place(top+left,line(start:(X(v),Y(1.5)),end:(X(v),Y(-.5)),stroke:.46pt+rule))
    }
    #for (j,col) in ((1,rust),(2,teal)) {
      for i in range(1,200) {
        let l=i/250
        let r=(i+1)/250
        place(top+left,line(start:(X(l),Y(curve(l,j))),end:(X(r),Y(curve(r,j))),stroke:1.65pt+col))
      }
    }
    #place(top+left,dx:X(.353092496)-2.65pt,dy:Y(0)-2.65pt,circle(radius:2.65pt,fill:rust))
    #place(top+left,dx:X(.353092496)+7pt,dy:Y(0)+5pt,box(fill:white,inset:1pt,text(fill:rust)[0.353092495…]))
    #place(top+left,dx:182pt,dy:163pt,text(fill:grey)[Panel duration $h$])
  ]
}
#caption[Figure 1.][One panel. The optimal lower constants are $-1/2$ for one sweep and $1/2$ for two or more, over *all* panel counts. The curves sample the formula of Section 2. Section 12 encloses the one-sweep crossing within $10^(-90)$.]

#lead[Decision problem.][Can the sum of the three errors be compared exactly to a rational tolerance on the chosen grid? A positive drag bias alone cannot decide this. The spatial error competes with it. Sections 8–11 give both a width guarantee and a terminating order test.]

A rounded zero has two meanings worth separating. One test here has exactly zero stopped gain. Another has a strictly negative damping effect that rounds to zero at 96 decimal places. The certificates distinguish them even on a grid with $10^(20)$ sweeps per panel.


== Scope
The data are rational, the duration satisfies $0<T≤100$, and layer, panel and sweep counts are unbounded integers subject to positive layer and panel counts and nonnegative sweeps. In the spirit of using formal identities to check simulations [1], we isolate a quantity the model determines directly. The result tests a particular balance on a moving slab. Replacing its evolution law, quadrature or stopping rule changes that quantity.

#linebreak-section(2)[From the stopped mode to a scalar increment]

The reduced experiment in KASUMI WP 36 has a grid $(m,n,j)$ of layers, time panels and sweeps. All quantities are nondimensional. Set the panel duration $h=T/n$, $N=2n$ and
$ b=1/(1+h), quad r=h/(1+h), quad theta=b+r^(j+1), quad P=e^(-2h), quad L=1-P^n. $
The positive $L=1-e^(-2T)$ is the fraction of squared amplitude lost by an exact mode $x(t)=x(0)e^(-t)$. Given the old value $x$, backward Euler solves $(1+h)y=x$. Start with $y_0=x$ and perform $j$ sweeps
$ y_(i+1)=y_i-((1+h)y_i-x)/(1+h)^2. $
The residual is multiplied by $r$ each time. Thus $y_j=theta x$, and $b$ is the multiplier for a fully solved step. Zero sweeps give $theta=1$. For all finite $j$, $0<b<theta≤1$.

== The six factors
Right-endpoint quadrature of the instantaneous loss $2x(t)^2$ gives $c L x(0)^2$, since $2h sum_(i=1)^n P^i=c (1-P^n)$. Normalize the other losses by $L$ as well.
$ c=(2h)/(e^(2h)-1), quad B=(1-b^N)/L, quad A=(1-theta^N)/L, $
$ f=B-c, quad g=A-B, quad a=A-c=f+g. $
Here $c$ measures the quadrature, $B$ the implicit solve and $A$ the stopped solve. The differences $f$ and $g$ isolate drag errors in time integration and in the iteration. Lean calls the six readings #pin[cut], #pin[exact], #pin[gain], #pin[speed], #pin[damping] and #pin[net], in that order. The label #pin[exact] refers to solving the implicit equation exactly.

#lead[Proposition 2.1.][For rational amplitudes $U,C$ and coefficients $nu,k$, define
$ K=(C T)/(12m^2) (2nu-k (T+h)/2), quad D=U L. $
The seventh reading, #pin[probe], is the signed forward increment
$ Delta=U (1-theta^N-c L)-K=a D-K. $
For legal slab data with the amplitudes in Section 3 this equals the increment of the discrete comparison itself.]

#proof[In the slab, the input amplitude squared is $U$. The numerical release telescopes to $U (1-theta^N)$. The two contributions subtracted from it are the right sums of the exact modal loss and of $C (2nu-k t)/(12m^2)$. The second sum uses $h sum_(i=1)^n i h=T (T+h)/2$. The closed expression extends algebraically to either sign of the four rational inputs.]

== Which limits remove which errors?
For fixed $T$, increasing $n$ sends $c$ toward one. For fixed $h$, increasing $j$ sends $theta$ toward $b$. In contrast, increasing $m$ only reduces the $K$ term. The formula distinguishes refining the grid from increasing the arithmetic precision. The latter changes the width of a computed enclosure at exactly the same $(m,n,j)$.

#note[Source links in the claim index include #pin[Port.sweeps], #pin[Port.total_port] and #pin[SurveyApp.closed_output]. Negative test inputs to the scalar formula need no physical interpretation.]

#linebreak-section(3)[The five heat loads and three signed errors]

On the moving slab of #pin[Rail.AppMaterial], let $M≥0$ denote the imposed laboratory Mach number and $M_s>1$ the upstream normal Mach number in the shock frame. Both are prescribed on #box[$x_2=-1/2$], together with arbitrary signed incident curl. For gas exponent $gamma>1$, material exponent $gamma_m>1$, offset $pi_0≥0$, density $rho>0$, radius $R>0$ and length $ell>0$, put
$ d=(2(M_s^2-1))/(gamma+1), quad p_0=1/gamma+pi_0, quad K_m=gamma_m p_0+(gamma_m+1)d/2, $
$ chi=K_m/(K_m-d), quad cal(M)=2 ell R rho (1+chi), quad U=cal(M) W^2, quad C=cal(M) alpha^2. $
Drift $W$, shear $alpha$, viscosity $nu$, stiffness $k$ and slip parameter $s$ are positive. The duration satisfies $T≤nu/k$. Heat capacity and tension are positive, and variation, exchange and the chosen fraction are in $(0,1)$. The energy offset is unrestricted. Both reinforcement choices are covered. For $z=sqrt(rho K_m)$ and $sigma=ln((p_0+d)/p_0)-gamma_m ln chi$, take the solid shock heat parameter $q$ in
$ 0<q< min(d^2/(2z), (z (p_0+d) sigma)/(rho chi (gamma_m-1))). $
The upper limit is #pin[Rail.Stability.cap]. The chosen fraction times that limit is admissible.

#lead[Theorem 3.1.][Let $H$ be shock heat and $J$ interface slip heat. The discrete balance reading is
$ H+D+F+S+J + X+Y+Z, quad Delta=X+Y+Z, $
where the other physical loads are drag $D=U L$, fluid viscosity $F=C nu T/3$ and solid viscosity $S=7C (nu-k T/2)T/3$. All five are positive, $J=cal(M) nu alpha s T$ and $7F≤2S<14F$. The signed errors in space, time and iteration are
$ X=-(F/4+S/28)/m^2, quad Y=f D+(F/4-S/28)/(n m^2), quad Z=g D. $
They satisfy $X<0$, $0<Y≤h D+F/(4n m^2)$ and $-r^j D≤Z<0$.]

#proof[The slab integrals give $D,F,S,J$. Matching them to the mode with amplitude $sqrt(cal(M)) W$ gives the eight coordinates by #pin[SurveyApp.as_eight]. Substitution yields $X+(F/4-S/28)/(n m^2)=-K$. The identity for the reading follows by summing the coordinates. The sign bounds follow from $0<f<min(h,1)$ and $-r^j<g<0$. For the latter, $theta=r^j+(1-r^j)b$, so convexity gives $theta^N-b^N≤r^j (1-b^N)<r^j L$.]

The balance reading adds exterior outflow to the increment and subtracts reversible work. Physical storage is unchanged, so the increment equals the sum of the signed errors.

#tbl((1.1fr,2fr,2fr),
  [Error],[Comparison],[Dependence at fixed $T$],
  [Space $X$],[Midpoint layers vs. slab],[Proportional to $m^(-2)$],
  [Time $Y$],[Implicit steps vs. exact mode],[Drag bias plus shear lag],
  [Iteration $Z$],[Stopped vs. solved steps],[Magnitude below $r^j D$],
)
#caption[Table 1.][The errors compare adjacent approximation stages.]

== What can cancel?
For positive real heat loads, put $K_star=(1-1/n)F/(4m^2)+(1+1/n)S/(28m^2)$. Then $Delta=0$ exactly when $a>0$ and $D=K_star / a$. Here $K_star=K$. Rational slab data rule out that equality by Section 10, yet Section 12 shows the practical danger of near cancellation. No measured value of $H$ or $J$ enters the comparison.

#linebreak-section(4)[The sharp uniform lower constant]

Define $a_(n,j) (h)=a$ by Section 2. Consider the lower inequality
$ beta h/(1+h)^2 ≤ a_(n,j) (h). $

#lead[Theorem 4.1 (sharp mesh bound).][Fix $j$ and $beta in RR$. The inequality holds for all $h>0$ and $n≥1$ exactly in the following cases.
$ (j=1 " and " beta≤-1/2) quad "or" quad (j≥2 " and " beta≤1/2). $
The same characterization holds on the smaller domain of all grids with rational $0<T≤100$ and $h=T/n$. No finite lower constant works for $j=0$.]

== Reduction to one panel
For $j≥1$, write $Q_j=theta^2$. Then $0<P<b^2<Q_j<1$ by $e^h>1+h$. At fixed $h$ the ratio $(1-Q_j^n)/(1-P^n)$ is strictly increasing in $n$. Indeed, after factoring out $(1-Q_j)/(1-P)$, the ratio of geometric sums is a weighted mean of $(Q_j/P)^i$ for $0≤i<n$ with weights $P^i$. The next term exceeds that mean. More sweeps strictly decrease $Q_j$, increasing $a$. For the lower bounds we therefore need only $n=1$ and $j=1,2$. This monotonicity holds at fixed $h$, so increasing $n$ here also increases $T$.

== A quadratic test for the two lower bounds
Set $E=e^(2h)$, $E_0=1+2h+2h^2$, $mu=h/(2(1+h)^2)$ and $z_j=1-Q_j$. Directly
$ (E-1)a_(1,j) (h)=z_j E-2h, quad mu (E_0-1)=h^2/(1+h). $
Substituting $theta$ and clearing positive denominators gives
$ z_2 E_0-2h = h^2 (1+6h+16h^2+22h^3+16h^4+6h^5)/(1+h)^6 ≥ h^2/(1+h), $
$ z_1 E_0-2h+mu (E_0-1)=h^3 (3+5h+3h^2)/(1+h)^4 > 0. $
Since $z_2≤1-P≤2h$, the first inequality implies $z_2≥mu$. Both tests persist for $E≥E_0$ by their slopes $z_2-mu≥0$ and $z_1+mu>0$. This proves the required floors.

== Sharpness without real-valued clock inputs
The rectangle estimate $(1-h)E≤1+h$ gives
$ a_(1,1) (h) ≤ (h(-1+2h+4h^2+2h^3))/(2(1+h)^3), quad a_(1,j) (h) ≤ (h(1+2h))/(2(1+h)). $
For $0<h≤1$ the scaled values are thus at most their proposed floors plus $5h$ for $j≥1$. Arbitrarily small positive rational $h=T$ exclude every larger constant. For $j=0$, $a=-c≤h-1$ and the scaled bias is unbounded below as $h$ decreases to zero. $square.stroked.small$


== A sufficient test before evaluating the stopped power
If $j≥2$ and $mu D>K$, the increment is positive by Theorem 4.1. This inexpensive sufficient condition omits $theta^N$. Failure of the test leaves the sign open. For $j=0$ and positive loads the answer is always negative.

#linebreak-section(5)[Rational intervals and exponential evaluation]

We use rational endpoints, following the interval proof strategy of Daumas, Lester and Muñoz [2]. Arb uses midpoint and radius [3]. Here an endpoint is particularly useful because it can itself be the witness for a strict comparison.

Write $I=[I^-,I^+]$, $w(I)=I^+-I^-$ and $[x]$ for a singleton. Containment of a real value implies ordered endpoints. Multiplication takes the extreme values of all four corner products. The checked quotient rejects exactly those divisor boxes containing zero. On ordered boxes,
$ w([q] I)=abs(q) w(I), quad w(I J)≤w(I)+w(J) quad (I,J subset.eq [0,1]). $
The second inequality follows by adding and subtracting $I^- J^+$ from the product width. For $p≥0$ set $tau=2^(-p)$. Rounding to the next multiple of $tau$ on each outward side adds less than $2 tau$ in width. For nonnegative grid integers $u,v$, a product is implemented by rounding $u v/2^p$ down or up to an integer and interpreting it in units of $tau$.

== A fixed series, a variable number of squarings
Taylor evaluation with argument reduction is well established [4]. For $q in QQ$, $abs(q)≤200$, choose $ell=floor(p/16)+8$ and $z=abs(q)/2^ell≤1$. Enclose $e^z$ by
$ [s,s+2z^(16)/16!], quad s=sum_(i=0)^(15) z^i/(i!). $
The positive tail is bounded by twice its first term. Compute both endpoints by integer ratios, round outward once, then square $ell$ times with directed products. For $q<0$ reciprocate the result exactly, reversing the endpoints. The lower endpoint stays at least one until that last operation, so the reciprocal is always defined.

#lead[Lemma 5.1.][Let $I_p (q)$ denote this enclosure and put
$ E_p=4^ell (2 (200/2^ell)^(16)+8 tau). $
Whenever $E_p≤1$ (in particular for $p≥32$), the exponential is enclosed and
$ w(I_p (q))≤E_p I_p (q)^- ≤ E_p (11/4)^(200). $]

#proof[The seed width is at most $2 (200/2^ell)^(16)+2 tau$. If the upper endpoint is at most $(1+t)$ times the lower and $5 tau≤t≤1$, an exact square has ratio at most $1+3t$. The two directed products cost at most $(1+3t)tau+tau≤5 tau$, absorbed by $t$ times the new lower endpoint. Iterate the resulting factor $1+4t$. Inversion preserves the endpoint ratio.]

#note[At 240 bits the relative width is at most $10^(-55)$ throughout the domain. At 576 bits the same absolute bound holds. The interval-input variant adds endpoint errors and the input width times its upper output endpoint.]


== Corner cases checked by evaluation
For $x in [-2,3]$ and $y in [-5,-4]$, the bounds are $x y in [-15,10]$ and $x/y in [-3/4,1/2]$. A divisor ending exactly at zero is rejected even if its interior has fixed sign. Rounding $[-1/3,1/3]$ outwards at $p=2$ returns $[-1/2,1/2]$. In a separate interval test, the exponential maps $[-1/20,1/20]$ inside $[0.95,1.06]$ at $p=240$.

#linebreak-section(6)[Powers that almost coincide]

The iteration term involves $theta^N-b^N$. Two independently rounded powers can have a difference interval containing zero. To preserve the exact small factor, evaluate a polynomial divided difference at the same time as the powers.

== A binary recurrence valid on the diagonal
Let $d_0 (x,y)=0$ and $d_(i+1) (x,y)=x d_i (x,y)+y^i$. Induction gives
$ (x-y)d_i=x^i-y^i, quad d_(i+1) (x,x)=(i+1)x^i, $
$ d_(i+k)=d_i x^k+y^i d_k. $
The last formula is the divided-difference product rule [5] for monomials. The recurrence involves no division by $x-y$. Starting with $(x,y,1)$ at exponent one, compose the triples for $i,k$ by multiplying the two power coordinates separately and using the last formula for the third. Halve the desired exponent recursively, double once, then compose with the base if the exponent is odd. The exponent-zero triple is $(1,1,0)$.

#lead[Theorem 6.1.][For boxes $I,J subset.eq [0,1]$ containing $x,y$, let $lambda=max(w(I),w(J))+4 tau$. Outward evaluation of the triple at $i≥1$ encloses $x^i,y^i,d_i$. Each power box $V_i$ lies in $[0,1]$, and the divided-difference box $S_i$ lies in $[0,i]$. Their widths obey
$ w(V_i)+2 tau≤i lambda, quad w(S_i)≤i (i-1)lambda. $]

#proof[At exponent one, rounding the input costs at most $2 tau$, and the slope is the singleton one. For two power boxes at positive exponents $i,k$, the product width is at most the sum of their widths plus $2 tau$ for directed rounding. This leaves the required $2 tau$ reserve. A directed product of $S_i$ and $V_k$ has upper endpoint at most $i$, since the bound $i$ is exactly representable. Its width is at most
$ w(S_i)+i w(V_k)+2 tau ≤ w(S_i)+i k lambda. $
Adding the two terms of the product rule therefore costs at most
$ (i (i-1)+k (k-1)+2 i k)lambda=(i+k)(i+k-1)lambda. $
Induction through the binary recurrence gives the result. The two power coordinates agree with separate calls to the power routine.]

== Absolute width can conceal the sign
For a point in $[0,1]$, $p≥208$ gives power width at most $10^(-55)$ up to exponent 2,000,000. At $p=208$ the power of $1/2$ at that exponent returns $[0,2^(-208)]$, although the true value is strictly positive. This is the same failure of relative resolution that motivates the factored damping representation.


== Counted products
The binary chain for $N=2n$ has at most $2 floor(log_2 N)$ compositions. Each needs four products in each rounding direction. The implementation also uses a binary power for $r^j$ when $j>32$. Thus #pin[binaryProducts_bound] counts at most
$ 16 floor(log_2 (2n))+cases(0 & j≤32, 4 floor(log_2 j) & j>32) $
directed products in these chains. The count excludes setup, exponential evaluation, exact rational operations (including small powers), additions and storage. Operand sizes also matter. This is an operation count for two recurrences, with no runtime or bit-complexity guarantee.

#linebreak-section(7)[One preparation for multiple amplitudes]

Fix $p$, $T$ and the grid. Write $bold(z)$ for a box containing $z$. When analytic bounds and interval evaluation both enclose a value, intersect their boxes. This preserves containment without increasing width. For nonnegative $I$ and strictly positive $J$, use $I/J=[I^-/J^+,I^+/J^-]$.

== Shared computation
Build $bold(L)$ from $1-I_p (-2T)$ and enclose the denominator of $c$ by $I_p (2h)-1$. Use the following bounds before dividing. A lower bound taken from analysis avoids losing the denominator when $T$ or $h$ is small.
$ (2T)/(1+2T)≤L≤min(1,2T), quad e^(2h)-1≥2h(1+h), quad 1-h≤c≤b. $
Let $delta=r^(j+1)$. Enclose it by a singleton for $j≤32$, otherwise by $[r]$ times the directed power box for $r^j$. In both cases $bold(delta) subset.eq [0,r]$. Apply Section 6 to $[b]+bold(delta)$ and $[b]$ at exponent $N$, yielding the stopped and implicit power boxes $V_theta,V_b$ and slope box $S_N$. Denote the restricted losses in the first two rows below by $J_b$ and $J_theta$.

#tbl((1.15fr,1.7fr,2.1fr),
  [Quantity],[First enclosure],[Additional restriction],
  [$1-b^N$],[$1-V_b$],[$[r,1]$],
  [$1-theta^N$],[$1-V_theta$],[$[r b,1]$ if $j>0$, else $[0]$],
  [$B,A$],[Each loss divided by $bold(L)$],[Use the restricted losses],
  [$f$],[$bold(B)-bold(c)$],[$[max(mu,h bold(c)^-/2), min(h,1)]$],
  [$a$],[$bold(A)-bold(c)$],[Lower bound $mu$ if $j≥2$],
  [$d_N (theta,b)$],[$S_N$],[Lower bound $N I_p (-2T)^-$],
)
#caption[Table 2.][The restrictions use the real estimates, including $mu$ from Section 4. In the last row, $d_N (theta,b)≥N b^N≥N e^(-2T)$. Denote this tightened slope box by $S'$.]

Return $bold(g)=-(bold(delta) S')/bold(L)$ and also the triple $(r,j+1,S'/bold(L))$. Its meaning is the entire interval $-r^(j+1)(S'/bold(L))$. This interval lies strictly below zero at every precision. For $j≤32$ it equals $bold(g)$. Otherwise the latter may touch zero. Keeping the triple avoids constructing the potentially enormous exact power.

#lead[Theorem 7.1.][#pin[prepare] succeeds exactly for $0<T≤100$. On success, the prepared factors and factored damping agree with their individual evaluators. Store $bold(R)=J_theta-bold(c)bold(L)$, $T/(12m^2)$ and $(T+h)/2$. For every rational $U,C,nu,k$, the returned $[U]bold(R)-[K]$ encloses $Delta$ with exactly the endpoints of the individual increment evaluation.]

#proof[The power coordinates agree by Section 6. The identity $(theta-b)d_N=theta^N-b^N$ supplies $g$. Substitution recovers all individual endpoint formulas. #pin[pairRun_eq] includes failure as well as success.]


== Sign information before a precision target is chosen
Even at $p=0$, the lower endpoints for $c,B,f$ are positive. The lower endpoint for $A$ is positive for $j>0$, and for $j=0$ its entire box is $[0]$ and $bold(a)^+<0$. When $j≥2$, $bold(a)^- > 0$ follows from the sharp bound. In the remaining case $j=1$ we use a comparison. The logical sign certificate for $g$ uses the factored form at any sweep count.

#tight[*Prepared test.* At $p=640$, $T=1/20$ and $(m,n,j)=(4,8,2)$, the same preparation gives exactly $[0]$ for $U=C=0$ and, for $(U,C,nu,k)=(4,1,2/5,1/500)$, an enclosure inside $[z,z+1] times 10^(-42)$ with $z=$ #pin[1025290779685977202437881410026436187583].]

#linebreak-section(8)[Absolute widths at an arbitrary grid size]

Let $R_p=E_p+4 tau$ for the exponential budget of Section 5. To quantify sensitivity to short durations define
$ Phi(t)=1+1/(2t), quad W_0=N^2(j+1), quad G=(W_0+1)Phi(T)+Phi(h). $

#lead[Theorem 8.1.][For $p≥32$, all six returned factor boxes have width at most $G R_p$. The forward box has width at most $abs(U) G R_p$. The bounds hold for every $m,n≥1$ and $j≥0$, on the full rational duration range $0<T≤100$.]

== Propagation of the bounds
*Clocks.* The restricted release has width at most $R_p$ and lower endpoint at least $1/Phi(T)$. For the enclosure $I$ of $e^(2h)-1$, Section 5 gives $w(I)≤R_p (I^-+1)$. Since $I^-≥2h$, its relative width is at most $Phi(h)R_p$. Taking the reciprocal preserves the endpoint ratio, so $w(bold(c))≤Phi(h) R_p$ by $c≤1$.

*Powers.* We have $w(bold(delta))+4 tau≤(j+1)R_p$. This follows from the power width bound for $r^j$ and $r≤1$, and holds trivially in the exact branch. Each loss has width at most $N(j+1)R_p$. Moreover,
$ w(bold(delta) S') ≤ w(S')+N w(bold(delta))≤W_0 R_p. $
The first step uses $bold(delta)^+≤1$ and $(S')^+≤N$. The second uses Section 6.

*Quotients.* Let $I$ be any of the two loss boxes or the product $bold(delta) S'$. For $J=bold(L)$ the endpoint formula gives
$ w(I/J) J^-=w(I)+(I/J)^- w(J). $
Each quotient encloses a number in $[0,1]$, so its lower endpoint is at most one. The quotient widths are bounded by $(W_0+1)Phi(T) R_p$. Adding the cut error gives the factor bound. For the response, use $w(bold(c)bold(L))≤w(bold(c))+w(bold(L))$. Scaling by $U$ and subtracting the singleton $K$ proves the forward bound. $square.stroked.small$

== Corollary 8.2. Enclosing the three errors separately
For the slab, $X$ is rational. With $lambda_0=(F/4-S/28)/(n m^2)$, use the boxes
$ [X], quad [U] (J_b-bold(c)bold(L))+[lambda_0], quad -[U] bold(delta) S'. $
These contain $X,Y,Z$ respectively. The same argument gives widths $0$, at most $abs(U)G R_p$, and at most $abs(U) W_0 R_p$. For any fixed finite grid $Z=U (b^N-theta^N)$ is itself rational, although exact expansion can be impractical.

#note[The interval and width argument is also checked in a supplementary Lean example in the article README, with rational inputs for $X$ and $lambda_0$. The main interface returns six factors and the forward interval. Only these seven quantities have direct comparison routines.]


== An explicit choice of precision
Write $cal(B)(epsilon,A)=16 max(2,ceil(log_(16384) ceil(A R_0/epsilon)))$ for $epsilon,A>0$. The integer logarithm rounded up is obtained by repeated ceiling division by 16384. Directly from the formula, $R_(p+16)≤R_p/16384$, and $R_p≤R_(16k)$ whenever $p≥16k$. Hence $p≥cal(B)(epsilon,A)$ implies $A R_p≤epsilon$. Using $A=max(1,abs(U))G$ gives #pin[requiredBits]. The bound is sufficient. It need not be the smallest working precision.

#linebreak-section(9)[Relative precision without expanding the power]

For a positive box let relative width mean $w(I)/I^-$ and for a negative box $w(I)/(-I^+)$. The denominator is a certified lower bound on the true magnitude. For $p≥32$, the lower endpoint for $e^(-2T)$ is at least $10^(-89)$, using $e^(200)≤(11/4)^(200)$ and the width estimate in Section 5. Consequently $(S')^-≥N/10^(89)$ regardless of $j$. Set
$ H_0=N(j+1)10^(89)+Phi(T), quad p_r=cal(B)(min(eta/3,1),H_0), $
$ p_a=cal(B)(epsilon,max(1,abs(U))G), quad p_c=max(p_a,p_r). $

#lead[Theorem 9.1 (#pin[certified_grid]).][For any positive rational $epsilon,eta$, at every $p≥p_c$ the six factors and the forward increment are enclosed with absolute widths at most $epsilon$. All signs in Section 7 hold. The factored damping interval is strictly negative with relative width at most $eta$.]

#proof[Section 8 gives the absolute guarantees. The relative widths of $S'$ and $bold(L)$ are at most $t=H_0 R_p$, using the slope width, the floor just proved and $bold(L)^-≥1/Phi(T)$. Thus the ratio of upper to lower endpoints of $S'/bold(L)$ is at most $(1+t)^2$. As $t≤min(eta/3,1)$, its relative width is at most $2t+t^2≤eta$. Exact multiplication by $-r^(j+1)$ preserves relative width.]

== Fixed precision on a bounded range
The alternative #pin[certified] theorem assumes $p≥640$, $10^(-14)≤T≤100$, $n≤10^6$ and $j≤32$, with $m$ unrestricted. Here the box for $theta-b$ is a singleton, and direct damping and factored damping have identical endpoints.

#tbl((1.05fr,1.2fr,2.55fr),
  [Quantity],[Width limit],[Condition or interpretation],
  [$c$],[$10^(-142)$ relative],[Positive],
  [$B,A$],[$10^(-141)$ relative],[$A$ exactly zero if $j=0$],
  [$f$],[$10^(-115)$ relative],[Positive],
  [$g$],[$10^(-96)$ relative],[Strictly negative],
  [$a$],[$10^(-140)$ absolute],[All sweep counts in range],
  [$a$],[$10^(-115)$ relative],[$j≥2$, positive],
  [$a$],[$10^(-142)$ relative],[$j=0$, negative],
  [$Delta$],[$abs(U)10^(-140)$ absolute],[Every rational loading],
)
#caption[Table 3.][The #pin[Accurate] and forward width bounds. At $j=1$ a bias of magnitude greater than $10^(-140)$ has a sign-definite interval. A uniform relative bound is unnecessary for the decision in Section 11.]

#tight[In this range $h≥10^(-20)$, $mu≥10^(-25)$, $bold(L)^-≥10^(-15)$, $E_p≤2 dot 10^(-163)$ and $4N tau≤2 dot 10^(-186)$. The slope relative width is at most $2 dot 10^(-97)$. These inequalities, the singleton correction and the quotient estimate give the table. The sharper fixed-range proof exploits these separate estimates instead of spending the full worst-case budget $G R_p$ on every factor.]


== Choosing the guarantee
To check a tolerance on $Delta$, use $p_a$ or the comparison routine below. To preserve a tiny nonzero iteration effect as well, use $p_c$ and retain its triple. If the objective is a relative bound on $Delta$ itself, no positive lower bound on its magnitude has been assumed. Section 12 illustrates how severe that distinction can be.

#linebreak-section(10)[Exactly which readings can equal a rational?]

Shrinking intervals alone do not guarantee a decision. If the desired value equals the threshold and no computed box is a singleton, every box can straddle it. The reduced equations have enough structure to classify equality.

#lead[Theorem 10.1.][For rational input data with positive duration, the six factors and $Delta$ are transcendental over $QQ$ except for the following two cases. If $j=0$ then $A=0$. If $U=0$ then $Delta=-K$. For an admissible request both exceptions already have their exact singleton at every precision.]

== A single transcendental argument
We give the route used by Lean. Suppose $e^(-1)$ were algebraic. Clear denominators and remove any factor of the indeterminate to obtain
$ a_0+sum_(i=1)^l a_i e^(-i)=0, quad a_i in ZZ, quad a_0≠0. $
Apply the mathlib analytic approximation lemma [6] to $F(X)=product_(i=1)^l (X+i)$. There is a constant $c_0$ such that for a prime $p>max(l!,abs(a_0))$ we can choose an integer $u$ indivisible by $p$ and a polynomial $V in ZZ[X]$ with
$ abs(u e^(-i)-p V(-i))≤c_0^p/((p-1)!) quad (1≤i≤l). $
Weight these remainders by $a_i$ and sum. The result is the integer $-a_0 u-p sum_(i=1)^l a_i V(-i)$, nonzero modulo $p$. Yet the sum of the absolute bounds tends to zero along large primes, a contradiction. For $2h=s/t>0$ rational in positive integers, $P^t=(e^(-1))^s$ then implies the transcendence of $P$.

== An evaluation at zero excludes hidden cancellation
If $x B_0 (P)=A_0 (P)$ for polynomials over $QQ$ and $x B_0 (0)≠A_0 (0)$, then $x$ is transcendental. Otherwise $P$ would solve a nonzero polynomial over the algebraic numbers. Apply this test as follows.

- The identity $c (1-P)=2h P$ and positivity handle $c$ and $c L$.
- $B$, active $A$, and $g$ have the form $q/(1-P^n)$ with $q$ rational and nonzero. Their values differ from $q$ at the given $P$.
- For $y=B$ or $A$, let $q=y (1-P^n)$. The expression for $y-c$ specializes at zero to $q$. But $y<1$ and $y P^n<P^n≤P≤c$, so $y-c<q$.
- The forward increment is a rational affine function of $c L$, with slope $-U$. The singleton branches for $j=0$ and $U=0$ follow by direct evaluation. $square.stroked.small$

#note[The classification is for the seven readings. For instance, the rational number $Z$ of Section 8 multiplies a transcendental damping factor by a dependent drag heat. Transcendence of the individual factors alone would not justify a decision about their product.]


== The material reading
In the legal slab family $cal(M)>0$ and $W>0$, hence $U≠0$. Thus $Delta$ differs from *every* rational threshold, including zero and all rational rounding midpoints. This conclusion requires rational model parameters but allows any finite number of sweeps. The bound $T≤100$ enters the interval computation separately.

#linebreak-section(11)[Finite comparison and correct rounding]

We use successive refinements in the tradition of Ziv [7]. The role of transcendence in correct rounding also appears in the FLINT algorithms [8, 9]. Here the objects being compared are dependent expressions in a shared exponential. Theorem 10.1 handles the cancellations specific to these expressions.

== A checkable first successful stage
For any of the seven readings $x$ and threshold $q in QQ$, let $p_i=64 dot 2^i$, $i=0,1,dots.c$. At stage $i$ evaluate $I$ for $x$ at $p_i$. Return less if $I^+<q$, greater if $I^- > q$, equal if $I^-=I^+=q$, and otherwise continue. A shortcut returns less immediately for damping compared with zero, by the exact sign proof.

#lead[Theorem 11.1 (#pin[certified_comparison]).][The first successful stage exists. Its answer is the true order. A candidate stage and order pass #pin[confirms] exactly when they equal the pair returned by #pin[resolve]. At the selected $p_i$, all six factor widths are at most $G R_(p_i)$ and the forward width is at most $abs(U) G R_(p_i)$.]

#proof[If $x≠q$, choose a positive rational smaller than $abs(x-q)$. Section 8 ensures that every sufficiently late enclosure has width below that distance. An enclosure containing $x$ must then exclude $q$. In the equality cases of Section 10 the first stage returns the exact singleton. The checker tests failure of every earlier stage and verifies the reported result. The width bound follows by $p_i≥32$ even when the shortcut decides the sign.]

== Rounding a signed value
For rational unit $u>0$, evaluate once with #pin[requiredBits] at width target $u/2$, obtaining $I$. Anchor $i=floor(I^- /u)$. Then
$ i u≤x<(i+3/2)u. $
A single comparison with $(i+1/2)u$ selects $i$ below the midpoint and $i+1$ above it. In a tie choose the even index, including for negative values.

#lead[Theorem 11.2.][A proposed index $z$ admits a stage and order accepted by #pin[confirmsIndex] exactly when
$ abs(x-z u)≤u/2 quad "and" quad (abs(x-z u)=u/2 ==> z " is even"). $
The unique index is #pin[nearest]. For $u=10^(-d)$ with any integer $d$, #pin[digits] returns this index. The error is strictly below half a unit on legal material probes.]

#proof[The anchor leaves only two possible nearest indices. The comparison and the parity rule ensure the displayed condition. Two distinct admissible integers would have to be consecutive and both even. The verifier recomputes the anchor, checks the comparison and checks the selected index. Section 10 excludes rational midpoints for the material probe.]

#tight[*No common stage limit.* Fix a transcendental reading and a finite stage $k$. Choose the rational threshold equal to the largest lower endpoint through stage $k$. Every one of those boxes contains the threshold and also the strictly larger reading. None is a singleton. For damping the threshold is negative, so the zero shortcut is inapplicable. Thus the first successful stage can exceed any prescribed $k$. This follows directly from the enclosures and the decision rule.]


#tight[*Relative accuracy for the forward increment.* For $U≠0$, comparing the probe with zero gives a box excluding zero. Let $d_0>0$ be its smaller endpoint magnitude. For rational $rho>0$, evaluate with absolute target $rho d_0$ and intersect with the first box. The new width is at most $rho d_0$, while the magnitude is still at least $d_0$. This gives relative width at most $rho$ even near cancellation. For $U=0$ the original box is exact. The README checks both the stage-limit result and the two-step relative guarantee in Lean.]

#linebreak-section(12)[Two distinct sources of cancellation]

At decimal position $d$, an integer index $z$ represents $z times 10^(-d)$. All comparison stages start at zero. Long input numerals below use spaces only to group digits.

== The one-sweep transition
Let $n=j=1$. The transition theorem gives a unique $h_star>0$ with $a_(1,1) (h_star)=0$, negative bias below it and positive bias above it. Indeed the sign equals that of $V(h)=(2+3h+2h^2)e^(2h)-2(1+h)^4$. For $0<h≤1/4$ the one-sweep upper bound in Section 4 is negative. For $h≥1/4$, the quadratic exponential bound gives $V'(h)≥-1+14h^2+20h^3+8h^4>0$. The sign tests below bracket the unique root.

By Theorem 10.1 this clock is irrational. Let $h_0$ have these 90 fractional digits.
#align(center)[#pin[0.353092495895529 043024881673081 892284783287605] \
#pin[   149027993338979 598522301764333 235644704183753]]
At $h_0$ and $h_0+10^(-90)$, comparison of $a$ with zero returns less and greater, respectively. Each first succeeds at stage 3, or 512 bits. Thus
$ h_0<h_star<h_0+10^(-90). $
This test concerns $a$. Even precisely at the crossing the physical increment would be $-K$.

== A change in amplitude at the 75th decimal place
Fix $(m,n,j)=(4,8,2)$, $T=1/20$, $C=1$, $nu=2/5$ and $k=1/500$. Here $a$ is strictly positive. Take
#align(center)[$U_0=$ #pin[0.675476934562763 484225566989297 454572395581402 066147686297761 789085549559130]]
#tbl((1.1fr,1.2fr,.6fr,3fr),
  [Input],[Order vs. 0],[$d$],[Rounded integer for $Delta$],
  [$U_0$],[Less, stage 3],[119],[#pin[−4368143583038263546899368288871735419696]],
  [$U_0+10^(-75)$],[Greater, stage 3],[118],[#pin[2647209303150699984738100029512250260322]],
)
#caption[Table 4.][The comparison and rounding certificates are separate. Both order tests first succeed at 512 bits. The two increments are about $-4.37 times 10^(-80)$ and $2.65 times 10^(-79)$.]

The cancellation can be quantified directly from Section 3. In both rows $X=-5333/25600000$. Substituting $b=160/161$ and $theta=b+1/161^3$ into the rational expression for $Z$ gives
$ -235865958<10^(14) Z< -235865957. $
From $Y=Delta-X-Z$ and the enclosures for $Delta$ in #pin[ImpactGridBoxStress] we obtain #box[$210678972<10^(12) Y<210678973$]. These bounds are arithmetic consequences of the inputs and the increment checks. The small total gives little information about the size of each error.

== A legal material instance
The #pin[ImpactAppMaterialCertified] data use $M=1/5$, $M_s=2$, $gamma=7/5$, $gamma_m=3$, $pi_0=rho=2$, $ell=R=1$, $alpha=1/2$, $W=3/4$, $nu=2/5$, $k=1/2$ and $T=4/5$. The incident curl is 2. Here #box[$T=nu/k$]. On the same grid as Table 4, Section 3 gives
$ cal(M)=1332/149, quad U=2997/596, quad C=333/149. $
For the certified comparison and rounding tests, put
#align(center)[#pin[z = 2889324008940043829655387305222204234063].]
Lean orders $Delta$ strictly between $z times 10^(-40)$ and $(z+1) times 10^(-40)$ at stage 2. It also certifies $z$ as the nearest index for this unit. Merely enclosing the value between adjacent decimals would leave the nearest index unresolved.

#linebreak-section(13)[Very short durations and very large exponents]

Use $U=4$, $C=1$, $nu=2/5$, $k=1/500$. We compare the small grid $(4,8,2)$ with $(10^6,10^6,32)$ and $(10^(20),10^(20),10^(20))$, labeled small, dense and large below.

#tbl((1fr,.9fr,1fr,1fr,1.3fr),
  [Grid],[$T$],[$epsilon$],[$p_a$ in bits],[Binary products],
  [Small],[$1/20$],[$10^(-12)$],[96],[32],
  [Dense],[$10^(-14)$],[$10^(-40)$],[288],[208],
  [Dense],[$10^(-14)$],[$10^(-140)$],[672],[208],
  [Dense],[$10^(-14)$],[$10^(-680)$],[2720],[208],
  [Large],[$10^(-14)$],[$10^(-40)$],[464],[918],
  [Large],[$10^(-30)$],[$10^(-160)$],[976],[918],
)
#caption[Table 5.][Precision selected by #pin[requiredBits] and chain counts of Section 6. The same product count at different precisions does not imply the same runtime. These are evaluated integer quantities.]

== When the direct interval reaches zero
On the large grid with $T=10^(-30)$ and $epsilon=eta=10^(-96)$, the common budget is 880 bits. The direct damping upper endpoint is exactly zero. The factored interval instead has the form
$ - (1/(10^(50)+1))^(10^(20)+1) I, quad I subset.eq [10^(49),10^(51)], quad w(I)≤10^(-96) I^-. $
Its sign is strictly negative. Comparing $g$ with zero takes the sign shortcut at stage 0. Rounding $g$ to a unit of $10^(-96)$ returns zero. These conclusions are compatible. The rounded forward index at $d=111$ is
#align(center)[#pin[−6666666626666666666666666666666658333333].]
At 976 bits the prepared forward box lies between this integer minus one and this integer, both scaled by $10^(-111)$. The absolute target $10^(-160)$ concerns its actual width.

== Dense-grid tests
At $T=10^(-14)$ the damping is greater than $-10^(-640)$, first decided at stage 1. At $d=679$ the certified rounded index is
#align(center)[#pin[−999999999999989999680000000033336633386].]
On this grid with $T=100$, comparison of $B$ with one returns less at stage 3. For the frozen grid $(1,1,0)$ and $T=100$ the test $A=0$ succeeds at stage 0.

== Signed ties and a negative decimal position
Take $T=1$, $U=0$, $nu=1$, $k=0$ on $(1,1,1)$. Then $Delta=-C/6$. For $C=3,-3,9,-9$ the nearest indices at unit one are $0,0,-2,2$. For $C=150$ and $d=-1$ the value $-25$ rounds to $-20$, index $-2$. All five midpoint comparisons return equality at stage 0.


== Rejected requests
The duration guard rejects $T=0$, $T=-1$, $T=101$ and $T=100+10^(-14)$ in tests with the small and dense grids. Layer and panel positivity are part of the grid type. The 100-unit cutoff ensures $abs(2h),abs(-2T)≤200$ for the proven exponential routine. Extending the routine would require checking its new range and constants.

#linebreak-section(14)[Interpretation and reproducibility]

The combination studied here is a sharp sweep classification, explicit precision budgets, a factored damping certificate and an exact rational comparison for a specific forward model. The cited work provides precedents for the numerical techniques. We make no claim of historical priority.

== What an engineering check would establish
A simulation can export the input grid, rational parameters and a proposed rounded index or comparison. Replaying the witness checks the value implied by this model. The checker reconstructs the interval from the parameters, independently of the reported decimal rendering. It still relies on the analytic decay law and on matching the code’s definitions of space, time and iteration error. Calibration error and conversion from measured data require separate bounds.

The underlying example allows different laboratory Mach numbers while the relative shock remains compressive. This does not establish existence, uniqueness, convergence or error control for unrestricted three-dimensional solid–gas–liquid flow with evolving shocks, vortices, free surfaces and deforming solids. In particular a different iteration operator, a nonuniform clock or a different quadrature needs a fresh analysis.

== Reproducing the statements
Run these commands from #pin[research/] with Python 3.10 or later, Git and Lean 4.19.0. The first command fetches dependencies. Skip it if #pin[MATHLIB_PROJECT] already points to a project with the pinned mathlib.
#block(fill:tint,inset:7pt,width:100%)[
  #raw("(cd proofs && lake update && lake exe cache get)") \
  #raw("python3 -B verify.py gridbox --list") \
  #raw("python3 -B verify.py gridbox") \
  #raw("python3 -B -c 'from check_records import check, HERE; check(HERE/\"records/gridbox\")'")
]
#tight[The entry is #pin[ImpactGridBoxRoundExamples]. The check uses the mathlib commit linked in [6]. The import closure has 955 local modules and 6,451 named source checks. Kernel replay counts 11,231 theorem declarations, including generated ones. The reported axioms are #pin[propext], #pin[Classical.choice] and #pin[Quot.sound]. Of the named checks, 340 are in 60 #pin[ImpactGridBox] modules and 99 in seven #pin[ImpactBracket] modules. #pin[records/gridbox/claims.tsv] gives 515 links to declarations, including 76 from earlier work on the model. The supplementary examples in #pin[records/gridbox/README.md] are checked separately by Lean on standard input and are excluded from those totals. Python orchestrates the build. The Lean results cover the mathematical functions and checked witnesses. They exclude Python implementations, machine floating-point arithmetic, timings and this typeset text. With #pin[typst==0.15.2], run #pin[python3 typeset.py gridbox] to regenerate the article.]

== References
#tight[
#ref(1)[B. Zhu and J. Wu (2026). #link("https://arxiv.org/abs/2611.23319")[Reusing formal Vlasov–Maxwell proofs to audit plasma simulations].]
#ref(2)[M. Daumas, D. Lester and C. Muñoz (2007). #link("https://arxiv.org/abs/0708.3721")[Verified real number calculations: A library for interval arithmetic].]
#ref(3)[F. Johansson (2016). #link("https://arxiv.org/abs/1611.02831")[Arb: Efficient arbitrary-precision midpoint-radius interval arithmetic].]
#ref(4)[F. Johansson (2014). #link("https://arxiv.org/abs/1410.7176")[Efficient implementation of elementary functions in the medium-precision range].]
#ref(5)[C. de Boor (2005). #link("https://arxiv.org/abs/math/0502036")[Divided differences], Section 4, Corollary 28.]
#ref(6)[Y. Zhao (2022). #link("https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean")[Analytic part of the Lindemann–Weierstrass theorem]. Mathlib, #pin[exp_polynomial_approx].]
#ref(7)[A. Ziv (1991). #link("https://doi.org/10.1145/114697.116813")[Fast evaluation of elementary mathematical functions with correctly rounded last bit]. ACM Transactions on Mathematical Software 17, 410–423.]
#ref(8)[F. Johansson (2026). #link("https://arxiv.org/abs/2612.26963")[Arbitrary-precision elementary functions in FLINT 3.7], pp. 36–37.]
#ref(9)[FLINT. #link("https://flintlib.org/doc/algorithms/floating-point/correct-rounding.html")[Correctly rounded elementary functions], algorithm documentation.]
]
#mini[Working paper for review. AI assistance was used in mathematical development, implementation and writing. The precise Lean statements and verification records govern interpretation.]
