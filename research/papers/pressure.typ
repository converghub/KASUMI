#import "style.typ": *
#show: paper.with(
  id:"WP 01",
  title:"The cost of balance in shock heating from interval pressure data",
  short:"Sharp minimax radii for pressure intervals",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
A solver can conserve energy and still assign the wrong amount of heating to a shock. We study a second ambiguity. When each physical and numerical contribution has its own optimal interval, can one report all their midpoints and still describe a possible flow? In a three-continuum shock family we compute the exact worst error of a physically realizable report from local pressure intervals and an interval for their sum. We prove a sharp multiplier for each pressure band. A penalty is possible precisely when the band straddles an incoming normal Mach number of $sqrt(3 sqrt(2)-2)$. Two arbitrarily narrow gauges suffice to approach the worst multiplier. We also prove that a check on the scalar balance alone can hide the entire penalty. The results use deterministic measurement errors and an explicit shock law. We give constructive formulas, Lean proofs and a rational example.
]

#mini[Keywords #h(5pt) Optimal recovery · Shock heating · Conditional centers · Interval data · Lean]
#v(3pt)
= 1#h(.65em)Which error can a balance detect?

Suppose the total internal energy increment of a computation is known. We want to distinguish compression work, heat deposited at a discontinuity, drag heating, and three signed numerical errors. These are six coordinates linked by one identity. The last three measure errors in the increment, in common energy units. The choice of shock heat must be fixed before one can pose this inverse problem.

Consider a pressure ratio $p>1$ with response $f(p)=(p-1)^2/(p+3)$. An observation restricts each ratio to an interval and restricts their sum. Three variable coordinates, up to translation, sign and a common scaling, are the sum $G$, shock heat $S=sum_i f(p_i)$ and work $W=G-S$. The other three are known in the model. Let $r_0$ be the smallest worst absolute error if the three estimates are chosen freely. Let $r_*$ require them to describe a single admissible realization.

#lead([Main result.])[
For pressure ratios in $[ell,v]$, $1<ell<v$, put $m=f'(ell)$ and $M=f'(v)$. For all observations with jointly ordered interval endpoints,
$ r_0 <= r_* <= K(ell,v) r_0, quad
 K(ell,v)=max(1, (2(1+min(M,1-m)))/3). $
No smaller multiplier works uniformly in the data. Enforcing $W=G-S$ already incurs the full cost of realizability.
]

The constant $4/3$ for a general normed plane and the fixed-sum extremizers are classical. Our question concerns the restricted images of pressure data, the sharp dependence on the pressure band, and a distinction between the sum check and a report faithful to all known terms. We make no claim of historical priority.

#let band-plot = {
  let fx(x) = 22pt + (x - 1) * 35pt
  let fy(y) = 88pt - (y - 1) * 258pt
  let s(x) = 1 - 16 / calc.pow(x+3,2)
  let price(l,x) = calc.max(1,2 * (1+calc.min(s(x),1-s(l))) / 3)
  let notes = ((1.25, teal, [$ell=1.25$]), (2,rust,[$ell=2$]), (2.75,grey,[$ell=2.75$]))
  set text(size:8.9pt)
  box(width:100%,height:106pt)[
    #for y in (1,1.1,1.2,1.3) {
      place(top+left,dx:0pt,dy:fy(y)-3pt, text(fill:grey,str(y)))
      place(top+left,line(start:(fx(1),fy(y)),end:(fx(9),fy(y)),stroke:.39pt+rule))
    }
    #for x in (1,3,5,7,9) {
      place(top+left,dx:fx(x)-2pt,dy:95pt, text(fill:grey,str(x)))
    }
    #let boundary = 4 * calc.sqrt(2) - 3
    #place(top+left,line(start:(fx(boundary),8pt),end:(fx(boundary),88pt),
      stroke:(paint:grey,dash:"dashed",thickness:.6pt)))
    #place(top+left, dx:fx(boundary)+5pt,dy:10pt, text(fill:grey,[$p_* approx 2.657$]))
    #for (l,c,body) in notes {
      let pts = range(int(l*100),901,step:2).map(i=>curve.line((fx(i/100),fy(price(l,i/100)))))
      place(top+left,curve(curve.move((fx(l),fy(1))),..pts,stroke:1.35pt+c))
      place(top+left,dx:308pt,dy:fy(price(l,9))-4pt, text(fill:c,body))
    }
    #place(top+left,dx:365pt,dy:18pt,box(width:80pt)[#set par(justify:false, leading:4.3pt)
  #set text(hyphenate:false)
      #head[Sharp multiplier]\
      $K(ell,v)$ versus upper pressure ratio $v$, for three fixed lower ratios.
    ])
  ]
}
#v(4pt)
#band-plot
#caption([Figure 1.])[Once $f'(v)$ reaches $1-f'(ell)$, widening the upper end cannot further raise the sharp multiplier. The lower ratio alone may rule out a penalty.]

#linebreak-section(2, [The conditional recovery problem])

Fix $N >= 1$ and intervals $[l_i,u_i] subset.eq [ell,v]$ with $1<ell<=v$. We assume that one relabelling puts both endpoint lists in nondecreasing order. Intervals may overlap, touch, coincide or have zero length. A common absolute accuracy applied to sorted readings, then clipped to a common band, satisfies this condition. Given another reading for $G$, intersect its interval with $[sum_i l_i,sum_i u_i]$ to obtain $[a,b]$. Reject an empty intersection. Define
$ cal(D) = { p in RR^N : l_i <= p_i <= u_i, a <= G(p) <= b }, quad
G(p) = sum_i p_i . $
All $p in cal(D)$ are possible after seeing the data. No distribution, individual reference solution, or independence assumption is used. For an estimate $c$ in $RR^3$, its loss is
$ cal(R)(c) = max_(p in cal(D)) norm((G(p),S(p),W(p))-c)_infinity . $
Let $r_0$, $r_b$ and $r_*$ be the minima over $RR^3$, the plane $c_1=c_2+c_3$, and the image of $cal(D)$ respectively. Compactness gives all extrema in the image. We give explicit minimizers for the other problems too. Subscripts $-$ and $+$ denote exact minima and maxima. Write $Delta=b-a$ and define the fixed-load bounds
$ L(g) = min_(G(p)=g) S(p), quad H(g) = max_(G(p)=g) S(p), quad
d(g)=H(g)-L(g), $
with $p$ always in $cal(D)$. Every sum in $[a,b]$ occurs by interpolation between the two endpoint vectors of the box.

#lead([Theorem 1.])[
The three marginal intervals are
$ [a,b], quad [L(a),H(b)], quad [a-H(a), b-L(b)]. $
The independent radius $r_0$ is half the largest of their widths. With $d_e=max(d(a),d(b))$, the other two radii are
$ r_b = r_* = max(r_0, (Delta + d_e)/3). $
An additional cost occurs exactly when $d_e>3r_0-Delta$.
]

== 2.1#h(.45em)Lower bound and the balance plane

For a scalar with exact range endpoints $u_-,u_+$, a radius $r$ permits exactly the centers in $[u_+-r,u_-+r]$. Taking midpoints gives the independent radius. For centers $(x,y,z)$ subject to $x=y+z$, the allowed interval for $x$ must meet the sum of the two others. The intervals are nonempty when $r>=r_0$. Their intersection condition reduces to
$ 3r >= S_+ + W_+ - a, quad 3r >= b - S_- - W_- . $
These tests are also sufficient. To select $x$ in the *actual* load interval, take
$ x=max(a,b-r,S_+ + W_+ - 2r). $
Indeed, $S_+ + W_+ - b <= S_+-S_-$ by evaluating at a maximizer of $W$. Similarly $a - S_- - W_- <= S_+-S_-$. These facts and the two tests put $x$ in both allowable intervals and in $[a,b]$. The argument so far uses only the balance and the existence of the extrema. The next step is to show that this choice can come from one pressure vector.

== 2.2#h(.45em)Why a realizable center is a separate question

For an arbitrary set of possible outputs in this plane, requiring a center in the image can increase the radius. The two points $(0,0,0)$ and $(2,1,1)$ have radius one about their midpoint, but choosing either point costs two. Compactness alone does not rule this out. The proof below uses a way of adjusting the sum in a box and the fact that a continuous scalar observable fills an interval on each fixed-sum section.

#linebreak-section(3, [Attaining and computing the optimum])

== 3.1#h(.45em)Changing the load without amplifying uncertainty

For any $p$ in the box we can increase its sum from $g$ to $g'$ by moving on the segment toward $(u_i)_i$, or decrease it by moving toward $(l_i)_i$. Stop at the requested sum. This argument includes the zero change by keeping $p$ fixed. Since
$ f'(p)=1-16/(p+3)^2 in (0,1), $
both $S$ and $W$ are nondecreasing along an increasing move and each changes by at most $abs(g'-g)$. Thus their minima occur at $a$ and maxima at $b$. This proves the marginal formulas and reduces the two extra tests in Section 2 to $3r>=Delta+d_e$.

Take $r=r_b$ and $x$ as above. The allowed values of $y$ with $z=x-y$ form the nonempty interval
$ I_x=[max(S_+-r,x-W_- -r), min(S_-+r,x-W_+ +r)]. $
For each pressure vector, move to load $x$. Both responses change by at most $r$, because $x$ covers $[a,b]$ at radius $r$. Starting at a maximizer of $S$ or a minimizer of $W$ shows that $H(x)$ is at least the left endpoint of $I_x$. Starting at the other two extrema shows $L(x)$ is at most the right endpoint. Hence an optimal estimate is
$ y=max(L(x), S_+-r, x-W_- -r), quad z=x-y. $
The section at $x$ is convex. Interpolating between a minimizer and a maximizer of $S$ on it and applying continuity realizes every value between $L(x)$ and $H(x)$, including $y$. This proves Theorem 1. The argument through this point works for unordered endpoints as well. #box[$square.stroked.small$]

== 3.2#h(.45em)Four extremal vectors and one more evaluation

For ordered endpoints the constructive extrema are those of Bianchi, Cornaro and Torriero [1, Theorems 2 and 8]. We give the short argument for our setting.

#slot([Minimum.])[
Choose a water level $lambda$ such that $u_i^* = max(l_i,min(lambda,u_i))$ sums to $g$. Such a level exists by continuity. For each feasible $p_i$,
$ f(p_i)-f(u_i^*) >= f'(u_i^*)(p_i-u_i^*) >= f'(lambda)(p_i-u_i^*). $
The second inequality follows from the clipping direction. Sum the inequalities to obtain $L(g)$. A level in $[ell,v]$ always suffices.
]

#slot([Maximum.])[
Start with all upper endpoints, then remove $sum_i u_i-g$ in ascending index order, respecting each lower bound. Any feasible vector can be sorted by adjacent inversion swaps within the box. Each prefix of length $k$ has sum at least $max(sum_(i<=k) l_i, g-sum_(i>k) u_i)$. The constructed sorted vector achieves these lower bounds simultaneously. It therefore majorizes all competitors. Convexity gives $H(g)$.
]

One sort of the $2N$ interval endpoints and affine sweeps suffice to find the required levels for $a,b,x$. The two maximizing vectors take linear work. The overall count is $O(N log N)$ comparisons and arithmetic operations, excluding the bit cost of exact arithmetic. The center is rational on rational data even if a pressure vector attaining it is irrational.

== 3.3#h(.45em)An implementation guard

It matters that a *single* permutation sorts both lists. For intervals $[2,5]$ and $[3,4]$ at sum $8$, draining the first coordinate in the displayed order gives $(4,4)$ and $S=18/7$. The feasible point $(5,3)$ has $S=8/3>18/7$. Independently sorting the endpoints alters the information. An implementation using the preceding sweep must check the ordering assumption. A failure leaves the existence argument intact but invalidates this shortcut to the maximum.

At any proposed $(x,y,z)$ the feasibility test is $a<=x<=b$, $z=x-y$ and $L(x)<=y<=H(x)$. It requires no inversion for the underlying pressure ratios. A different physical quantity that depends on the entire pressure profile would require further observations or a new bound.

#linebreak-section(4, [The sharp pressure-band multiplier])

Theorem 1 gives a decision after seeing one observation. For designing an experiment one also wants a constant before seeing the data. Assume throughout this section that $1<ell<v$, and write $m=f'(ell)$, $M=f'(v)$, $sigma=min(M,1-m)$, $K=max(1,2(1+sigma)/3)$.

#lead([Theorem 2.])[
The least uniform $c$ such that $r_*<= c r_0$ for every admissible observation in this band is $K$. For each $c<K$ and $epsilon>0$ a violating observation exists with two equal-width pressure intervals of width less than $epsilon$ and $r_0>0$.
]

== 4.1#h(.45em)The upper bound

#proof[
The load adjustment of Section 3 increases $S$ by an amount between $m Delta$ and $M Delta$ when going from $a$ to $b$. Applying it to minimizers and maximizers in both directions shows that $L(b)-L(a)$ and $H(b)-H(a)$ lie in the same interval. Therefore
$ H(b)-L(a) >= d_e+m Delta, quad
  (b-L(b))-(a-H(a)) >= d_e+(1-M) Delta. $
Together with $Delta<=2r_0$ these imply
$ Delta+d_e <= 2r_0 + sigma Delta <= 2(1+sigma)r_0. $
Theorem 1 gives the required estimate, including $r_0=0$.
]

== 4.2#h(.45em)A two-gauge lower bound

Choose any width $t>0$ with $2t<=v-ell$ and put
$ delta = ((M-m)t)/sigma, quad b=ell+v, quad a=b-delta, quad
[l_1,u_1]=[ell,ell+t], quad [l_2,u_2]=[v-t,v]. $
We have $0<delta<t$. At load $b$, the minimum and maximum of $S$ are reached at $(ell+t,v-t)$ and $(ell,v)$. At $a$ they are reached at $(ell+t-delta,v-t)$ and $(ell,v-delta)$. Comparing the two coordinates separately gives
$ H(b)-L(a) <= M t - m(t-delta) <= delta, $
$ (b-L(b)) - (a-H(a)) <= delta + M(t-delta)-m t <= delta. $
The last inequalities use $sigma<=1-m$ and $sigma<=M$ respectively. Thus $r_0=delta/2$ exactly. Moreover $f''(p)=32/(p+3)^3<1/2$ for $p>1$, so
$ d(b) >= (f'(v-t)-f'(ell+t))t >= (M-m)t-t^2. $
For $K>1$, this yields $K r_0-t^2/3<=r_*<=K r_0$. Since $delta/t$ is positive and fixed as $t$ decreases, the ratios approach $K$. For $K=1$ the same family has $r_*=r_0>0$. This proves sharpness. #box[$square.stroked.small$]

Across pressure bands we can take $ell$ down toward one and $v$ arbitrarily large. Then $sigma$ tends to one, and the supremum is $4/3$. No fixed finite band with $ell>1$ reaches that multiplier.

== 4.3#h(.45em)A threshold expressed in normal Mach number

#slot([Corollary.])[
Write $cal(M)(p)=sqrt((3p+1)/4)$ for the incoming Mach number normal to the shock in its own frame. Every observation in the band admits a physically realized estimate at radius $r_0$ if and only if
$ cal(M)(v) <= sqrt(3 sqrt(2)-2) quad "or" quad
sqrt(3 sqrt(2)-2) <= cal(M)(ell). $
]

#proof[
By Theorem 2 a penalty is possible exactly when $sigma>1/2$. Since $f'$ increases strictly, this is equivalent to $ell<p_*<v$ where $f'(p_*)=1/2$, giving $p_*=4 sqrt(2)-3$. Apply the strictly increasing map $cal(M)$.
]

The value $cal(M)(p_*) approx 1.498$ is a transition in worst-case estimation for the stated loss. The conservation equations stay regular there. For example, a band can straddle $p_*$ while one observation specifies $G$ exactly. That observation has no penalty since $Delta=0$.

#linebreak-section(5, [Six contributions to an energy increment])

We now specify the application that leads to $f$. The inference theorem also stands on its own for the response function in Section 1. This section uses the exact integrals in the accompanying three-continuum construction, summarized here so the scope of the reduction can be checked independently.

== 5.1#h(.45em)Which shocks and which heat?

Use $N$ adjacent length-four tiles of unit cross-sectional area. Each contains two planar shocks and exterior contact layers in a moving frame. The three phases are interpenetrating compressible continua with $gamma=2$, $c_v=1$, nonnegative pressure shifts, and phase weights $j_i$ in $(1,2,1)$. The solid phase uses an isotropic fluidized closure. For a ratio $p$ of effective pressures the upstream and compressed density factors are
$ rho_u = (2(p-1)^2)/(3p+1), quad
rho_d = (2(p-1)^2)/(p+3), quad
c(p)=(p+3)/(2(p-1)). $
The two shock locations relative to the tile center are $plus.minus 2c(p)(tau+T/2)$, with
$ 0 <= T <= tau = 1/(32(1+c(ell))). $
The incident normal speed relative to the front is $1+c(p)$ and the upstream sound speed is $sqrt(2/rho_u)$. Their quotient equals $cal(M)(p)$. A $C^1$ transverse shear with nonzero mass-coordinate slope gives a regular vorticity component amplified by $rho_d/rho_u$. No uniform bound on laboratory translation is used. The time window shrinks as $ell$ tends to one.

The shock contribution uses the internal energy excess over isentropic compression to the same density, transported by the mass flux. For $gamma=2$, unit effective upstream pressure factor and density ratio $R=rho_d/rho_u$, the excess rate per phase and face is
$ j_i (p-1) (p-R^2)/rho_d = (j_i)/2 f(p) . $
The complementary pressure work includes interface and smooth terms. Summing both faces and all phases gives shock heat $Q=4T S$. Integrating the drag and work in this solution family gives $D=16N T$, $C=4T(W-N)$, and the total increase $Theta=4T(G+3N)$. The five-term identity below uses these particular physical definitions.

== 5.2#h(.45em)The common numerical history

A projected finite-volume row of length $4N$ has matched face fluxes. For nonnegative step lengths $h_j$ summing to $T$, set
$ rho=(3(1+v)+1)/2, quad z_0=1/(2rho), quad x_j=(128h_j)/(17rho), quad
U(z)=4rho(z_0^2-z^2). $
Define three per-tile increments
$ E=U(z_0 exp(-sum_j x_j)), quad B=U(z_0 product_j (1+x_j)^(-1)), quad
F=U(z_0 product_j (1-x_j)). $
They correspond to the continuous semidiscrete evolution, backward Euler, and stopping at the first predictor on each step. The three trajectories each use their own previous state. In this row the pressure ratios disappear upon projection. Thus all three numbers are known functions of the design and step schedule.

This invariance is the key model restriction. Changing the closure law, the initial projection, or the fluxes can introduce additional unknowns.

#linebreak-section(6, [What a scalar check misses])

Write $X=N E-Theta$, $Y=N(B-E)$ and $J=N(F-B)$ for the spatial, temporal and iteration contributions. Their signs are retained. The exact comparison is
$ N F-C = Q+D+X+Y+J . $
Thus the loss on $(C,Q,D,X,Y,J)$ uses the same physical unit for every component. A *faithful* report must preserve this identity and the three known terms $D,Y,J$. A *realizable* report is the six-vector evaluated on one admissible pressure vector.

#lead([Theorem 3.])[
For exact evaluation of the known increments the minimax errors in the maximum absolute component norm are
#v(3pt)
#align(center,table(columns:(1fr,72pt),align:(left,right),
  [Admissible reports],[Radius],
  [Unrestricted],[$4T r_0$],
  [Only the scalar comparison enforced],[$4T r_0$],
  [Faithful to all three known terms and the comparison],[$4T r_*$],
  [Realized by a common pressure vector],[$4T r_*$],
))
]

#emph[Proof.] Suppose $T>0$. An arbitrary report determines estimates of $G,S,W$ by inverting the three affine coordinates
$ X=N E-4T(G+3N), quad Q=4T S, quad C=4T(W-N). $
All errors in these coordinates scale by $4T$. For faithful reports the balance is equivalent to the plane equation. Theorem 1 therefore gives the lower bounds and the realizing report for both restricted problems. When $T=0$, all exact coordinates vanish, so all four radii are zero.

It remains to justify the second line of the table. Take the marginal midpoints $overline(G),overline(S),overline(W)$. Their mismatch is
$ e=overline(G)-overline(S)-overline(W)=(d(a)-d(b))/2 . $
Each endpoint thickness is bounded by the overall width of $S$, so $abs(e)<=r_0$. Use these midpoints in $X,Q,C$ and change *only* the drag estimate to $D+4T e$. The resulting report passes the scalar check at radius $4T r_0$. The unrestricted lower bound proves optimality. #box[$square.stroked.small$]

== 6.1#h(.45em)Implications for a computation

A conservation test cannot reveal an adjustment of this size. To detect an impossible report, test $D,Y,J$ independently and apply the feasibility test in Section 3. If an enclosure replaces the exact exponential in $E$, it must be propagated into both $X$ and $Y$ with opposite signs. For example, an error of at most $eta$ in $E$ adds at most $N eta$ to the maximum absolute error, with exact $B,F$. This evaluation allowance is separate from the sharp information radius.

The result estimates contributions to one integrated observable. It supplies no error bound for pointwise temperature, the full solution vector, or shock position. A comparison against a numerical reference trajectory is unnecessary because of the closed formulas and exact integral identities for this family.

== 6.2#h(.45em)The total signed numerical error

The combined numerical contribution is $X+Y+J=N F-4T(G+3N)$. Its scalar minimax radius is $2T Delta$, attained at the midpoint of $[a,b]$. The load of the joint center can be off this midpoint. A user who only wants the combined error can report its own exact interval. The next section shows how much numerical uncertainty the joint answer can absorb.

#linebreak-section(7, [Stopping a verified calculation early])

Assume the only information used about the *total* continuous semidiscrete increment $N E$ is a certified interval $[V-h,V+h]$, with $h>=0$. In this enlarged information set its value $w$ varies independently of $p$. We estimate the same six coordinates, now using $X=w-Theta$ and $Y=N B-w$. A compatible report must come from a single pressure vector and a single $hat(w)$ in the given interval. The center need not use the interval midpoint.

#lead([Theorem 4.])[
Let $R=4T r_*$ and $A=2T Delta$. The exact compatible minimax error in the enlarged problem is
$ R_h=max(R,A+h). $
Thus the uncertainty in $w$ has zero cost exactly for $h<=R-A$.
]

#emph[Proof.] For any compatible center, hold the true $w$ equal to its reported value $hat(w)$. Varying the pressure vector recovers Theorem 1, giving the lower bound $R$. The two feasible pairs $(G,w)=(a,V+h)$ and $(b,V-h)$ force an $X$ range of length $2(A+h)$. This gives the other lower bound.

Use the optimal pressure center $(x,y,x-y)$ from Section 3. Define
$ c=4T(x-(a+b)/2), quad s=max(-h,min(h,c)), quad hat(w)=V+s . $
Since $x in [a,b]$ and $x$ covers $[a,b]$ at radius $r_*$, we have $abs(c)<=A$ and $A+abs(c)<=R$. The worst possible temporal contribution error is $h+abs(s)<=h+A$. The spatial contribution error is bounded by
$ A+h+abs(c-s)=A+h+max(0,abs(c)-h)=max(A+h,A+abs(c))<=R_h . $
The other four errors remain bounded by $R$. The chosen $hat(w)$ lies inside the certified interval, proving attainability and the stopping criterion. #box[$square.stroked.small$]

== 7.1#h(.45em)How to use the criterion

Given a nested sequence of sound enclosures, stop as soon as $h<=R-A$. A tolerance $epsilon>0$ on excess risk allows $h<=R-A+epsilon$. No assumption of nesting is needed to certify a particular enclosure. For the admissible finite-volume steps, rational series bounds for the exponential provide arbitrarily narrow enclosures. The signed shift makes the report add up exactly. It can improve on the bound $R+h$ from simply adding solver uncertainty.

The optimum here quantifies over the full independent interval. When the analytic exponential and all its inputs are supplied, there is only one true $N E$. Every enlarged-set upper bound remains valid for that calculation, but the $A+h$ lower bound need not be sharp for the smaller set. An adjusted report can change a known time contribution by a certified amount. It is a compatible interval report, and the exact analytic report from Theorem 3 is still available symbolically.

== 7.2#h(.45em)Which observations allow early stopping?

If a load reading is exact, $A=0$ and any half-width $h<=R$ is harmless. At the other extreme, if the load width determines the joint radius, then $R=A$. A positive interval has a cost and the zero-cost rule cannot certify exact termination with a positive half-width. Between these cases the measured difference $R-A$ quantifies how much error can be tolerated in the exponential calculation.

This test differs from a residual threshold in a linear solver. It limits work spent verifying a known scalar exponential. It makes no statement about wall-clock savings without an implementation and measurements. The test also identifies which improvement would matter. If $A+h<R$, improving the solver enclosure cannot tighten this bound. Reducing the conditional pressure uncertainty may do so.

#linebreak-section(8, [A rational two-gauge example])

Take the band $[2,7]$, local intervals $[2,5/2]$ and $[13/2,7]$, and sum interval $[69/8,9]$. The two gauges have the same width. The derivatives at the band limits are $9/25$ and $21/25$, so the sharp band multiplier is $82/75$. Both normal Mach regimes are present. For any allowed sum $g$, the two extremal profiles are $(g-13/2,13/2)$ for the minimum and $(2,g-2)$ for the maximum. We obtain
#align(center, table(columns:(76pt,117pt,117pt,86pt),align:(left,center,center,center),
  [Load],[Minimum heat],[Maximum heat],[Width],
  [$69/8$],[$21383 / 6232$],[$10741 / 3080$],[$approx 0.05618$],
  [$9$],[$751 / 209$],[$19 / 5$],[$approx 0.20670$]))
The load, heat and work widths are approximately $0.375$, $0.36884$ and $0.26904$. Substitution in Theorem 1 yields
$ r_0=3/16, quad r_*=1621/8360, quad r_* / r_0 = 3242/3135 approx 1.03413 . $

#let joint-plot = {
  let f(p) = calc.pow(p - 1, 2)/(p+3)
  let a = 69/8
  let b = 9
  let x(g) = 30pt + (g - a)/.375 * 247pt
  let y(s) = 145pt - (s - 3.4)/.4 * 133pt
  let gs = range(0,151).map(i=>a+i/400)
  let low = gs.map(g=>(x(g),y(f(g - 6.5)+f(6.5))))
  let high = gs.map(g=>(x(g),y(f(2)+f(g - 2))))
  let xp = x(36863/4180)
  let yp = y(30147/8360)
  set text(size:9.3pt)
  box(width:100%,height:169pt)[
    #for s in (3.4,3.5,3.6,3.7,3.8) {
      place(top+left, dx:3pt,dy:y(s)-3pt, text(fill:grey,str(s)))
      place(top+left,line(start:(30pt,y(s)),end:(277pt,y(s)),stroke:.4pt+rule))
    }
    #for g in (a,8.75,8.875,b) {
      place(top+left, dx:x(g)-8pt,dy:152pt, text(fill:grey,str(g)))
    }
    #place(top+left,polygon(..low,..high.rev(),fill:rgb("#cfebe5"),stroke:.85pt+teal))
    #place(top+left,line(start:(xp,yp),end:(xp,145pt),stroke:(paint:grey,dash:"dashed",thickness:.6pt)))
    #place(top+left,dx:xp - 3.2pt,dy:yp - 3.2pt,circle(radius:3.2pt, fill:rust))
    #place(top+left,dx:xp + 6pt,dy:yp + 3pt,text(fill:rust,[$(x,y)$]))
    #place(top+left, dx:299pt,dy:21pt,box(width:145pt)[
       #set par(justify:false,leading:4.5pt)
       #head[Feasible heat and load]\
       Horizontal axis $G= sum_i p_i$ \
       Vertical axis $S= sum_i f(p_i)$

       Shading shows the full image. The point represents the optimal report. The heat ambiguity at the upper load is over three times that at the lower load.
    ])
  ]
}
#align(center,joint-plot)
#caption([Figure 2.])[The upper and lower boundaries are sampled from the analytic formulas. All decisions and table fractions use the exact values.]
The optimum is forced in both coordinates because $3r_*=S_++W_+-a$. The center and the mismatch of the independent midpoints are
$ (x,y,z) = 1/8360 (73726,30147,43579), quad e=-108/1435. $
A sum-only check can therefore hide an error of $4T dot 108/1435$ in the known drag. The physically consistent center has no such discrepancy. The optimal joint radius is about $3.41%$ above the unconstrained one, even though both pressure gauges cover only half a unit each.

For $T=1/128$ the time window is respected since $tau=1/112$. The exact information radius is $1621/267520$ and the solver may leave a total half-width $h_*=107/535040$ at no extra cost. The necessary shift for $h=h_*$ is $+h_*$. Centering the interval naively at $V$ would add $h_*$ to the worst spatial error in this example.

== 8.1#h(.45em)Reading the three active constraints

At the optimum $x=a+r_*$, $y=S_+-r_*$ and $z=W_+-r_*$. Each coordinate therefore has an admissible state at which it reaches the reported error. The maximizing states need not coincide. Requiring a common worst-case state would test a different objective. In the maximum norm, any one coordinate reaching the bound is enough.

The example also distinguishes the two directions of inference. Before collecting the data, the band gives an upper multiplier of about $1.0933$. After observing these readings the exact multiplier is only $1.0341$. Treating the band constant as the measured cost would overestimate the penalty.

#linebreak-section(9, [Relation to earlier work and limitations])

== 9.1#h(.45em)What follows from earlier results

The fixed-load problem is a majorization problem. Bianchi, Cornaro and Torriero [1] give both extremal vectors under coordinate restrictions with the same endpoint ordering, using descending coordinates. Reversing and sorting yields Section 3.2. Neither water filling nor the concentrating rule is claimed as a new algorithm. Our use of the two rules is to compute the conditional ranges and an attaining center.

The free and restricted centers are instances of bounded-error estimation. Casini, Garulli and Vicino [2] analyze input design for conditional set-membership identification under maximum-norm loss. The distinction between the target set and the admissible centers is fundamental here too. The particular additional restriction in our problem is that a *single* pressure vector must yield every estimated term.

The plane $x=y+z$ with the induced maximum norm has a unit ball given in $(y,z)$ coordinates by $abs(y)<=1$, $abs(z)<=1$ and $abs(y+z)<=1$. This hexagon is an affine regular hexagon. Bohnenblust's bound [3] gives the planar Jung constant at most $4/3$, in the convention $2"radius"/"diameter"$. Alonso, Martín and Papini [4] discuss equality for the hexagonal plane. The diameter here is $2r_0$. These facts give the factor $4/3$ for $r_b/r_0$ directly when $r_0>0$. They leave open which configurations are generated by admissible pressure data and how small the multiplier becomes on a fixed band.

Subtracting adiabatic compression when computing the irreversible thermal energy flux at a shock is established practice. For example, Schaal and Springel [5, Eq. 6] give the corresponding gas-dynamical diagnostic. Our application uses this convention in a specific shifted-pressure, three-continuum family. We do not claim an identification of the split from total entropy production alone.

== 9.2#h(.45em)Scope of the claims

The proposed contributions are the fixed-band sharp multiplier and narrow two-gauge extremizers, the attainment proof for a common profile, the six-coordinate distinction between checking a sum and preserving the known terms, and the clipped correction in Theorem 4. The sources reviewed establish nearby results. We have not established priority for this combination or ruled out equivalent formulations.

Several restrictions affect any proposed use. Pressure ratios refer to the effective pressure on the two sides of a front. Summing them is an additional observation and must have a defensible error interval. It does not mean a measurement of stagnation pressure. The unknowns are restricted to a family with matched face traces before wave collisions, a prescribed constitutive law, and an explicit common numerical history. No inference on the location of shocks in arbitrary data is involved. The calculated extrema give conditional error guarantees only if the true field belongs to that family.

Changing the relative weights on compression, shock heating and spatial error changes the norm and can move the transition. Laboratory Mach number does not select the branch of the bound. The marked incoming normal Mach number does. Extending the result to curved fronts, elastic solids or unknown fluxes requires a new reduction.

== 9.3#h(.45em)A directly testable prediction

In a controlled experiment one can fix the calibrated pressure band, take two equal-width gauges as in Theorem 2, and vary their common width. The deviation of the ratio from the limiting multiplier is bounded by $2t^2/(3delta)$ whenever $K>1$. The corresponding report from a measured interval can be tested for feasibility without reconstructing a reference flow. This is an exact statement about the mathematical observation model. A laboratory test would also have to validate the pressure law, the interval coverage and the mapping from gauge positions to front traces.

#linebreak-section(10, [Formal evidence and reproducibility])

The proofs accompany this manuscript under `proofs/formal`. Unless stated otherwise the namespace is `Kasumi.PressureBox`. Each named result below is a theorem in the indicated source module. The unrestricted ordering discussion in Section 3.1 is a direct mathematical argument. The end-to-end executable pressure theorem checks joint ordering.

#tight[
#table(columns:(115pt,130pt,1fr),align:(left,left,left),
[Claim],[Lean module],[Entry point],
[Fixed-sum extrema],[`BoxProjected`, `BoxMajor`],[`flat_minimum`, `pack_maximum`],
[Exact attainable range],[`BoxFibers`, `BoxEstimator`],[`values`, `diagnostic`],
[Theorem 1],[`BoxEstimator`, `BoxTest`],[`actual_optimum`, `realizable`, `radius_identity`],
[Theorem 2],[`BoxUniversal`, `BoxSharp`],[`smallest`, `sharp`],
[Finite width and threshold],[`BoxRateBound`, `BoxMach`],[`loss`, `relative`, `exact_regime`],
[Weak solution and rotation],[`BuriedWeakSolution`],[`BuriedWeak.vortical_solution`],
[Finite-volume comparison],[`BuriedFVComplete`],[`BuriedFV.complete`],
[Theorem 3],[`BoxSix`, `BoxSlack`],[`all_six`, `physical_iff`, `bare_balance`],
[Theorem 4],[`BoxAdaptive`],[`robust_iff`, `stop_exactly`],
[Two-gauge calculation],[`BoxExample`],[`sample_values`, `sharp_sample`],
)
]

From the research directory, use Lean 4.19.0 with the mathlib revision fixed in `proofs/lakefile.toml`. Initialize dependencies once as described in the repository guide, then run `python3 verify.py pressure` for the core statements and `python3 verify.py ledger` for the rational application. The checker rebuilds the relevant import closure with warnings as errors and trust level zero, inspects local axiom dependencies and independently replays the kernel declarations. The three standard dependencies allowed by the audit are propositional extensionality, classical choice and quotient soundness.

An AI coding assistant helped develop the mathematical arguments, Lean proofs and text of this working paper. The manuscript has not been peer reviewed. The trusted boundary includes the Lean kernel, its foundations and the pinned library. The typeset narrative, figures, complexity estimates, parsers, host runtime, measurements and priority assessment are outside the logical statements. All figures use analytic formulas and the worked fractions are verified separately in Lean.

== References

#tight[
#ref(1)[M. Bianchi, A. Cornaro and A. Torriero (2013). Majorization under constraints and bounds on the second Zagreb index. #emph[Mathematical Inequalities & Applications] 16, 329–347. #link("https://doi.org/10.7153/mia-16-25")[doi.org/10.7153/mia-16-25]]
#ref(2)[M. Casini, A. Garulli and A. Vicino (2006). On input design in $ell_infinity$ conditional set membership identification. #emph[Automatica] 42, 815–823. #link("https://doi.org/10.1016/j.automatica.2006.01.006")[doi.org/10.1016/j.automatica.2006.01.006]]
#ref(3)[F. Bohnenblust (1938). Convex regions and projections in Minkowski spaces. #emph[Annals of Mathematics] 39, 301–308. #link("https://doi.org/10.2307/1968786")[doi.org/10.2307/1968786]]
#ref(4)[J. Alonso, P. Martín and P. L. Papini (2026). Wheeling around Chebyshev centers and Jung constant in normed planes. #emph[Rendiconti del Circolo Matematico di Palermo] 75, 131. #link("https://doi.org/10.1007/s12215-026-01436-4")[doi.org/10.1007/s12215-026-01436-4]]
#ref(5)[K. Schaal and V. Springel (2015). Shock finding on a moving mesh. I. Shock statistics in non-radiative cosmological simulations. #emph[Monthly Notices of the Royal Astronomical Society] 446, 3992–4007. #link("https://doi.org/10.1093/mnras/stu2386")[doi.org/10.1093/mnras/stu2386]]
]

#linebreak-section([A], [An executable error certificate])

For the sum $X+Y+J$, both intermediate energy levels cancel. In particular, the exact marginal interval for the signed numerical contribution is
$ [N F-4T(b+3N), N F-4T(a+3N)]. $
Both endpoints are attained. Its optimal scalar radius is $A$, independent of the approximation order. The midpoint need not coincide with the sum of the three entries of a jointly optimal report. The reader returns this interval alongside the six entries.

== A.1#h(.45em)First order that certifies a target

For $x=x_j$ in Section 5, use $c_0=1$, $c_1=c_2=0$ and
$ (k+3)c_(k+3)=(k+1)c_(k+1)+2c_k, quad p_n (x)=sum_(k=0)^n c_k x^k. $
These coefficients are those of $(1+x)exp(-2x)/(1-x)$ and lie between zero and one by induction. The geometric tail gives
$ L_n (x)=(1-x)/(1+x) p_n (x) <= exp(-2x) <= L_n (x)+x^(n+1)/(1+x) = U_n (x). $
All endpoints lie in $[0,1]$. Multiply over the steps and subtract the resulting bounds from one in reverse order. The total half-width is
$ h_n=N/(2rho) (product_j U_n (x_j) - product_j L_n (x_j)). $

#lead([Proposition A.1.])[
For $eta=R-A+epsilon>0$ the reader returns the least order $n>=0$ with $h_n<=eta$. Its six estimates sum to $N F$ and each is within $R+epsilon$ of the physical comparison, for every admissible pressure vector. Here $epsilon>=0$.
]

#proof[Telescoping the product and using $sum_j x_j <= 1/14$ gives $h_n<=N/(2rho) dot 14^(-(n+1))$. Thus a finite search suffices. Theorem 4 makes $h_n<=eta$ necessary and sufficient for the independent interval problem. Test orders in sequence and use the clipped shift at the first success. For $eta=0$ the reader also accepts a zero initial width. Otherwise it may return the symbolic pressure result alone.]

== A.2#h(.45em)Exact checks

For Section 8 use one step of length $1/128$ and $epsilon=0$. The allowed half-width is $107/535040$. At order zero $h_0=4/10675$ and the certified bound is $34073/5465600$. At order one $h_1=8/4536875$ and the shifted estimate attains $R=1621/267520$. The order counts terms retained through degree $n$, including possible zero coefficients.

The companion program checked 313 input lines. Of 288 valid lines, 68 requested the pressure result alone, 60 achieved $R$, 127 returned a larger bound and 33 returned a symbolic result. Another 25 were rejected. A separate rational calculation enumerated slice vertices for at most eight gauges and used symmetry for larger equal boxes, up to 1,024. It also checked the exponential against alternating Taylor bounds.

#tight[#slot([Formal anchors.])[`BoxSigned.signed_iff`, `BoxClip.combinedQ`, `BoxGuarantee.optimal_receipt` and `BoxAuto.minimal`, `returns`, `honest`. Here prefixes denote files. See `records/ledger` for inputs and checks.]]

#linebreak-section([B], [Sharp width bounds on a nonuniform time grid])

Can a cheap estimate of $h_n$ avoid repeated evaluations of the product in Appendix A? Write $s=sum_j x_j$, $P_k=sum_j x_j^k$ and $D=exp(-2s)$. The steps are nonnegative with $s<=1/14$. Denote the product difference $product_j U_n (x_j)-product_j L_n (x_j)$ by $g_n$, so $h_n=N g_n/(2rho)$.

#lead([Theorem B.1.])[
At fixed $0<s<=1/14$ the best two constants, over all finite partitions of the total $s$, are
$ a_n (s) P_(n+1) <= g_n <= P_(n+1)/(1+s), quad
a_n (s) = cases(
(exp(-s)-D)/s & quad n=0,
D & quad n>=1
). $
One step gives equality on the right. Equal steps approach the factor on the left.
]

#emph[Proof.] Each lower factor is at least $t(x)=(1-x)/(1+x)$ and each upper factor is at most $1/(1+x)$. Replace one factor at a time in the product. Since the local difference is $x^(n+1)/(1+x)$, the upper bound is $P_(n+1)/(product_j (1+x_j))<=P_(n+1)/(1+s)$. This is exact on a single step. Writing $Z=product_j t(x_j)$, the same replacement gives
$ g_n >= Z sum_j x_j^(n+1)/(1-x_j) >= Z (P_(n+1)+P_(n+2)). $

We need $D<=Z(1+P_3)$. In `BuriedFV.decay_interval` the upper factor multiplying $Z$ is $1+2P_3/3+2P_5/5+s P_5$. It suffices to use $P_5<=s^2 P_3$. A direct check uses
$ log(D/Z)=2sum_j sum_(k>=1) x_j^(2k+1)/(2k+1)
 <= 2P_3/(3(1-s^2)) <= P_3/(1+P_3) <= log(1+P_3). $
If $m=max_j x_j$, then $P_3 P_(n+1)<=s^2 m^(n+2)<=s^2 P_(n+2)$. This proves $D P_(n+1)<=g_n$.

For $n>=1$, divide each replacement term by the product of the upper factors. Since $U_n (x)>=t(x)$, we obtain
$ (1-m)g_n <= P_(n+1) product_j U_n (x_j)
  <= P_(n+1)(D+P_(n+1)). $
Here $P_(n+1)<=s m^n<=m$, and $m<=1/2$, so $g_n/P_(n+1)<=D+4m$. Taking equal steps with $m$ arbitrarily small proves sharpness, uniformly in $n>=1$.

For $n=0$, the lower product is $Z$, while $U_0 (x)=1/(1+x)$. Since
$ 0<=1/(1+x)-exp(-x)<=x^2, quad 0<=D-Z<=P_3, $
the difference $g_0-(exp(-s)-D)$ lies between zero and $P_2+P_3<=2m s$. As $P_1=s$, division by $s$ gives the stated constant and proves its sharpness. #box[$square.stroked.small$]

== B.1#h(.45em)How close is the inexpensive estimate?

At $s=1/14$, the ratio $g_n/P_(n+1)$ is between $0.86687$ and $0.93334$ for every positive order. At order zero the lower bound rises to about $0.89859$. The first decimal pair is rounded outwards. The theorem optimizes over step lists with the specified total. In the shock model the physical time window may impose a stricter bound on $s$. In either case zero steps are harmless. For $s=0$ all widths vanish and a multiplicative ratio is undefined.

#tight[#slot([Formal anchors.])[`BoxPower.mult_upper` and `mult_lower`, `BoxPowerTails.width_sharp`, `BoxPowerMesh.mesh_rate`, `BoxPowerZero.zero_rate`, `BoxPowerOptimal.best_factors`. Lean uses the rational bound for $D/Z$ above. The logarithmic check is a separate derivation.]]

#linebreak-section([C], [Two possible orders suffice])

The sharp factors simplify to a rational test. Let $B_n=N P_(n+1)/(2rho)$. For every allowed schedule, including a schedule of zero length,
$ 6/7 B_n <= h_n <= B_n, quad 14 B_(n+1) <= B_n. $
Indeed, $D>=1-2s>=6/7$ and $P_(n+2)<=s P_(n+1)$. Fix the same allowance $eta$ as in Proposition A.1.

#lead([Theorem C.1.])[
For $eta>0$ take the first index $j$ with $6 B_j/7<=eta$. The least order satisfying $h_n<=eta$ is either $j$ or $j+1$. In fact $12h_(j+1)<=eta$. When $eta=0$ a finite order in this family exists exactly when $T=0$.
]

#proof[Every lower order fails by the first inequality. Moreover $12h_(j+1)<=12B_(j+1)<=6B_j/7$. If $T>0$, at least one clock is positive, so $B_n>0$ at every finite order. If $T=0$ then $B_0=0$.]

== C.1#h(.45em)Algorithm and cost

The code bisects the integer interval from zero to
$ K=floor(log_14 ceil((N+1)/(2rho eta))). $
It is long enough because $h_K<=N/(2rho 14^(K+1))<eta$ and $6B_K/7<=h_K$. At most $floor(log_2 K)+1$ power sum comparisons suffice for $K>=1$. For $K=0$ the index is already known. Evaluate the full report at $j$. Return it if its width passes, and otherwise evaluate and return the report at $j+1$. This saves product evaluations. Computing a power sum still visits the time steps, and the bit cost of each rational operation grows with the input and order.

== C.2#h(.45em)A paired test at the decision boundary

We used two identical pressure intervals $[2,7]$, sum $[4,14]$, and $T=1/128$, hence $R=A=5/32$. Normalize each of $(1)$, $(1,4,1,0)$, $(5,4,3,2,1,0,0,1)$ and a list of sixteen ones to sum to $T$. At each $j$ below we set $eta$ to $6 B_j/7$, $h_j (1-2^(-120))$, $h_j$ or $B_j$. Independent polynomial arithmetic computes all targets. Exactly 64 cases accept the first candidate and 64 use its neighbor.

#tight[#table(columns:(1fr, ..(39pt,)*8),align:(left,..(center,)*8),
[Candidate $j$],[0],[1],[2],[4],[8],[16],[32],[48],
[Time ratio],[1.00],[1.04],[1.30],[1.36],[1.95],[2.74],[5.86],[6.69],
[Scan (ms)],[1.22],[1.79],[2.65],[3.91],[9.78],[22.64],[82.11],[206.92],
[Bisection (ms)],[1.36],[1.91],[2.18],[3.11],[4.14],[6.82],[14.73],[29.13],
)]
#caption([Table C.1.])[For each input, divide the median elapsed time for the linear scan by that for bisection. The first row gives the median of 16 such ratios. The time rows give separate medians, so their quotient may differ. Seven repetitions in one Lean process alternated the order of the two methods. Other computations ran on the host. Small differences near one are inconclusive.]

All 1,792 replies matched their paired result after excluding the identifier and timer. The timer covers the computation and result formatting on an Apple M4 Max. It excludes parsing, external I/O and startup. These results are for the error certificate alone. The same six entries and bound are returned by construction.

#tight[#slot([Formal anchors.])[`BoxPowerExact.envelope_bounds` and `clock_exact`, `BoxPowerSearch.two_orders` and `BoxPowerPilot.short_eq`, `no_zero_budget`. See `examples/check_power.py` and `records/ledger`.]]
