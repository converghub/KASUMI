#import "style.typ": *
#show: paper.with(
  id:"WP 04",
  title:"A calibration threshold for separating shock heating from numerical error",
  short:"Two observations of a three-phase shock train",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
In an explicit family of three compressible continua, all phases cross moving shocks with nonzero slip, drag heating and amplified vorticity. Two integrated observations suffice to calculate the smallest worst error for jointly estimating compression work, two heat sources and three signed numerical errors. The same observations give the largest possible error of a specified moving finite-volume cell. The estimate requires no reference flow. With exposure known, at most $8N$ candidates suffice for $N$ pressure ratios. An interval of exposures requires at most $12N$. In a noiseless two-tile example the optimal radius jumps from zero to $1/616$ at an exposure ratio of $45/44$. We classify this jump for all endpoint pairs. Lean proofs cover the weak balances, observation law, finite scans, radius and calibration transition. We also derive separate analytic bounds when the report must itself come from a compatible flow.
]
#mini[Keywords #h(4pt) Shock waves · Vorticity · Slip · Optimal recovery · Calibration · Lean]

= 1#h(.65em)When a second explanation appears

Suppose the same pair of noiseless readings admits only one energy balance. How much uncertainty in the exposure can we allow before this conclusion fails? In Figure 1 the true pressure ratios are 2 and 4. We let the receiver consider any pair in $[2,4]$ and an exposure between $1/(112g)$ and $1/112$. Increasing $g$ by an arbitrarily small amount across a critical value changes what can be guaranteed.

#let jump-chart = {
  let x(s) = 31pt + 56pt*s
  let y(r) = 117pt - 24pt*r
  set text(size:9pt)
  box(width:100%,height:151pt)[
    #for a in range(5) {
      place(top+left,dx:14pt,dy:y(a)-3pt,text(fill:grey,str(a)))
      place(top+left,line(start:(x(0),y(a)),end:(x(4),y(a)),stroke:.5pt+rule))
      place(top+left,dx:x(a)-2.3pt,dy:123pt,text(fill:grey,str(a)))
    }
    #place(top+left,dx:x(0),dy:0pt,[$616 R$])
    #place(top+left,dx:x(1.64),dy:138pt,[$44(g-1)$])
    #place(top+left,line(start:(x(1),y(0)),end:(x(1),y(4)),stroke:(paint:grey,thickness:.7pt,dash:"dashed")))
    #place(top+left,line(start:(x(0),y(0)),end:(x(1),y(0)),stroke:1.8pt+ink))
    #place(top+left,line(start:(x(1),y(1)),end:(x(2),y(2)),stroke:1.8pt+teal))
    #place(top+left,line(start:(x(1),y(2)),end:(x(2),y(2)),stroke:1.8pt+rust))
    #place(top+left,line(start:(x(2),y(2)),end:(x(4),y(4)),stroke:1.8pt+ink))
    #for (n,fill) in ((0,white),(1,teal),(2,rust)) {
      place(top+left,dx:x(1)-2.5pt,dy:y(n)-2.5pt,circle(radius:2.5pt,fill:fill,stroke:1pt+ink))
    }
    #place(top+left,dx:280pt,dy:11pt,block(width:166pt)[
      #set par(justify:false,leading:3.5pt,spacing:6.5pt)
      #head[Balanced estimate] \
      Use any six real entries satisfying the energy and error guarantees.

      #text(fill:rust,weight:"bold")[Compatible flow] \
      Require the entries to come from one flow fitting the readings.

      *Common values* \
      Both models give the same radius on the dark segments.
    ])
  ]
}
#jump-chart
#caption([Figure 1.])[At $g=45/44$ a second isolated value of the pressure sum becomes possible. A filled dot marks the value at the threshold. Equations and proofs are in Sections 7 to 9. The plot ends at $g=12/11$ before saturation at $13/11$.]

The distinction matters even for a perfectly identified balance. A zero radius means the six terms are known. The computed internal energy can still have a large error.


== 1.1#h(.45em)Scope and route through the proof

The model consists of opposed planar shocks in adjacent tiles. All three continua have their own velocity and thermodynamic state. The field is uniform in one transverse direction and stretches in the other. The designated solid is a fluidized continuum with isotropic stress. We prescribe an autonomous drag law and a finite interval before the fronts meet. These hypotheses make both the forward and inverse problems explicit.

Sections 2 to 9 solve the inverse problem from a finite set of identities. Sections 10 to 15 construct the flow, detector and discrete evolution giving those identities. Section 16 tests the resulting calculation. Sections 17 and 18 situate the result and delimit the formal proof.

#linebreak-section(2, [A six-component recovery problem])

== 2.1#h(.45em)The information available

Fix $N>=1$ unobserved effective pressure ratios $p_k in [ell,h]$, where $1<ell<=h$. All quantities are nondimensional. Set $L=ell-1$, $U=h-1$ and
$ q(p)=(p-1)^2/(p+3), quad overline(q)(p)=p-1-q(p)=(4(p-1))/(p+3). $
The pressure statistics are $x=sum_k q(p_k)$ and $y=sum_k overline(q)(p_k)$. Write $d=x+y=sum_k (p_k-1)$ for the total pressure excess. The receiver obtains a vector $(A,C)$ with
$ abs(A-4W x)+abs(C-4W y)<=E . $
The error budget $E>=0$ is known. Either the exposure $W>0$ is known or it can be any value in a given interval $[W_-,W_+]$ with $0<W_-<=W_+$. In the interval case we require $A,C>=0$ and $A+C+E>0$. The pressures are compatible if the bound holds for at least one allowed exposure. Let $cal(S)$ consist of all compatible pairs $(x,y)$ and $cal(D)$ of all their sums. Both sets are compact. Empty sets signal inconsistent input.

== 2.2#h(.45em)What must be recovered

Fix $delta=L/(16(3ell+1))$, a final time $0<=T<=delta$, nonnegative pressure shifts with sum $Lambda$, and three prescribed numerical increments $G_"sd",G_"be",G_"calc"$. Sections 10 to 15 give conditions under which these are independent of the hidden pressures. Put
$ kappa=(1-2delta)log(1+T)/T, quad G_0=4T N(4+Lambda), quad F_0=32N(T+delta log(1+T)). $
At $T=0$ use $kappa=1-2delta$. In every case $0<kappa<=1$. The total continuum increment is $G=G_0+4T d$. The target consists of six energy increments
$ underbrace((G-S-F, S, F), "physical") , quad underbrace((G_"sd"-G, G_"be"-G_"sd", G_"calc"-G_"be"), "numerical") $
where $S=4T x$ and $F=F_0+4T(1-kappa)d$. In order, these are compression work, irreversible shock heat, drag heat, spatial error, temporal error and iteration error. Their sum is $G_"calc"$. The last three sum to $cal(E)=G_"calc"-G$.

#lead([Theorem 1.])[
For consistent data write $a=min cal(D)$, $b=max cal(D)$ and $w=b-a$. In the maximum norm on the six entries the smallest worst error is $R=2T w$. A report attaining this bound closes the balance, gives the last two entries exactly and estimates $cal(E)$ by its range midpoint $hat(cal(E))$. The largest possible $abs(cal(E))$ is exactly $abs(hat(cal(E)))+R$.
]

More precisely, writing $H(x,y)$ for the target, the risk is
$ R=min_(u in RR^6) max_((x,y) in cal(S)) norm(u-H(x,y))_infinity . $
Requiring the report to come from a single compatible flow leads to a different problem in Section 8. Both problems allow gaps in $cal(D)$.


== 2.3#h(.45em)A lower bound and the difficulty with midpoints

At the two extreme values of $d$, the spatial errors differ by $4T w$. Their total numerical errors also differ by $4T w$. Half of this difference is unavoidable even if one discards all balance constraints. To attain it, a report must simultaneously control the first three entries. The work varies with
$ z=kappa d-x=-(1-kappa)x+kappa y . $
Independently centering the ranges of $x,y,d$ need not preserve $d=x+y$. We will exploit the geometry of the admissible pairs to correct the imbalance without exceeding the lower bound. This is where the form of the two measurements enters.

#linebreak-section(3, [Which pressure statistics can occur?])

== 3.1#h(.45em)A section at fixed excess

Write $phi(v)=v^2/(v+4)$, so $q(p)=phi(p-1)$. Let $d in [N L,N U]$. For $k=0,...,N-1$ put
$ m=N-1-k, quad D_k=k U+m L, quad B_k=k phi(U)+m phi(L). $
A row is active on $D_k+[L,U]$. These closed row intervals cover $[N L,N U]$ and successive ones meet at an endpoint. When $L=U$ every row gives the same point.

#lead([Lemma 1.])[
Before imposing observations the possible values of $x$ at fixed $d$ are exactly
$ P(d)=d^2/(d+4N) <= x <= Q(d)=B_k+phi(d-D_k), $
using any active row. Both boundary functions are nondecreasing and 1-Lipschitz.
]

#proof[The function $phi$ is strictly convex with $phi'(v)=1-16/(v+4)^2 in (0,1)$ on the excess band. The equal distribution $d/N$ minimizes the sum by Jensen's inequality. To maximize it, take two strictly interior excesses and transfer from the smaller to the larger until a bound binds. This preserves the sum and increases the objective. The final distribution has $k$ upper endpoints, $m$ lower endpoints and one remainder. If the remainder is an endpoint, the adjacent representations agree. A segment from the equal distribution to a maximizing distribution stays in the pressure box and has fixed sum. Continuity supplies all intermediate values. The derivative bounds hold on each row and the joins are continuous, giving the stated global bounds.]

== 3.2#h(.45em)Rectangles between oppositely ordered pairs

Let $cal(P)$ denote the prior set in the $(x,y)$ plane, with $y=d-x$. Its boundary functions for the second coordinate are $d-Q(d)$ and $d-P(d)$, also nondecreasing and 1-Lipschitz. Hence a point between global coordinate bounds has sum in $[N L,N U]$, since both minima occur at $N L$ and both maxima at $N U$.

#lead([Lemma 2.])[
If $(x_0,y_0),(x_1,y_1) in cal(P)$ with $x_0<=x_1$ and $y_1<=y_0$, the entire rectangle $[x_0,x_1] times [y_1,y_0]$ lies in $cal(P)$.
]

#proof[For a point $(x,y)$ of this rectangle set $d_i=x_i+y_i$. If $d<=d_0$, then $P(d)<=P(d_0)<=x$. If $d>d_0$, use $P(d)-P(d_0)<=d-d_0<=x-x_0$. Similarly $x<= Q(d)$ follows from $x<=x_1<=Q(d_1)$ when $d>=d_1$, and otherwise from $Q(d_1)-Q(d)<=d_1-d<=x_1-x$. Lemma 1 now applies.]

The extremal distributions are standard consequences of majorization [1]. Realizing the full section is necessary here because the data may isolate an interior value of $x$.


#let width-chart = {
  let x(t) = 39pt + 64pt*(t - 2)
  let y(v) = 96pt - 500pt*v
  let hd(t) = if t<=4 { .2+(t - 1)*(t - 1)/(t+3) } else {9/7 + (t - 3)*(t - 3)/(t+1)}
  let ys(t) = y(hd(t)-t*t/(t+8))
  set text(size:9pt)
  box(width:100%,height:117pt)[
    #for a in (0,.05,.1,.15) {
      place(top+left,dx:8pt,dy:y(a)-3pt,text(fill:grey,str(a)))
      place(top+left,line(start:(x(2),y(a)),end:(x(6),y(a)),stroke:.4pt+rule))
    }
    #for t in range(2,7) {
      place(top+left,dx:x(t)-2.3pt,dy:101pt,text(fill:grey,str(t)))
    }
    #place(top+left,dx:300pt,dy:93pt,[$d$])
    #place(top+left,dx:39pt,dy:3pt,[$Q(d)-P(d)$])
    #for k in range(160) {
      let a = 2+k/40
      place(top+left,line(start:(x(a),ys(a)),end:(x(a+.025),ys(a+.025)),stroke:(cap:"round",paint:teal,thickness:1.65pt)))
    }
    #place(top+left,line(start:(x(4),ys(4)),end:(x(4),y(0)),stroke:(paint:rust,thickness:.8pt,dash:"dashed")))
    #place(top+left,dx:180pt,dy:7pt,text(fill:rust)[$16/105$])
    #place(top+left,dx:322pt,dy:21pt,block(width:122pt)[
      #set par(justify:false,leading:4pt)
      #head[Two active rows] \
      At $d=4$ both rows describe the endpoint pair $(2,4)$. Equal pressures $(3,3)$ give the opposite extreme.
    ])
  ]
}
#width-chart
#caption([Figure 2.])[Range of $x$ at a given $d$ before observing either channel for $N=2$ and $[ell,h]=[2,4]$. The two analytic branches join at the largest gap between equal and concentrated distributions.]


#linebreak-section(4, [Eliminating the exposure])

Let $s=A+C$ and $j=A-C$. Use $v=x-y=2x-d$ for the contrast. The identity
$ abs(r_1)+abs(r_2)=max(abs(r_1+r_2),abs(r_1-r_2)) $
turns the two-channel error budget into constraints on $d$ and $v$. We write these as $d in [d_-,d_+]$ and $V_- (d)<=v<=V_+ (d)$.

== 4.1#h(.45em)Known exposure

With $u=1/(4W)$ the four bounds are
$ d_-=(s-E)u, quad d_+=(s+E)u, quad V_- (d)=(j-E)u, quad V_+ (d)=(j+E)u . $
This case allows signed data. In particular a negative recorded coordinate need not imply inconsistency if the error budget covers it.

== 4.2#h(.45em)Interval of exposures

Assume the interval case of Section 2. Put $u_-=1/(4W_+)$ and $u_+=1/(4W_-)$. For a given $d>=0$ the feasible inverse scales from the sum test are
$ I_d=[u_-,u_+] inter [d/(s+E),+infinity) inter J_d, quad
 J_d=cases([0,d/(s-E)] & "if " s>E,[0,+infinity) & "if " s<=E). $
This interval is nonempty exactly for $(s-E)u_-<=d<=(s+E)u_+$. Given $u in I_d$, require $(j-E)u<=v<=(j+E)u$. Their union over $u$ is an interval because this is the projection of linear inequalities in $(u,v)$.

For $c in {j-E,-j-E}$ put
$ B(c)=cases(c u_- & quad c>=0,c u_+ & quad c<0), quad
 M(c)=cases(c/(s+E) & quad c>=0,max(-1,c/(s-E)) & quad c<0 and s>E,-1 & quad c<0 and s<=E). $
Define $J(c,d)=max(B(c),M(c)d)$. The lower endpoint for $v$ is the minimum of $(j-E)u$ over $I_d$. For the upper endpoint minimize $(-j-E)u$ and negate. In both cases $abs(v)<=d$ already holds on $cal(P)$, allowing slopes below $-1$ to be clipped.

#lead([Lemma 3.])[
On the prior set the exposure can be eliminated exactly using
$ d_-=(s-E)u_-, quad d_+=(s+E)u_+, quad
 V_- (d)=J(j-E,d), quad V_+ (d)=-J(-j-E,d). $
All linear pieces of the contrast bounds have slopes in $[-1,1]$.
]

The formulas follow from the appropriate end of $I_d$ for each sign of $c$. The upper bound on the slopes uses $abs(j)<=s$ and $E>=0$. This is why the interval model imposes the sign restriction on the two observed coordinates.

== 4.3#h(.45em)One tile

When $E=0$ and $N=1$, consistency forces $C>0$ and $p=1+4A/C$. Both channels have the same exposure, which cancels in the ratio. Indeed
$ A/C=frac(q(p),overline(q)(p))=(p-1)/4, quad W=(A+C)/(4(p-1)) . $
Check both resulting values against the prior intervals. Conversely any $C>0$ and $A>0$ yielding admissible $p,W$ in these formulas reproduce both readings. The phenomenon in Figure 1 first becomes possible with two tiles.


#linebreak-section(5, [A finite search with no pressure inversion])

== 5.1#h(.45em)Testing the sum

Intersect each row with $[d_-,d_+]$. On it set
$ X_- (d)=max(P(d),(d+V_- (d))/2), quad
  X_+ (d)=min(Q(d),(d+V_+ (d))/2). $
Then $d in cal(D)$ exactly when $X_- (d)<=X_+ (d)$, and $x$ ranges over that entire interval. Equivalently, intersect the row with
$ 2P(d)-d<=V_+ (d), quad 2Q(d)-d>=V_- (d). $
Indeed the untrimmed contrast interval is nonempty by Section 4. If clipping to $[-d,d]$ removes it entirely then one of these inequalities fails. They otherwise express intersection of two closed intervals. In the exposure interval case reject $C+E=0$ immediately since $y>0$.

Write $r=d-D_k$, $J_k=2B_k-D_k$. The left sides are
$ d(d-4N)/(d+4N), quad J_k+r(r-4)/(r+4), $
respectively. All denominators are positive. The upper contrast bound is a constant $c$, possibly restricted also by a line $m d$. The constant requires
$ d^2-(4N+c)d-4N c<=0, $
and the line requires $(1-m)d<=4N(1+m)$ because $d>0$. Thus a single closed interval remains, possibly empty or a point. Each lower bound $c+m d$ on the contrast requires
$ (1-m)r^2+(J_k-c-m D_k-4)r+4(J_k-c-m D_k)>=0 . $
Here $m=0$ for a constant. A positive leading coefficient excludes at most one open interval. A zero leading coefficient imposes a linear test. Double roots do not remove points.

#lead([Theorem 2.])[
The possible sums are a union of at most $2N$ closed intervals for known exposure and $3N$ for interval exposure. Testing both $x$ bounds at each surviving interval endpoint gives at most $8N$ or $12N$ pairs respectively. Their extrema in $x,y,d$ agree with those over all of $cal(S)$.
]

#proof[There is one lower line in the known case and at most two otherwise. Removing each open interval increases the number of components by at most one. Averaging each contrast bound with $d$ gives slopes in $[0,1]$. Taking minima and maxima preserves monotonicity and the 1-Lipschitz bound. Thus $X_(plus.minus)(d)$ and $d-X_(plus.minus)(d)$ are nondecreasing across the entire prior range, even between disjoint feasible intervals. Each extremum occurs at a tested endpoint.]

== 5.2#h(.45em)A shorter final step

A four-point reduction follows directly. Find the smallest and largest surviving sums $a,b$. For each $d in {a,b}$ retain the two pairs $(X_(plus.minus) (d),d-X_(plus.minus) (d))$. Every feasible pair satisfies
$ X_- (a)<=x<=X_+ (b), quad a-X_+ (a)<=y<=b-X_- (b) . $
Monotonicity gives the inequalities. The retained pairs attain all four bounds and both sum endpoints. This refinement leaves the row tests in place. The formal scans enumerate per-interval candidates. Their cardinality counts algebraic points, without a bound on bit lengths or run time.


== 5.3#h(.45em)A gap with known exposure

For $N=1$, $[ell,h]=[2,4]$, $W=1/112$, take $(A,C)=(9/196,1/35)$ and $E=19/490$. After intersecting with the prior, the sum test leaves $[1,3]$. The contrast is $d(d-4)\/(d+4)$ and must lie between $-3/5$ and $11/7$. Only the lower bound is active, giving
$ (d-1)(5d-12)>=0, quad cal(D)={1} union [12/5,3]. $
The value 2 lies in the hull of the possible sums but has no compatible pressure.

#linebreak-section(6, [Attaining the conditional radius])

== 6.1#h(.45em)Why the sum controls each channel

For a scalar $f$ on $cal(S)$ write $Delta f=max f-min f$ and $m_f=(max f+min f)/2$. Assume $cal(S)$ nonempty.

#lead([Lemma 4.])[$Delta x<=w$ and $Delta y<=w$, where $w=Delta d$.]

#proof[Take two feasible points $(x_0,y_0),(x_1,y_1)$ with $x_0<=x_1$. If $y_0<=y_1$, their sum difference dominates $x_1-x_0$. Otherwise consider the rectangle of Lemma 2. Each contrast inequality $v>=c+m d$ is of the form $(1-m)x-(1+m)y>=c$, most restrictive at $(x_0,y_0)$ since $abs(m)<=1$. The upper inequalities follow at the opposite corner. Only the sum constraint can remove points in the rectangle.

In both models $x_1-x_0<=d_+-d_-$. For the known exposure this follows directly from $abs(x-A u)<=u E$. For the interval case use $(A-E)u_-<=x<=(A+E)u_+$, using $x>=0$ if $A<E$, and $C>=0$. Hence
$ [y_1,y_0] inter [d_- -x_0,d_+ -x_1] != emptyset . $
Any $y$ in that intersection gives two feasible points with first coordinates $x_0,x_1$ and the same second coordinate. Their sum difference is $x_1-x_0$. The proof for $y$ exchanges the axes.]

== 6.2#h(.45em)Proof of Theorem 1

Start with the formula in Section 2 evaluated at $x=m_x$ and $y=m_y$. Write $e=m_x+m_y-m_d$. Subtract $4T e$ from the drag entry and add it to the spatial error. This preserves the sum. The inclusions $min x+min y<=a<=b<=max x+max y$ give
$ abs(e)<=(Delta x+Delta y-w)/2<=w/2 . $
Put $u=x-m_x$, $v=y-m_y$, $t=d-m_d$. The six true entries minus their estimates are $4T$ times
$ (-(1-kappa)u+kappa v, quad u, quad (1-kappa)t+kappa e, quad -t, quad 0, quad 0). $
All six magnitudes after scaling are at most $2T w$. The lower bound in Section 2.3 proves optimality. The total numerical error differs from its estimate by $-4T t$. Both signs of $2T w$ occur, so the triangle upper bound on its absolute value is attained. #box[$square.stroked.small$]

== 6.3#h(.45em)Before observing the readings

For known $W$ the worst optimal radius over all readings is $min(T E/W,2T N(h-ell))$. The prior and the sum test give this upper bound. Take two uniform pressure vectors with excess sums separated by $min(N(h-ell),E/(2W))$. Both channels increase with pressure, so the distance between the noiseless readings in the 1-norm is at most $2E$. Their midpoint admits both vectors and forces the stated bound.


== 6.4#h(.45em)When the correction is needed

Take $N=2$, $[ell,h]=[2,4]$, $W=1/4$, $(A,C)=(1,2)$ and $E=1$. The tests are $2<=d<=4$ and $-2<=x-y<=0$. The latter is automatic on this range since $2P(d)-d>=-2$ and $q(p)<(p-1)/2$. At $d=2$ the only pair is $(2/5,8/5)$. At $d=4$ the first channel spans $[4/3,52/35]$. Theorem 2 gives
$ m_x=33/35, quad m_y=32/15, quad m_d=3, quad e=8/105 . $
Before correction, the estimated spatial error at the low endpoint misses by $4T(1+8/105)$. For $T>0$ this exceeds the optimal radius $4T$. The correction removes precisely that excess, while retaining an exact sum for all six terms.

#linebreak-section(7, [The calibration transition for two pressures])

Fix an exposure $W_*$ and generate a noiseless reading with the pair $(ell,h)$. For that reading permit any pressure pair in the band and any exposure $W in [W_* \/ g,W_*]$, $g>=1$. The estimator has no information about the generating pressures beyond the reading and the band. Set
$ d_0=L+U, quad K=L U+2d_0, quad beta=(phi(L)+phi(U))/d_0, $
$ d_* = U+(2U(U-L))/K, quad d_infinity=d_0+(2(U-L)^2)/K, quad g_* = d_* /d_0 . $

#lead([Theorem 3.])[
An interval with reversed endpoints is empty. For every $g>=1$ the possible sums and the optimal balanced radius are
$ cal(D)(g)={d_0} union [max(d_0,d_*),min(g d_0,d_infinity)], $
$ R(g)=cases(0 & quad g<g_*,2T(min(g d_0,d_infinity)-d_0) & quad g>=g_*). $
For $T>0$ a discontinuity occurs on $[1,infinity)$ exactly when $L K < 2U(U-L)$. Its position is $g_*$ and its height is $2T(d_*-d_0)$.
]

#proof[The reading forces $x=beta d$ and $d_0<=d<=g d_0$. On $[d_0,2U]$ use the row with one upper endpoint. Substitution in Lemma 1 and simplification give
$ (Q(d)-beta d)(d-U+4)=(1-beta)(d-d_0)(d-d_*), $
$ (beta d-P(d))(d+8)=(1-beta)d(d_infinity-d). $
Here $0<beta<1$, $d_0<=d_infinity<=2U$ and $d_*<d_infinity$. The last two upper comparisons follow from $K>=2(U-L)$ and $d_infinity-d_* = L(1-2(U-L)/K)>0$. This proves the set identity. Apply Theorem 1, observing that $g_*>1$ exactly under the displayed strict condition. If $g_*<=1$ the formula is continuous at all allowed $g$.]

== 7.1#h(.45em)The jump in Figure 1

Let $[ell,h]=[2,4]$ and $T=W_*=delta=1/112$. The two channels give $(A,C)=(13/245,22/245)$. Now $beta=13/35$, $d_0=4$, $d_*=45/11$, $d_infinity=52/11$. Up to $g=13/11$ the formulas become
$ cal(D)(g)={4} union [45/11,4g], quad
 R(g)=cases(0 & quad 1<=g<45/44,(g-1)/14 & quad 45/44<=g<=13/11). $
At $g=45/44$, both $(2,4)$ and $(23/11,4)$ fit at the two opposite exposures. Only two values of $d$ occur and $R=1/616$. At $g=13/11$ the uniform pair $(37/11,37/11)$ becomes possible, after which $R=1/77$.


#let branches = {
  let x(z) = 85pt+44pt*z
  set text(size:9pt)
  box(width:100%,height:125pt)[
    #place(top+left,dx:17pt,dy:5pt,[$g$])
    #place(top+left,dx:x(2.93),dy:4pt,[$11(d-4)$])
    #for i in range(9) {
      place(top+left,dx:x(i)-2pt,dy:20pt,text(fill:grey,str(i)))
      place(top+left,line(start:(x(i),34pt),end:(x(i),117pt),stroke:.5pt+rule))
    }
    #for (i,p) in ((0,("1",0)),(1,("89/88",.5)),(2,("45/44",1)),(3,("12/11",4)),(4,("13/11",8))) {
      let y = 39pt + 18pt*i
      place(top+left,dx:11pt,dy:y - 3pt,text(weight:if i==2 {"bold"} else {"regular"},fill:if i==2 {rust} else {ink},p.at(0)))
      place(top+left,dx:x(0)-2.4pt,dy:y - 2.4pt,circle(radius:2.4pt,fill:ink))
      if i>=2 {
        if i>2 {place(top+left,line(start:(x(1),y),end:(x(p.at(1)),y),stroke:1.9pt+teal))}
        place(top+left,dx:x(1)-2.4pt,dy:y - 2.4pt,circle(radius:2.4pt,fill:if i==2 {rust} else {teal}))
        if i>2 {place(top+left,dx:x(p.at(1))-2.4pt,dy:y - 2.4pt,circle(radius:2.4pt,fill:teal))}
      }
    }
  ]
}
#branches
#caption([Figure 3.])[Possible pressure sums for five calibration ratios, in scaled excess coordinates. At the threshold the extra branch is a point. The excluded interval between the black dot and the new branch persists for all larger $g$.]


#linebreak-section(8, [If the report must come from a compatible flow])

We now impose an additional constraint. One pressure vector fitting the data must produce all six reported entries. Different possible explanations of the same data may use different admissible exposures. Let $R_"fit"$ be the resulting minimum worst error. Sections 8 and 9 are analytic extensions. Their results are separate from the Lean verification of Theorems 1 to 3.

== 8.1#h(.45em)An exact criterion for any set of possible sums

Assume $T>0$. At $T=0$ all entries are independent of the pressure vector. As in Section 2 let $z=kappa d-x$. Denote the global extrema by $x_-,x_+,z_-,z_+$ and put $c_-=x_-+z_-$, $c_+=x_++z_+$. From Lemma 4 and $z=-(1-kappa)x+kappa y$ we have $Delta z<=w$. Also $c_-<=kappa a<=kappa b<=c_+$.

#lead([Theorem 4.])[
For every nonempty compatibility set of Section 2,
$ R_"fit"/(4T) = min_(d in cal(D)) max (d-a,b-d,(c_+-kappa d)/2,(kappa d-c_-)/2). $
If $cal(D)=[a,b]$ this simplifies to
$ R_"fit"/(4T) = max (w/2,(c_+-kappa a)/(2+kappa),(kappa b-c_-)/(2+kappa)). $
]

#proof[Measure all errors in units of $4T$. For any two flows the loss is the largest absolute difference in $d,x,z$. The spatial, shock and work entries give these differences. The drag difference is bounded by the sum difference and the last two entries coincide.

Choose a candidate sum $d in cal(D)$. To achieve normalized radius $r$ we need $d-a<=r$ and $b-d<=r$. With these in force a first coordinate of a valid report must belong to the three intervals
$ [X_- (d),X_+ (d)], quad [x_+-r,x_-+r], quad
 [kappa d-z_- -r, kappa d-z_++r]. $
These encode feasibility, the shock entry and the work entry. They are nonempty since $Delta x,Delta z<=w<=2r$. The first intersects the second. Indeed the upper section endpoint at $d$ is at most $r$ below the global maximum, and the lower section endpoint at most $r$ above the global minimum, by the 1-Lipschitz bounds. The same argument for the $z$ section shows that the first and third intersect. Its endpoints $kappa d-X_(plus.minus)(d)$ are 1-Lipschitz because $X_(plus.minus)$ are nondecreasing and 1-Lipschitz.

The last two intervals intersect exactly when $c_+-2r<=kappa d<=c_-+2r$. Pairwise intersection suffices on the real line. This proves the first formula and compactness gives attainment.

When the sum set is connected it remains to intersect $[a,b]$, $[b-r,a+r]$ and $[(c_+-2r)/kappa,(c_-+2r)/kappa]$. For $r>=w/2$ the third interval is nonempty since $c_+-c_-<=2w$. Both meet $[a,b]$, since $c_+<=kappa b+Delta x$ and $c_- >= kappa a-Delta x$. Comparing their opposite ends gives the second formula.]


== 8.2#h(.45em)Evaluating the extra extrema

The four points in Section 5.2 can miss the maximum of $z$. Take $N=1$, $L=1$, $U=100$, $W=1/4$, $T=delta$, $(A,C)=(0,0)$ and $E=100$. The full band fits and $z=kappa d-phi(d)$ peaks strictly inside it since $phi'(1)<110/113<=kappa<=110/112<phi'(100)$.

To find the extrema, subdivide each surviving row interval at changes of the active pieces of $X_-$ and $X_+$. Linear and quadratic equations suffice after clearing positive denominators. Identical pieces can be treated as one. On each subinterval the endpoints of the work section are affine functions or have the form $kappa d-P(d)$ or $kappa d-Q(d)$. The only possible isolated stationary points are respectively
$ 4N(1/sqrt(1-kappa)-1), quad D_k+4(1/sqrt(1-kappa)-1). $
Include each when it belongs to the corresponding piece. Minimize the maximum of the four affine functions in Theorem 4 on each surviving interval by testing its endpoints and any pairwise intersections. This argument counts real operations. The coefficient $kappa$ includes a logarithm. The rational output verification in Section 16 concerns the balanced problem.

#linebreak-section(9, [How much does a compatible report cost?])

#lead([Theorem 5.])[
Over the model of Section 2, $R_"fit"<=2R$. If the possible sums form an interval, $R_"fit"<=(4R)/3$. Both factors are sharp. The second is a uniform supremum and can be approached with known exposure.
]

#proof[If $w=0$ or $T=0$ both radii vanish. Otherwise Lemma 4 bounds the difference of any two targets by $4T w=2R$. In the connected case use $c_+-kappa a<=(1+kappa)w$, since $z_+<=kappa b-x_-$, and similarly $kappa b-c_-<=(1+kappa)w$. Theorem 4 yields
$ R_"fit"/R <= (2(1+kappa))/(2+kappa) <= 4/3 . $
We give the examples proving sharpness below.]

== 9.1#h(.45em)An interval of sums and a limiting factor of four thirds

Take integers $n>=2$, $N=n^2$, $L=n^(-3)$, $U=n$, $T=delta$, any known $W>0$, $(A,C)=(0,0)$ and $E=4W n$. All prior pairs with $d<=n$ are allowed, hence $cal(D)=[1/n,n]$. At $b=n$, the equal distribution gives
$ X_- (b)=n^2/(n+4n^2)<1/4 . $
Keeping $N-1$ excesses at $L$ leaves one larger than $n-1/n$ and at most $U$. Since $phi(v)=v-4+16/(v+4)$, this gives $X_+ (b)>n-1/n-4$. Thus $sigma_b=X_+ (b)-X_- (b)$ satisfies $sigma_b/w arrow.r 1$ by Lemma 4. Also $delta arrow.r 0$, so $kappa arrow.r 1$.

The upper extrema satisfy $c_+>=kappa b+sigma_b$ because the two ends of this one section are both attained. By Theorem 4,
$ R_"fit"/R >= (2(kappa+sigma_b/w))/(2+kappa) arrow.r 4/3 . $
This limiting argument varies the prior, the observation budget and the time window. It does not assert sharpness at a fixed nonzero $T$.

#tight[
#align(center,table(columns:(80pt,60pt,60pt,60pt,60pt,60pt),align:(left,center,center,center,center,center),
[$n$],[6],[10],[50],[100],[1,000],
[$sigma_b/w$],[0.55277],[0.68768],[0.92092],[0.95904],[0.99576],
[$R_"fit"/R$],[1.03511],[1.12511],[1.28061],[1.30602],[1.33051],
))
]
#caption([Table 1.])[Lower bounds rounded down from rational arithmetic. Compute $sigma_b$ using the concentrated row and the equal pressures at $n$. Substitute $kappa>=(1-2delta)/(1+delta)$ into the last inequality, using $log(1+delta)>=delta/(1+delta)$ and $sigma_b/w<=1$.]

== 9.2#h(.45em)A disconnected sum set and a factor of two

On the noiseless ray of Section 7 any two targets at sums $d,d'$ differ in norm by $4T abs(d-d')$, since $0<beta<1$ and $abs(kappa-beta)<=1$. Write $a'=max(d_0,d_*)$ and $b'=min(g d_0,d_infinity)$. If $b'<a'$ the only sum is $d_0$. Otherwise the closest feasible sum to the midpoint of $[d_0,b']$ is the midpoint itself or $a'$. Indeed the latter lies no farther from the midpoint than $d_0$ when the midpoint is excluded. Therefore
$ R_"fit"=2T max(b'-d_0, 2(a'-d_0)) quad (b'>=a'). $
For Figure 1 this radius jumps to $1/308$ at $45/44$ and stays there until $g=23/22$. The two possible sums at the jump force twice the balanced radius. For general bands the difference in radii can persist at saturation. The condition is $2(d_*-d_0)>d_infinity-d_0$, or $U^2-L^2>L K$.

For instance $L=1$, $U=4$ give $K=14$, $d_0=5$, $d_* =40/7$ and $d_infinity=44/7$. Even with $g>=44/35$, the midpoint of the extreme sums is $79/14<40/7$. Hence $R=(18T)/7$ while $R_"fit"=(20T)/7$. Widening the permitted calibration interval further cannot restore equality for $T>0$.


#linebreak-section(10, [A three-phase flow realizing the model])

We now derive the identities used in Section 2. In laboratory coordinates $(X,Y,Z)$ let the center of tile $k=0,...,N-1$ be $c_k=xi+4k+2+D t$. The origin $xi$, translation speeds $D,B$ and shear $alpha!=0$ are arbitrary. On either half use $r in {-1,1}$ and $u=r(X-c_k) in [0,2]$. For $p=p_k$ put
$ f=1+t, quad tau=1/f, quad lambda=delta+t/2, quad c=(p+3)/(2(p-1)), $
$ R_c=(2(p-1)^2)/(p+3), quad R_u=(2(p-1)^2)/(3p+1), quad e=4(1+h), quad m=3e/4 . $
The shock is at $u=V(t)=2c lambda$, with contacts at $C_p (t)$ and $H(t)$, where
$ C_p (t)=V(0)+(e/4-(e-R_c)V(0))/(e-R_u)-t, quad H(t)=1-t . $
On $0<=t<=delta$ the order is strict. Indeed $0<R_u<R_c<e/2$, $V(0)<1/16$ and $(c+1)delta<=1/32$. The fraction in $C_p$ is greater than $3/16$ and less than $1/2$. These bounds give $0<V<C_p<H<2$.

#let layers = {
  set text(size:9pt)
  box(width:100%,height:84pt)[
    #for (i,(x,w,s)) in ((0,(8pt,78pt,[Compressed])),(1,(86pt,92pt,[Upstream])),(2,(178pt,121pt,[Buffer])),(3,(299pt,141pt,[Exterior]))) {
      place(top+left,dx:x,dy:28pt,rect(width:w,height:26pt,fill:if i==0 {teal} else if i==2 {rgb("#d2e7e4")} else {tint},stroke:none,inset:0pt,align(center+horizon,text(fill:if i==0 {white} else {ink},s))))
    }
    #for (x,m) in ((8pt,[$0$]),(86pt,[$V$]),(178pt,[$C_p$]),(299pt,[$H$]),(440pt,[$2$])) {
      place(top+left,line(start:(x,23pt),end:(x,59pt),stroke:if x==86pt {1.6pt+rust} else {.65pt+grey}))
      place(top+left,dx:x - 5pt,dy:63pt,m)
    }
    #place(top+left,dx:67pt,dy:5pt,text(weight:"bold",fill:rust)[Shock $arrow.r$])
    #place(top+left,dx:157pt,dy:5pt,text(fill:grey)[$arrow.l$ Contact])
    #place(top+left,dx:278pt,dy:5pt,text(fill:grey)[$arrow.l$ Contact])
  ]
}
#layers
#caption([Figure 4.])[One half of one tile, ordered by outward distance $u$. Arrows indicate motion in this coordinate. Widths are schematic. Reflection gives the other half.]

== 10.1#h(.45em)States between the fronts

Define a density factor $R_b$, pressure factor $P_b$, normal velocity offset $v$ and mass label $mu$ on the open layers by
#align(center,table(columns:(91pt,56pt,53pt,84pt,136pt),align:center,
[Range],[$R_b$],[$P_b$],[$v$],[$mu$],
[$(0,V)$],[$R_c$],[$p$],[$0$],[$R_c u$],
[$(V,C_p)$],[$R_u$],[$1$],[$-r$],[$R_u (u+t+2delta)$],
[$(C_p,H)$],[$e$],[$1$],[$-r$],[$m-e(H-u)$],
[$(H,2)$],[$tau$],[$1$],[$r(u-2)tau$],[$0$],
))
Let $j=(1,2,1)$, $s=(1,0,-1)$. Each phase $i=0,1,2$ has shift $L_i>=0$ with $sum_i L_i=Lambda$. Write $cal(A)>0$ for the slip amplitude defined next. Then
$ rho_i=j_i R_b tau, quad pi_i=j_i P_b tau, quad
 bold(v)_i=(D+v,B+s_i r cal(A),tau(Z+r alpha mu)). $
The mechanical pressure is $p_i^m=pi_i-L_i$ and the internal energy density is $e_i=pi_i+L_i$. These are shifted gases with heat capacity one and adiabatic index two. Density and effective pressure are strictly positive. The mechanical pressure can be negative. Each temperature is $theta_i=pi_i/rho_i=P_b/R_b$.


== 10.2#h(.45em)A common material coordinate

In the inner three layers $partial_u mu=R_b$. At $V$ the two traces of $mu$ equal $2(p-1)lambda$, and at $C_p$ they agree by its definition. Thus $mu$ runs from 0 to $m$ up to $H$. There it resets to zero. Along any phase trajectory inside a layer $dot(u)=r v$, so $mu$ is materially constant. These identities determine the transverse shear and will also eliminate the unknown pressures from the initial cell average.

== 10.3#h(.45em)The governing equations

In smooth regions use $partial_t U+nabla dot bold(F)=Q$ for each row of Section 11.4. For a general smooth state replace $chi+tau$ there by $nabla dot bold(v)_i$ and $H_i$ in the sources by $H_i+sum_j (theta_j-theta_i)$. This exchange of heat vanishes on the constructed solution. It becomes active on the averaged state in Section 15.


#linebreak-section(11, [Slip, drag and the smooth equations])

== 11.1#h(.45em)Prescribing a positive amplitude

Let $theta_c=p/R_c$, $theta_u=1/R_u$, $Delta theta=theta_c-theta_u=(p+1)/(2(p-1))$, $s_*=1-2delta$, and $Psi(z)=z log z-z$. Define
$ A_0=10+16(1+(h(h+3))/(2L^2)), quad
 A_p=A_0+(4Delta theta dot (p-1))/m (Psi(s_*)-Psi(1)). $
Use the positive square root of the following quantity, with $theta=P_b/R_b$,
$ cal(A)^2 = cases(
 A_p-4theta_c log f+4Delta theta log(s_*+mu/(p-1)) & quad 0<u<V,
 A_p-4theta log f & quad V<u<H,
 1-12t & quad H<u<2). $
At $V$ the last logarithm in the first line is $log f$. The traces of $cal(A)$ therefore agree. Since $Psi$ is minimized at 1, $A_p>=A_0$. On the inner layers $16max(theta,Delta theta)<=A_0-10$ and the logarithms have magnitude below one. Hence $cal(A)^2>=2$ inside and $1/4<=cal(A)^2<=1$ outside. Section 14.3 explains the offset $A_p$.

== 11.2#h(.45em)A local law

The drag graph is the path $0,1,2$, with identical edge coefficient $k$. Thermal exchange has coefficient one between every pair. Write $pi=pi_0$, $theta=pi_0/rho_0$, $a=norm(bold(v)_0-bold(v)_1)^2$. Set
$ I(theta)=(4theta-2)/(4theta+3+sqrt(32theta+9)), quad
 tau_* = max(1/2,pi max(I(theta),min(1,3-2pi))), $
$ k=(2pi tau_* (5-2min(2,max(1,a))))/(max(1/4,a)). $
Only the local state enters this continuous positive coefficient. Where $P_b=1$ we have $pi=tau<=1$ and $I(theta)<1$, so $tau_*=tau$. In the core $I(theta_c)=1/p$ and $3-2p tau<=1/p$ since $(3p-1)delta<=(2p-1)(p-1)$. This again gives $tau_*=tau$.

== 11.3#h(.45em)Verification on each open layer

Let $bold(R)_i=sum_j k_(i j)(bold(v)_i-bold(v)_j)$ and $H_i=1/2 sum_j k_(i j)norm(bold(v)_i-bold(v)_j)^2$, with $k_(i j)=k$ on edges and zero otherwise. Write $D_i=partial_t+bold(v)_i dot nabla$ and $chi=partial_X v$, equal to zero inside $H$ and $tau$ outside. Direct differentiation gives
$ D_i rho_i=-rho_i (chi+tau), quad D_i pi_i=-pi_i tau, quad
 R_b tau D_i cal(A)=-k cal(A), $
$ H_i=j_i k cal(A)^2/2=pi_i (2chi+tau)>0 . $
Here $D_i v=0$ and $D_i (tau(Z+r alpha mu))=0$. Thus $rho_i D_i bold(v)_i=-bold(R)_i$ and $D_i e_i+(e_i+p_i^m)(chi+tau)=H_i$. Mechanical pressure is spatially constant within each layer. Temperature differences vanish there, so the thermal exchange terms are zero.


== 11.4#h(.45em)Energy and entropy sources

With $E_i=e_i+rho_i norm(bold(v)_i)^2/2$ and $sigma_i=log pi_i-2log rho_i$, the seven components of the balance law in each layer are as follows. The vector momentum row counts three components.
#tight[
#align(center,table(columns:(92pt,170pt,165pt),align:(left,left,left),
[Density],[Flux],[Source on this solution],
[$rho_i$],[$rho_i bold(v)_i$],[$0$],
[$rho_i bold(v)_i$],[$rho_i bold(v)_i ⊗ bold(v)_i+p_i^m I$],[$-bold(R)_i$],
[$E_i$],[$(E_i+p_i^m)bold(v)_i$],[$H_i-bold(v)_i dot bold(R)_i$],
[$e_i$],[$e_i bold(v)_i$],[$H_i-p_i^m (chi+tau)$],
[$rho_i sigma_i$],[$rho_i sigma_i bold(v)_i$],[$H_i/theta_i$],
))
]

#linebreak-section(12, [A weak balance with moving shocks])

== 12.1#h(.45em)The interfaces

At the two contacts $C_p,H$ the normal velocity agrees with the interface speed on both sides, and mechanical pressure is continuous. This also holds at the tile center and the seams between tiles. A tangential velocity may jump at a contact. The shock instead moves at speed $D+r c$. The mass passing through it per unit time and transverse area is
$ J_i=j_i tau R_u (1+c)=j_i tau R_c c=j_i tau(p-1)>0 . $
Tangential velocities agree by the formulas for $mu$ and $cal(A)$. In the frame of the front the normal momentum and energy jump conditions reduce to
$ R_u (1+c)^2+1=R_c c^2+p, quad
 2theta_u+(1+c)^2/2=2theta_c+c^2/2. $
Both follow by substitution. Interphase forces are bounded on either side for fixed parameters. They have no singular contribution. Symmetry gives $sum_i bold(R)_i=0$ and $sum_i H_i=sum_i bold(v)_i dot bold(R)_i$, so the total momentum and energy exchanges cancel.

== 12.2#h(.45em)Thermal partition

Write $r_rho=R_c/R_u=(3p+1)/(p+3)$. We use the excess internal energy above isentropic compression to the downstream density [2,3]. For this shifted gas the isentropic effective pressure would be $pi_"in" r_rho^2$. The shift cancels at the common downstream density. Each shock contributes the following coefficients per $d t d Y d Z$,
$ a_i^S=J_i (theta_c-r_rho theta_u)=j_i tau q(p)/2, $
$ a_i^W=j_i tau(p+1)/2-L_i-a_i^S, quad
 a_i^sigma=J_i (log p-2log r_rho). $
The internal energy coefficient is the sum of the first two. The entropy coefficient is positive since the logarithmic factor vanishes at 1 and
$ frac(d,d p) (log p-2 log r_rho)=frac(3(p-1)^2,p(3p+1)(p+3))>0 . $
Entropy production checks admissibility. Weak conservation leaves the heat convention open.

== 12.3#h(.45em)Statement for a general test function

Let $cal(V)(t)=[xi+D t,xi+4N+D t] times B_0$ for any fixed transverse rectangle $B_0$. Use any subinterval $[t_0,t_1] subset.eq [0,delta]$ and any globally $C^1$ function $psi(t,X,Y,Z)$. For each component $(U,bold(F),Q)$ of Section 11.4,
$ integral_0 U psi + integral_V (U partial_t psi+bold(F) dot nabla psi+Q psi)
  +sum_"shocks" integral_"face" a psi
  = integral_1 U psi+integral_"side" (bold(F)-U bold(v)_"wall") dot bold(n) psi . $
Here 0 and 1 denote end slices, $V$ the swept volume, and the last integral includes all six outer faces over time. The singular coefficient is zero in the first five components, $a_i^S+a_i^W$ for internal energy and $a_i^sigma$ for entropy. Integrating the smooth identities by parts on each moving layer and summing the traces proves the formula. Nonnegative tests vanishing on the outer and end faces give the distributional entropy inequality.


== 12.4#h(.45em)Vorticity crossing the same shock

On the inner layers the ordinary curl is $(0,-alpha tau R_b,s_i partial_u cal(A))$. Upstream, the last component vanishes. Downstream $R_c>R_u$, so every phase has strictly larger squared curl and both values are positive. These are limits from open sides as all space-time coordinates approach a point of the shock. The drag heat $H_i$ increases by a factor $p$ across it. No square of a distributional vortex sheet at a contact is taken.

#linebreak-section(13, [Mach numbers and the two measured channels])

== 13.1#h(.45em)Two independent speed specifications

The upstream sound speed is $a_s=sqrt(2/R_u)$. The incoming normal Mach number relative to the shock is $M_n=(1+c)/a_s=sqrt((3p+1)/4)$. For any prescribed $M_n>1$ choose $p=(4M_n^2-1)/3$ and a compatible band, for example $[p,p+1]$. Repeating $p$ across all tiles gives this incoming strength at every front.

At one time, choose an orientation $r$ and phase $i$. On those fronts the upstream velocities and thermodynamic factors are identical across the tiles. For any prescribed laboratory Mach number $M>=0$ take $D=r$, choose $B$ to cancel $s_i r cal(A)$, and choose $Z$ so the last velocity equals $M a_s$. This freedom includes a change of frame. At fixed $D$ the minimum over $B,Z$ of the largest squared Mach number among the phases is
$ frac(R_u,2) ((D-r)^2+cal(A)^2)>0, $
since the two outer phases have opposite offsets. Thus the three laboratory speeds cannot be set independently. The chosen time window shrinks as $ell$ tends to one.

== 13.2#h(.45em)A detector without an input front location

Use the regular curl $bold(omega)_i$. At each point form
$ R_*=-omega_(1Y)/(alpha tau), quad V_y=v_(0Y)-v_(1Y), quad Z_c=omega_(0Z)-omega_(1Z), quad w_*=2 V_y Z_c. $
Let $Q=max(0,R_*)$, $chi(s)=min(1,max(0,abs(s)-1/2))$ and
$ a(Q)=(sqrt(Q^2+32Q)-Q)/16, quad
 cal(H)=chi(w_*) Q(a(Q),1-a(Q)). $
The detector output is the integral of $cal(H)$ in $X$ over the entire train, at fixed time and transverse position. Interfaces can be ignored in this integral.

#lead([Proposition 6.])[The output is exactly $4lambda(t)(x,y)$ at every admissible time and every transverse location.]

#proof[Outside the compressed regions $w_*=0$. Inside them $R_*=R_c$ and
$ abs(w_*)=partial_u (cal(A)^2)=frac(4(p+1),p+3) dot frac(1,s_*+mu/(p-1))>2, $
since the denominator of the last factor is at most $1+delta$ and $delta<(p-1)/(p+3)$. Thus $chi=1$ precisely where needed. Substitution gives $a(R_c)=(p-1)/(p+3)$ and $2V R_c=4lambda(p-1)$. Integrating the two halves and summing the tiles gives the result.]

The selector uses the spatial variation of slip as well as its magnitude. Observing the common shear alone would also count layers with no shock heat.


== 13.3#h(.45em)Local perturbations

Given pointwise input errors $e_R,e_w$ in $R_*,w_*$, the output error in the 1-norm is at most
$ e_R+e min(1,max(0,e_w-1/2)), quad e=4(1+h). $
Indeed both entries of $Q(a(Q),1-a(Q))$ are nondecreasing with sum $Q$, using $Q(1-a(Q))=8 a(Q)^2$. The selector changes by at most the displayed clipped ramp, since $w_*=0$ or $abs(w_*)>2$. Use the true amplitude $Q<=e$ in this second difference. The buffer has $(Q,w_*)=(e,0)$, attaining the second term when $R_*$ is exact. For raw errors $e_omega,e_V,e_Z$ use
$ e_R=e_omega/abs(alpha tau), quad e_w=2(abs(hat(V)_y)e_Z+abs(hat(Z)_c)e_V+e_V e_Z) $
with hats denoting the measured values.

#linebreak-section(14, [From fields to the data and energy identities])

== 14.1#h(.45em)Integrating over a measurement window

Use a positive measure $nu$ on a space of observations $Omega$. Each observation has a time $t in [0,delta]$ and transverse coordinates. Every sample still uses the whole train in $X$. Assume $lambda(t)$ is integrable and $W=integral_Omega lambda(t) dif nu>0$. This includes weighted discrete samples. The noiseless pair at each sample is $h_0=4lambda(t)(x,y)$ by Proposition 6.

For budgets $epsilon,eta>=0$, suppose an integrable measured pair $h_1$ and the final readings satisfy
$ integral_Omega norm(h_1-h_0)_1 dif nu<=epsilon, quad
 norm((A,C)-integral_Omega h_1 dif nu)_1<=eta . $
There exists such an $h_1$ exactly when the condition of Section 2 holds with $E=epsilon+eta$. Necessity is the triangle inequality. For sufficiency take $Delta=(A,C)-4W(x,y)$ and, when $E>0$, add $lambda(t)epsilon Delta/(W E)$ to $h_0$. At $E=0$ take $h_1=h_0$.

Consequently a single positive exposure and total error budget suffice in this data model. Any exposure can be realized by scaling a point mass, so the interval model permits every scale in the band. At fixed sampling mass the largest $W$ requires $t=delta$ almost everywhere. The radius can tie for other schedules, for instance at zero noise. Integrating Section 13.3 in $X$ and then over $Omega$ gives a sufficient $epsilon$ under integrability and almost-everywhere calibration of the raw measurements. This last conversion can lose sharpness.

== 14.2#h(.45em)The physical energy change

Take a fixed unit transverse rectangle in the weak balance, with test $psi=f=1+t$. The derivative of this weight cancels the net flux through the $Z$ faces because $partial_Z v_(i Z)=tau$ and $e_i$ is independent of $Z$. The $Y$ faces cancel and the outer normal flux relative to the ends vanishes. The weighted stock equals the stock on a rectangle expanded in $Z$ by $f$.

On each half tile $integral_0^2 P_b dif u=2+(p-1)V=2+(p+3)lambda$. After summing phases and both halves the stock is $8(2+(p+3)lambda)+4f Lambda$. The increment summed over tiles is $G$ from Section 2. Each shock contributes $sum_i f a_i^S=2q(p)$ per unit time, giving $S=4T x$.

Inside $H$ the bulk drag heat summed over phases is $4P_b tau^2$ and outside it is $12tau^2$. The weighted rate on a full tile is
$ 8tau(4+2t+(p+3)lambda) . $
Integration and summation yield $F=32N(T+delta log(1+T))+4T(1-kappa)d$. Thus the direct integral of bulk compression and $a_i^W$ equals $G-S-F$, by the weak internal energy identity. In particular the observation and the thermal partition were derived from the same field.


== 14.3#h(.45em)An initial average that hides the pressure ratios

At $t=0$ direct integration on one half gives
$ integral_0^2 R_b cal(A)^2 dif u
  =m A_p+4Delta theta dot (p-1)(Psi(1)-Psi(s_*))+1=m A_0+1 . $
Here we integrated the core logarithm in $mu$, and the final 1 comes from the exterior. Also $integral_0^2 R_b v^2 dif u=m-2(p-1)delta+1/3$. Adding half this last expression to the integral of $P_b$ cancels $p$. The shear variance uses $integral_0^H R_b mu^2 dif u=m^3/3$. Consequently the initial phase averages of mass, momentum and total energy contain no record of the individual pressures or their sum.

#linebreak-section(15, [A moving cell that loses the slip])

== 15.1#h(.45em)Initial data and evolution

One moving cell covers all tiles. Its width in $Y$ is one, and the $Z$ faces lie at $f(zeta plus.minus 1/2)$. Initialize by conservative averaging. The two halves cancel odd velocity offsets. With $rho_*=(m+1)/2$, the phase densities at time zero are $j_i rho_*$ and the common velocity is $(D,B,zeta)$. Section 14.3 gives temperatures $Theta_i=u+(s_i^2-1/2)v$ with
$ v_0=(m A_0+1)/(2(m+1)), quad
 u_0=frac(2+4delta+m/2+1/6+alpha^2 m^3/6,m+1)+v_0/2+1/24 . $
The last term comes from the initial variance along $Z$. Evaluating the drag law on the average gives zero drag heat despite strictly positive heat on each layer.

Use the same state on opposite $X,Y$ faces, with face velocities $D,B$. On the $Z$ faces add $plus.minus 1/2$ to the third velocity and use grid speeds $zeta plus.minus 1/2$. In this moving finite-volume system density becomes $j_i rho_* tau$, velocity stays common and the temperature satisfies
$ dot(Theta)_i=-tau Theta_i-f/(j_i rho_*) sum_j (Theta_i-Theta_j). $
The two terms describe pressure work and thermal exchange. Substitution in the mass, momentum and energy updates yields $dot(u)=-tau u$ and $dot(v)=-(tau+2f\/rho_*)v$, so
$ u=u_0 tau, quad v=v_0 tau exp(-(2t+t^2)/rho_*). $

== 15.2#h(.45em)Time stepping and a finite linear solve

Take any finite list of nonnegative steps summing to $T$. For a step $Delta$ ending at $t_+$ put $x=Delta tau(t_+)$ and $y=x+2Delta f(t_+)\/rho_*$. Backward Euler multiplies the two modes by $1/(1+x)$ and $1/(1+y)$. With $n$ Picard iterations the factors are $P_n (x),P_n (y)$, where $P_0=1$ and $P_(n+1) (s)=1-s P_n (s)$.

The implicit matrix after division by $1+x$ is the identity plus $Delta f(t_+)\/(1+x)$ times the thermal graph Laplacian divided rowwise by $j_i rho_*$. It is positive definite and self-adjoint in the mass inner product. Start from the weighted mean of the scaled right side. The residual lies in a two-dimensional subspace, and on the above profile in a single eigendirection. Exact conjugate gradients therefore need at most two steps, or one on the profile. This count applies to the temperature solve.

== 15.3#h(.45em)Signed errors

The energy increment is $16N rho_* u_0 (B_*-1)+4N T Lambda$, with $B_*$ equal to $tau(T)$, the product of implicit mean factors or the product of chosen mean factors for $G_"sd",G_"be",G_"calc"$. For these policies $B_*<=1$ and $cal(E) < -16N T$ when $T>0$. With one Picard iteration per step the mean factors telescope to $tau(T)$, so the temporal and iteration errors exactly cancel. The spatial error remains.


== 15.4#h(.45em)Using other updates

The observation theorem also accepts a known temperature update depending on current time, step length and current temperatures, with positive final temperatures. For a trial step from $U$ to $V$ write $r_i=V_i-U_i-Delta dot(Theta)_i (t_+,V)$, using the right side in Section 15.1. Starting from zero, update
$ e arrow.l frac(e+max_i abs(r_i),1+x), quad J arrow.l frac(J+4sum_i j_i rho_* r_i,1+x). $
The first bounds the maximum temperature error relative to the implicit sequence by the discrete maximum principle. The second gives the signed iteration contribution per tile exactly, since summing with mass weights cancels thermal exchange. For the actual update use $N J$ in the sixth entry. This comparison needs no resolved pressure vector.

#linebreak-section(16, [Two checked reports and independent tests])

== 16.1#h(.45em)What the estimator returns

In both examples take $[ell,h]=[2,4]$, $alpha=3/7$, every $L_i=5/12$, $T=1/112$ and one Picard iteration per step. Run A uses the known exposure and noisy data of Section 5.3 with $epsilon=19/490$ and $eta=0$. Its two steps have equal lengths. Run B uses the two pressures as a generating example from Section 7.1 at $g=13/11$, with zero error budgets and a single step. All compatible pressures are retained when taking extrema.

#tight[
#align(center,table(columns:(153pt,131pt,143pt),align:(left,center,center),
[Quantity],[A. Known exposure],[B. Interval exposure],
[Pressure ratios, count],[1],[2],
[Exposure],[$1/112$],[$[11/1456,1/112]$],
[Candidate records],[8],[12],
[Possible $d$],[$ {1} union [12/5,3] $],[$ {4} union [45/11,52/11] $],
[Minimum radius $R$],[$1/28$],[$1/77$],
[Rounding allowance $<$],[$4.62 times 10^(-32)$],[$1.01 times 10^(-31)$],
[Reported shock heat],[$13/490$],[$156/2695$],
[Computed change],[$-19771943/265776$],[$-19771943/132888$],
[Estimated $cal(E)$],[$-2480095/33222$],[$-27283418/182721$],
[Largest $abs(cal(E))$],[$4962563/66444$],[$27285791/182721$],
))
]
#caption([Table 2.])[The radius controls estimation error across compatible solutions. The bottom row measures the actual magnitude of the cell's numerical error at its worst compatible input. Candidate records can coincide. The counts are for the original row scan.]

The implementation compares quadratic surds by sign and rational tests. It rounds square roots and logarithms outwards for the reported bounds. In Table 2 only the allocation between drag and compression needs a rounding allowance. The two adjustments cancel in the sum. Lean checks the rational vectors, signed error sets, maximum magnitudes and radii. It encloses $log(113/112)$ by a series remainder with index 19. The code producing arbitrary reports remains outside the formal verification.

== 16.2#h(.45em)Checks beyond these examples

The Python regression contains 92,840 assertions, including 14,400 comparisons at fixed sum with known exposure, 15,580 with interval exposure and 1,528 six-entry tests. It checks 763 calibrations from 124 bands and distinguishes perturbations of $10^(-80)$ around $45/44$.

A separate integration test used 85-digit decimal arithmetic, 21 nonseparable quadratic tests and three cases. The largest of the 63 balance residuals, divided by one plus the sum of absolute contributions, was below $2.416 times 10^(-34)$ against a tolerance of $10^(-23)$. It also tested 96 Mach specifications and 1,440 sensor perturbations. The quadrature shares the local state and source functions with the flow checker. These residuals are numerical evidence, without a rigorous bound on quadrature error.

== 16.3#h(.45em)Checking the analytic extension independently

The script #mono[records/interaction/check_fit.py] compares the formulas in Section 8 with linear programming in $(d,x,r)$. It uses three synthetic vertical sections at $d=2,3,4$ with endpoint slopes in ${0,1/2,1}$, retaining the width bounds of Lemma 4. Each gap may be filled by linear interpolation. For $kappa in {1/3,3/4,1}$ the script enumerates vertices of the feasible polyhedra by rational arithmetic. All 360 connected cases and 1,080 cases with gaps agreed. These are tests of the geometry alone. Some slopes and values of $kappa$ go beyond the flow model.


#linebreak-section(17, [Relation to earlier results and limits of use])

== 17.1#h(.45em)Shock waves and three phases

Kevlahan [4] derives the vorticity jump for a curved, unsteady shock entering a two-dimensional nonuniform flow. The amplification in Section 12 uses planar fronts, a transported mass label and shear. Restricting the geometry allows a direct link from the curl of two phase velocities to energy. The subtraction of isentropic compression in Section 12.2 follows an established choice in shock thermalization [2,3]. A different convention for the mechanical work at a shock would require deriving the two-channel response again.

Saurel and Abgrall [5] evolve a volume fraction in a compressible two-phase Godunov formulation. Here three overlapping continua interact through drag and heat exchange, with no independent volume fractions. Each uses the same shifted gas law up to its pressure shift. The example includes slip, a change in regular vorticity at a moving shock and a weak balance in all three spatial coordinates. It omits elastic stress, phase change, oblique collisions, and the evolution of a localized vortex core. It makes no assertion of uniqueness of a multidimensional weak solution.

== 17.2#h(.45em)Information and approximation

Ern and Vohralík [6] separate sources of error for nonlinear diffusion using computable estimates and stopping tests. Our numerical terms compare three specified updates against an exact stock difference. Uncertainty in that difference comes entirely from the observation model. The result gives neither a general field norm estimate nor a convergence rate for mesh refinement.

Ettehad and Foucart [7] study optimal recovery from observations with bounded errors. Li, Lee and Bresler [8] study identifiability in bilinear inverse problems, including gain and phase calibration. Here the gain multiplies both channels. At zero noise the reading fixes a ray and the exposure interval selects a segment. A gap in its intersection with the attainable pressures causes the jump. Independent gains would change the set of possible directions. Likewise, local pressure intervals as in KASUMI working paper 01 give different information. In the present case, drag heat also varies with the unknown sum.

== 17.3#h(.45em)Why the constant four thirds is familiar

In the plane of $(d,x)$ use the norm
$ norm((d,x))_* = max(abs(d),abs(x),abs(kappa d-x)). $
Bohnenblust's diameter bound [10] gives an enclosing radius at most two thirds of the diameter in any normed plane. Its center may be anywhere in the plane. Here the diameter is $w$ by Lemma 4. Multiplying by $4T$ gives the familiar bound $(4R)/3$ for such centers.

The additional issue is whether a center can come from the observations. For any plane center $(d,x)$ of radius $r$, the inequalities in Section 8 force $d in [b-r,a+r]$ and $c_+-2r<=kappa d<=c_-+2r$. Therefore even without a feasibility constraint, $r$ is bounded below by the second formula in Theorem 4. When $cal(D)$ is an interval that formula is achieved by a compatible flow. This argument needs no convexity of the attainable pairs. When $cal(D)$ has a gap, the plane bound can fail for compatible reports, as Figure 1 shows.

This comparison concerns a chosen set of earlier results. We draw no conclusion about priority.

== 17.4#h(.45em)A caution near the threshold

Even a small error budget can matter just below $g_*$. For the endpoint data of Section 7 with $g_*>1$, choose $1<=g<g_*$ and $E=(A+C)(g_* / g-1)$. At the smallest allowed exposure, the pressures giving $d_*$ predict $(g_* / g)(A,C)$. They now fit, as does the original pair. Thus $R>=2T(d_*-d_0)$ while the zero-noise radius is zero. The budgets tend to zero as $g$ approaches the threshold. This proves a lack of uniform robustness over $g<g_*$, by direct calculation.

#linebreak-section(18, [Proof record and references])

== 18.1#h(.45em)Which assertions are machine checked?

#slot[Flow and observations.][The Lean development constructs the three-component velocity field, checks its balance laws against general tests and proves the detector and integral identities. It verifies the moving-cell updates for specified policies. In #mono[InteractionResult] the declarations #mono[three_phase_result], #mono[policy_result] and #mono[field_certificate] combine these facts with estimation.]

#slot[Recovery.][The proofs cover the prior, the two finite scans and attainment of the balanced radius. The declaration #mono[unknown_exposure] in #mono[InteractionBlindResult] treats the case of uncertain exposure. The root #mono[InteractionEvidence] checks the calibration classification, the special jump and the two reports in Table 2. A separate claim index gives full declaration names.]

#slot[Boundary of the check.][The shorter final step in Section 5.2, the illustrative arithmetic in Section 6.4, the compatible-report results in Sections 8 and 9 and the further comparisons in Section 17 are presented as analytic arguments. The Lean files specify mathematics and verify selected numerical outputs. The implementation, including the general conversion from input strings to rational data, is outside that proof. Boldo and coauthors [9] give an example of a different scope of verification extending to a C program and roundoff for the one-dimensional wave equation.]

#slot[Correspondence of units.][Lean stores a channel pair scaled by $4lambda(t_*)$ at a reference instant $t_*$. Its inverse response is $lambda(t_*)\/W$. Dividing out the former factor gives the pair $(x,y)$ and the scale $1/(4W)$ used here. For the threshold example $t_*=0$ and $W_*=delta$, so the upper inverse response equals $g$.]

#slot[Reproduction.][In the research directory run #mono[python3 verify.py interaction] for the proof closure. The files #mono[roots.txt] and #mono[claims.tsv] in #mono[records/interaction] identify the import root and the theorem names. To reproduce Table 2, run #mono[examples/interaction/cascade_interaction.py] with Python 3 and the option #mono("--example") or #mono("--blind-example").]

== 18.2#h(.45em)References

#tight[
#set text(size:10.1pt)
#set par(leading:4.8pt,spacing:6pt)
#ref(1)[M. Bianchi, A. Cornaro and A. Torriero (2013). Majorization under constraints and bounds on the second Zagreb index. _Mathematical Inequalities & Applications_ 16, 329–347. #link("https://doi.org/10.7153/mia-16-25")[doi:10.7153/mia-16-25].]
#ref(2)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). Cosmological shock waves and their role in the large scale structure of the universe. _The Astrophysical Journal_ 593, 599–610. #link("https://doi.org/10.1086/376723")[doi:10.1086/376723]. #link("https://arxiv.org/pdf/astro-ph/0305164")[Preprint, Eq. (3)].]
#ref(3)[K. Schaal and V. Springel (2015). Shock finding on a moving-mesh: I. Shock statistics in non-radiative cosmological simulations. _Monthly Notices of the Royal Astronomical Society_ 446, 3992–4007. #link("https://doi.org/10.1093/mnras/stu2386")[doi:10.1093/mnras/stu2386]. #link("https://arxiv.org/pdf/1407.4117")[Preprint, §2.4].]
#ref(4)[N. K.-R. Kevlahan (1997). The vorticity jump across a shock in a non-uniform flow. _Journal of Fluid Mechanics_ 341, 371–384. #link("https://doi.org/10.1017/S0022112097005752")[doi:10.1017/S0022112097005752].]
#ref(5)[R. Saurel and R. Abgrall (1999). A multiphase Godunov method for compressible multifluid and multiphase flows. _Journal of Computational Physics_ 150, 425–467. #link("https://doi.org/10.1006/jcph.1999.6187")[doi:10.1006/jcph.1999.6187].]
#ref(6)[A. Ern and M. Vohralík (2013). Adaptive inexact Newton methods with a posteriori stopping criteria for nonlinear diffusion PDEs. _SIAM Journal on Scientific Computing_ 35, A1761–A1791. #link("https://doi.org/10.1137/120896918")[doi:10.1137/120896918].]
#ref(7)[M. Ettehad and S. Foucart (2020). Instances of computational optimal recovery: dealing with observation errors. #link("https://arxiv.org/abs/2004.00192")[arXiv:2004.00192].]
#ref(8)[Y. Li, K. Lee and Y. Bresler (2015). A unified framework for identifiability analysis in bilinear inverse problems with applications to subspace and sparsity models. #link("https://arxiv.org/abs/1501.06120")[arXiv:1501.06120].]
#ref(9)[S. Boldo, F. Clément, J.-C. Filliâtre, M. Mayero, G. Melquiond and P. Weis (2012). Wave equation numerical resolution: a comprehensive mechanized proof of a C program. #link("https://arxiv.org/abs/1112.1795")[arXiv:1112.1795v3].]
#ref(10)[#h(2pt)F. Bohnenblust (1938). Convex regions and projections in Minkowski spaces. _Annals of Mathematics_ 39, 301–308. #link("https://doi.org/10.2307/1968786")[doi:10.2307/1968786].]
]
