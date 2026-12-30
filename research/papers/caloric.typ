#import "style.typ": *
#show: paper.with(
  id: "WP 26",
  title: "Sharp sensor limits for shock heating",
  short: "Caloric tables and optimal recovery",
  date: "30 December 2026",
)
#set text(size:11.55pt)
#set par(leading:6.25pt,spacing:8pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4.8pt),..body))
#let mk(n,body)=lead([Theorem #n.],body)
#let sec(n,body)=linebreak-section(n,body)
#let cite(n,anchor)=link(anchor,[\[#n\]])
#let bib(n,url,body)=block(above:8pt,below:8pt,width:100%,
  grid(columns:(26pt,1fr),[#head("[" + str(n) + "]")], [#link(url,body)]))
#label[Abstract] \
How much heat can an unknown material produce across a known compressive jump? We optimize over smooth caloric laws with positive pressure and temperature and strict Hessian bounds. At a missing reference state we derive exact error guarantees for temperature, a threshold bit and noisy pairs of pressure and temperature. For one jump, only nonzero multiples of $5T-4P$ retain the accuracy of both channels among scalar linear instruments. With convex uncertainty of dimension $k$, at most $4+k$ table sites preserve the optimal error and a common affine estimator. We give sharp examples, exact arithmetic certificates and a Lean verification.

= 1#h(.65em)A thermometer with one bit

Consider the two rows in Section 5. The objective is the specific energy above isentropic compression to the downstream volume. The extra instrument reports whether the temperature at that reference state satisfies $T ≤ h$. Its two possible outputs each receive a heat estimate. With the best estimates for each $h$, the worst absolute error is as follows.

#{
  set text(size:9.7pt)
  let X(h)=45pt+114pt*h
  let Y(y)=135pt-(y - 8.7)*68pt
  let best=(30-calc.sqrt(658))/4
  let risk(h)=if h<=best {327/32 - h - h*h/4} else {327/32-calc.pow(calc.max(0,11/4-h),2)/2}
  box(width:100%,height:170pt)[
    #place(top+left,head[Worst absolute error])
    #for v in (9,9.5,10,327/32){
      place(top+left,line(start:(X(0),Y(v)),end:(X(3.4),Y(v)),stroke:.45pt+rule))
      if v!=327/32{place(top+left,dx:14pt,dy:Y(v)-5pt,text(fill:grey,str(v)))}
    }
    #for h in (0,0.5,1,1.5,2,2.5,3){
      place(top+left,line(start:(X(h),Y(327/32)),end:(X(h),132pt),stroke:.4pt+rule))
      place(top+left,dx:X(h)-5pt,dy:136pt,text(fill:grey,str(h)))
    }
    #for (a,b,c) in ((0,best,teal),(best,11/4,rust),(11/4,3.4,rust)){
      for i in range(85) {
        let u=a+(b - a)*i/85
        let v=a+(b - a)*(i+1)/85
        place(top+left,line(start:(X(u),Y(risk(u))),end:(X(v),Y(risk(v))),stroke:1.65pt+c))
      }
    }
    #place(top+left,dx:X(best)-3pt,dy:Y(risk(best))-3pt,circle(radius:3pt,fill:ink))
    #place(top+left,dx:211pt,dy:118pt,text(fill:ink,weight:"bold")[Minimum near $h=1.087$])
    #place(top+left,dx:326pt,dy:6pt,text(fill:rust,weight:"bold")[No gain beyond 2.75])
    #place(top+left,dx:177pt,dy:153pt,text(fill:grey)[Temperature threshold $h$])
  ]
}
#caption[Figure 1.][The branch with higher risk changes at the unique optimum. The right plateau reaches the error with no instrument. A report of high temperature can be informative even there. The low branch already permits the entire heat interval.]

#tbl((1.3fr,1.5fr,1.3fr),
  [Instrument], [Best worst error], [Optimal setting],
  [No extra reading], [$327/32 = 10.21875$], [Constant estimate],
  [One comparison], [About $8.83617$], [$h=(30-sqrt(658))/4$],
  [Exact temperature], [$179/24 approx 7.45833$], [Affine in $T$],
  [Exact pair], [$49/8=6.125$], [Affine in $5T-4P$],
)
#mini[All numbers use a fixed dimensionless calibration. These are suprema over compatible laws. They have no sampling probabilities. Sections 5–7 derive the table.]

#lead[Which measurements matter?][Keeping a heat interval and keeping the best error after a new measurement are different tasks. With a curvature cap, six old sites can be indispensable for the interval. Exact pressure and temperature reduce the second task to four. Section 9 shows how a finite noise budget changes that count.]

#mini[These conclusions apply to an inverse problem for one thermodynamic potential. They neither select a shock nor assert existence of a general three-dimensional flow.]

#sec(2)[What the shock records determine]

Use dimensionless coordinates $x=(tau,s)$ for specific volume and entropy, and $U(x)$ for specific internal energy. We fix the units before imposing a Euclidean norm. Write $P=-partial_tau U$, $T=partial_s U$. A table supplies $(tau_i,s_i,U_i,P_i,T_i)$ at distinct sites $x_i$, with $tau_i,P_i,T_i>0$. For two distinguished rows $L,R$ assume
$ d=tau_L-tau_R>0, quad s_R>s_L, quad P_R>P_L, quad
   U_R-U_L=(P_L+P_R)d/2 . $
In the shock frame take $m=sqrt((P_R-P_L)/d)$, $v_i=m tau_i$ for the two normal velocities. Then $P_i+m v_i$ and $U_i+P_i tau_i+v_i^2/2$ agree across the jump. The latter equality follows by substituting the two expressions for $m^2$ and $U_R-U_L$.

== A reference state that the jump skips

Let $z=(tau_R,s_L)$ and $u=U(z)$. Split the specific energy increase into
$ W=u-U_L, quad Q=U_R-u, quad W+Q=U_R-U_L . $
Here $W$ is reversible work at entropy $s_L$, and $Q$ is the excess at the final volume. Both are positive by the derivative signs. The corresponding heat flux is $m Q$. This convention appears in shock thermometry #cite(1,<r1>) and, for ideal gases, in simulations of cosmic shocks #cite(2,<r2>). It differs in units from the entropy flux jump $m(s_R-s_L)$. We infer no spatial heating profile inside the front.

#{
  set text(size:9.5pt)
  box(width:100%,height:110pt)[
    #place(top+left,line(start:(36pt,90pt),end:(223pt,90pt),stroke:.6pt+rule))
    #place(top+left,line(start:(36pt,90pt),end:(36pt,4pt),stroke:.6pt+rule))
    #place(top+left,dx:0pt,dy:4pt,mini[Entropy])
    #place(top+left,dx:94pt,dy:96pt,mini[Specific volume])
    #place(top+left,line(start:(198pt,72pt),end:(67pt,17pt),stroke:1.2pt+ink))
    #place(top+left,line(start:(198pt,72pt),end:(67pt,72pt),stroke:1.4pt+teal))
    #place(top+left,line(start:(67pt,72pt),end:(67pt,17pt),stroke:1.4pt+rust))
    #for (x,y,c) in ((198,72,ink),(67,17,ink),(67,72,teal)){
      place(top+left,dx:(x - 3)*1pt,dy:(y - 3)*1pt,circle(radius:3pt,fill:c))
    }
    #place(top+left,dx:205pt,dy:67pt,head[$L$])
    #place(top+left,dx:50pt,dy:10pt,head[$R$])
    #place(top+left,dx:52pt,dy:68pt,head[$z$])
    #place(top+left,dx:121pt,dy:75pt,head[$W$])
    #place(top+left,dx:53pt,dy:41pt,text(fill:rust,[$Q$]))
    #place(top+left,dx:115pt,dy:24pt,[$W+Q$])
    #place(top+left,dx:249pt,dy:17pt,block(width:188pt)[#head[Figure 2.] The diagonal links the two shock traces. The horizontal and vertical legs describe a comparison path. The diagonal gives no information about intermediate states.])
  ]
}

#lead[Data contract.][The listed rows are exact. A missing $z$ is a thermodynamic query. Measuring $P$ or $T$ there would require a separate calibration or reversible path. A sensor on the downstream state alone measures at $(tau_R,s_R)$ instead.]

== Two material classes

We require $C^infinity$ smoothness and $P,T>0$ with a positive definite Hessian. The uncapped class requires these properties on $tau>0$. The capped class requires them on the whole plane, including an auxiliary extension to $tau≤0$, with
$ 0 prec D^2 U prec I/t , quad t>0. $
All inequalities are pointwise and strict. A positive uniform lower bound is unnecessary. Changing the relative units of $tau$ and $s$ changes this cap. Optional floors $P>p$, $T>q$ with $p,q≥0$ apply at $z$ alone.

#slot[Worst error.][For an instrument $Y$, minimize $sup abs(Q-g(Y))$ over all functions $g$, taking the supremum over admissible laws and allowed instrument errors. The interval of possible $Q$ can be open. Approaching its ends suffices for a sharp lower bound. When $z$ is already a table site, the value $u$ is fixed and any strict floors must still be checked.]

#sec(3)[From material laws to three variables]

Write $g_i=(-P_i,T_i)$ and $g=(-P,T)$. In this section the symbol $t=0$ denotes the uncapped calculation. Check every ordered pair of distinct rows for
$ U_j > U_i+g_i dot (x_j-x_i) + t/2 norm(g_j-g_i)^2 . $

#mk(1)[Suppose a finite nonempty table passes this test and $z$ is missing. For the chosen class the possible triples $(u,P,T)$ are exactly those satisfying $P>p, T>q$ and, at every row,
$ L_i (g) := U_i+g_i dot (z-x_i) + t/2 norm(g-g_i)^2 < u, $
$ u < H_i (g) := U_i+g dot (z-x_i) - t/2 norm(g-g_i)^2 . $
If a law for the old table is specified, the new one may agree with it on a neighborhood of each old site.]

#proof[Strict convexity gives the tangent test. With a cap, subtract the tangent at $x_i$ and take a descent step of length $t$ times the gradient at $x_j$. The function stays nonnegative, and Taylor's inequality is strict for a nonzero step. This gives the pair test. Apply it to both orders involving $z$.

For sufficiency adjoin the triple as another local law, initially a quadratic with a small positive definite Hessian. The compact extension criterion used here preserves local laws on neighborhoods. It requires the local derivative conditions and the pair test for every pair. For $t>0$ the transformation
$ (x,U,g) mapsto (x-t g, U-t norm(g)^2/2, g) $
turns the gaps into strict tangent gaps. Its local coordinate derivative $I-t D^2 U$ is positive definite. The uncapped extension joins the transformed local laws with gradients in the open convex cone $g_1<0<g_2$. For the resulting potential $G$, minimize $G(y)+norm(x-y)^2/(2t)$ over $y$. The unique minimizer solves $x=y+t nabla G(y)$. For $x$ in an original patch this minimizer is the transformed point, and the envelope recovers the original value. The gradient is unchanged at corresponding points. Every Hessian eigenvalue $lambda>0$ becomes $lambda/(1+t lambda)$, which restores the strict cap. Section 16 lists the supporting Lean results. The non-strict squared gap is classical #cite(3,<r3>)#cite(4,<r4>).]

== Why local curvature checks can fail

With $x=tau-1$ take the polynomial
$ 5-2x+2s+x^2/6+x^3/18+9x s/20+(2-x)s^2/6 . $
On $(0.99,2.01) times (-1/32,1/32)$ it satisfies the local capped conditions with $t=1$, and the gradient has Lipschitz constant at most $124/125$. Any differentiable convex extension agreeing on $[1,2] times [-1/40,1/40]$ needs gradient constant at least $265/256$ even on $tau>0$. Indeed at $y=(2,-1/40)$ use $v=(-128/265,-352/795)$. The supporting plane from $(1,-1/40)$ at $y+v$ exceeds the one from $y$ by $(265/512)norm(v)^2$. The usual Taylor bound forces the loss. This quantifies an extension obstruction of the kind studied by Drori #cite(5,<r5>).

#slot[Local check.][The Hessian has diagonal $(a,1-a)$ and off-diagonal $b$ where $a=tau/3$, $b=9/20-s/3$. The rectangle gives $a(1-a)-b^2>1/125$. Both eigenvalues lie between zero and one, and their sum is one. Checking the smaller eigenvalue via the determinant bounds the larger by $124/125$. Integrating along line segments gives the gradient bound.]

#sec(4)[Keeping the entire heat interval]

Fix $z$ and a compact set $S$ of observed sites in $tau>0$ disjoint from $z$. Keep the germ of a reference law at each selected site, i.e. require equality on some neighborhood of that site. The reference belongs to the chosen class. In this section $p=q=0$.

#mk(2)[At most four sites in the uncapped class, or six with a cap, preserve the entire set of possible $u$. Both counts are sharp even with the shock endpoints retained for free.]

#proof[The empty set is immediate. Without a cap one tangent attains the largest lower bound by compactness. The upper tests eliminate $P,T$ by averaging at most three sites, with weights $w_i≥0$ of sum one and
$ sum w_i tau_i ≤ tau_R, quad sum w_i s_i ≥ s_L, quad u < sum w_i U_i . $
The first two inequalities define the averages to test. Sufficiency follows by separation of the two slope coordinates. If any such averages exist, compactness gives a least cost and the three sites realizing it. With a cap, each site imposes a convex set in the slope plane at a proposed $u$. At each excluded endpoint the full intersection is empty. The compact version of the planar Helly argument yields at most three sites there. Retaining both triples excludes both endpoints. Convexity keeps the projection an interval. For infinite $S$ argue by contradiction. If every triple works, its positive witness still works nearby. A finite subcover of $S^3$ gives a common positive slack and a compact rectangle of positive $(P,T)$ containing witnesses for all triples. Apply finite Helly #cite(6,<r6>) to the convex sets with that slack inside this rectangle and use the finite intersection property. This supplies one witness for the whole family. The same reasoning justifies reducing the uncapped upper test to triples.]

== Four sites without a cap

#tbl((.7fr,.7fr,.7fr,.7fr,.7fr,.7fr,2fr),
  [Row],[$tau$],[$s$],[$U$],[$P$],[$T$],[After deleting this row],
  [$L$],[5],[0],[7],[4],[2],[Retained],
  [$R$],[2],[3],[43],[20],[10],[Retained],
  [$A$],[1],[$-1$],[38],[11],[1],[$(30.05,10.1,1.9)$],
  [$B$],[3],[0],[20],[9],[2],[$(30.05,9.8,1.9)$],
  [$C$],[2],[1],[32],[15],[5],[$(30.05,10.1,2.2)$],
  [$D$],[4],[2],[16],[9.3],[2.7],[$(29.1,10,2)$],
)
#caption[Table 1.][The last column gives feasible $(u,P,T)$ at $(2,0)$ after a single deletion. Row $D$ forces $u>29.2$ and equal weights on $A,B,C$ give $u<30$. At $(P,T)=(10,2)$ the full interval is feasible. Hence the specific heat excess ranges over $(13,13.8)$.]

== Six sites with $t=1$

Take $L=(24,0,232,10,2)$ and $R=(4,8,532,20,6)$. For each $(a,b)$ from $(6/5,0),(-3/5,1),(-3/5,-1)$, use two rows $J(a,b,a^2+b^2)$ and $J(-a,-b,1)$ where
$ J(a,b,h)=(4+2a,2b,500-40a+4b+(a^2+b^2)/2+h,20-a,2+b). $
Averaging the three lower and three upper tests separately forces $500<u<501$. Take $(20,2)$ for every interior $u$. For each deleted row use $(20+a/100,2-b/100)$ with the original pair. The first deletion permits $499.999$ and the second $501.001$, as direct substitution verifies.

#sec(5)[An exactly solvable calibration]

Take $t=1$ and the following two dimensionless rows. They satisfy the pair test of Section 3 and the jump relation with $m=sqrt(6)/4$. In particular $z=(1,0)$ and $Q=64-u$.
#tbl((.9fr,.7fr,.7fr,.7fr,.7fr,.7fr),
 [Trace],[$tau$],[$s$],[$U$],[$P$],[$T$],
 [Upstream],[17],[0],[0],[1],[1],
 [Downstream],[1],[9],[64],[7],[7],
)
#caption[Table 2.][These same rows are used throughout Sections 5–7. Both strict floors are zero except where a higher threshold is specified.]

Put $D_j=((P-j)^2+(T-j)^2)/2$. The exact feasibility test is
$ max(16+D_1,1+D_7)<u< min(16P-D_1,64-9T-D_7), quad P,T>0 . $
Comparison of the first lower and second upper bounds forces
$ (P-4)^2 < Delta(T) := 14-T-T^2, quad 0<T<T_c := (sqrt(57)-1)/2 . $
The full temperature projection equals this interval. The constructions below reach $(0,7/4]$ and $[3,T_c)$, and convexity fills the gap.

== Two curves control the useful thresholds

Set $A(T)=305/16+(T-11/4)^2$ and $B(T)=79/2-2T-T^2/2$. The lower tests with weights $(3/2+T)/6$ and $(9/2-T)/6$, and the second upper test, give
$ A(T)+(P+T-11/2)^2/2 < u < B(T)-(P-7)^2/2 . $
At $0<T≤7/4$ the projection in $u$ is exactly $(A(T),B(T))$. For the lower and upper endpoints, take respectively $P=11/2-T$ and $P=7$ in the closed inequalities. Every proper convex combination gives strict energy inequalities because the pressures differ. Section 3 realizes the resulting triple. The lower construction remains valid up to $11/4$.

#mk(3)[Without a new instrument, $Q in (49/2,719/16)$ exactly. If $0<h≤11/4$, the answers with $T≤h$ give $(49/2,64-A(h))$. For $0≤h≤7/4$, those with $T>h$ give $(64-B(h),719/16)$.]

#proof[The infimum of $A$ is $305/16$ at $T=11/4$. The supremum of $B$ is $79/2$ at the limiting temperature zero. The corresponding closed triples suffice by interpolation. For the low branch use the lower triple at $h$ and the upper one at zero. For the high branch use the upper one at $h$ and the lower one at $11/4$. The monotonicity of $B$ for $T≥0$ and of $A$ up to its minimum excludes all further values.]

#mini[For an open interval $(a,b)$ the sharp error at estimate $y$ is $(b-a)/2+abs(y-(a+b)/2)$. In particular the uninstrumented optimum is $1111/32$ with error $327/32$.]

== A hot indication can be decisive

For $3≤h<T_c$, imposing $T=h$ gives the same heat interval as imposing $T>h$, centered at $36+3h/2$ with radius $3 sqrt(Delta(h))$. Indeed $4±sqrt(Delta(h))$ bracket the pressure between 1 and 7. On this range $16+D_1$ increases and $64-9T-D_7$ decreases with $T$. Evaluating at $T=h$ and the respective outer pressures gives the two closed extremes, which pass the other rows. Interpolate and perturb the temperature slightly for the strict test. The width tends to zero as $6 sqrt(T_c-h)sqrt(T_c+h+1)$. At or beyond $T_c$ the strict high branch is impossible.

#sec(6)[Choosing and rounding a one-bit instrument]

A comparator returns the low branch at equality. Let $C(h)$ and $J(h)$ denote the two branch radii wherever the formulas of Theorem 3 apply.
$ C(h)=(79/2-A(h))/2, quad J(h)=(B(h)-305/16)/2 . $
The first increases up to $11/4$, the second decreases for $h≥0$. Their intersection in $(0,7/4)$ fixes the instrument and both estimates.

#mk(4)[The unique optimal comparator and its worst error are
$ h_*=(30-sqrt(658))/4, quad R_*=(19 sqrt(658)-346)/16 . $
The unique optimal outputs are $y_*=(49/2+64-A(h_*))/2$ for $T≤h_*$ and $z_*=(64-B(h_*)+719/16)/2$ otherwise.]

#proof[On $(0,7/4]$ use the larger radius. Solving the balance equation gives $h_*$ and substitution gives $R_*$. For $h≤0$ all observations are high. Above $7/4$ the high branch only shrinks, while the low branch grows to the full interval. Thus even outside the overlap, the best error for a fixed threshold is
$ R(h) = cases(
  J(max(h,0)) & h≤h_* ,
  C(min(h,11/4)) & h≥h_* .
) $
At equality of the radii either output moving away from its midpoint worsens the bound. This proves uniqueness among real settings. As $658$ is nonsquare, rational settings never attain the optimum. Rational thresholds approaching it with their rational branch midpoints attain every strictly larger tolerance.]

== The exact choice on a decimal grid

#tbl((1fr,1.1fr,1.1fr,1.1fr,1.1fr),
 [Threshold],[Low center],[High center],[$C(h)$],[$J(h)$],
 [1.086],[33.334302],[36.099599],[8.834302],[8.837901],
 [*1.087*],[33.3359655],[36.10114225],[8.8359655],[8.83635775],
 [1.088],[33.337628],[36.102686],[8.837628],[8.834814],
)
#caption[Table 3.][Exact branch midpoints and radii. Rounding only the threshold would allow an error smaller than the best guarantee with rounded outputs too.]

#lead[Corollary.][Restrict the threshold and outputs to thousandths. The only optimal choice is $(1.087,33.336,36.101)$ and the exact error is $17673/2000=8.8365$.]

#proof[At the middle threshold each output has a unique closest grid point. The larger cost including rounding is $8.83635775+0.00014225$. Moving either output to its second closest grid point makes that branch exceed $8.8365$. The two adjacent thresholds already fail with unrestricted outputs. Monotonicity excludes every more distant grid threshold. The guaranteed error is itself a real number. Rounding it upward to thousandths would give $8.837$.]

#slot[Calibration sensitivity.][Even with real outputs, threshold error matters to first order. On the left of $h_*$ inside $(0,7/4)$, the excess is $(h_*-h)(1+(h_*+h)/4)$. On the right it is $(h-h_*)(11/4-(h_*+h)/2)$. These follow by subtraction from $J$ and $C$. This one-shot design concerns an unobserved energy. Threshold design for state estimation has a different objective #cite(7,<r7>).]

#sec(7)[What exact instruments still miss]

The interval for a fixed temperature narrows away from its widest section. For the same two rows let $c(T)=563/18+19T/6$ and $d=T-7/6$.

#mk(5)[The best worst error from temperature is $179/24$, attained by $c$. Every optimal decoder $f$ satisfies $f(7/6)=1259/36$ and is differentiable there with derivative $19/6$, even if no regularity is assumed.]

#proof[Rearranging the two curves of Section 5 gives
$ c(T)-179/24+d^2/2 < Q < c(T)+179/24-d^2 . $
This proves the upper bound. For $0<T≤7/4$ the interval is exact. At $7/6$ its half-width proves the lower bound. On this whole segment every optimal decoder must have
$ -d^2 ≤ f(T)-c(T) ≤ d^2/2 . $
Division by $d≠0$ and passage to the limit give the derivative. The affine optimum is unique. The nonlinear rules $c(T)+a d^2$ are optimal precisely for $-1≤a≤1/2$.]

== A scalar linear instrument as informative as two

#mk(6)[With both readings, the optimal error is $49/8$ and the unique affine heat estimate is
$ G(P,T)=(85-4P+5T)/2 . $
A single exact $a P+b T$ with any decoder attains this error if and only if $(a,b)$ is a nonzero multiple of $(-4,5)$.]

#proof[At $r_0=(5,1/2)$ the two lower bounds of Section 5 equal $193/8$. The unique smaller upper bound is the second, $291/8$. Their gap gives the lower bound $49/8$. The weighted lower function with weights $(2/3,1/3)$ and the second upper function have the same gradient $(2,-5/2)$ at $r_0$. Their tangent planes enclose every feasible energy and have midpoint $64-G(P,T)$. This proves the upper bound globally.

Any optimal heat decoder must equal $135/4$ at $r_0$. Locally it is bounded below by $64-(64-9T-D_7)-49/8$, because the same upper energy row stays active and the feasible interval stays nonempty. This smooth lower bound touches the decoder at $r_0$. Every existing directional derivative along $(u,v)$ is therefore $-2u+5v/2$. In each direction with $a u+b v=0$ a scalar decoder is constant along the line, so its derivative exists and vanishes. This forces the claimed direction. Conversely scale the observation to evaluate $G$.]

#mini[Neither conclusion asks a physical temperature sensor to measure pressure automatically. The optimal linear combination specifies which combination a calibrated measurement would need to supply. The coefficients are specific to Table 2.]

#lead[Before and after sensing.][For a realized $(P,T)=(4,1)$ the admissible energies satisfy $23.5<u<32.5$. The sharp heat interval is $(31.5,40.5)$, giving midpoint 36 and radius 4.5. The fixed affine rule returns 37 with conditional error 5.5. Its optimality is for the worst report across the experiment. Computing the midpoint separately for each report also attains the global guarantee and can improve individual cases.]

#sec(8)[Noisy pairs and the number of essential sites]

Return to an arbitrary finite nonempty table and a hidden $z$. Assume $t>0$, $p,q≥0$, and existence of an admissible material satisfying both floors and the table. Write $r=(P,T)$ and let $V$ be the open convex set of feasible $(u,r)$ in Theorem 1. A report gives $r+e$ for unknown $e$ in a nonempty convex set $N subset.eq RR^2$. Let
$ A=V+({0} times N), quad
  R(N)=1/2 sup {d : (d,0) in A-A} . $
Thus $2R(N)$ is the largest limiting energy separation at a common report. It is finite because one row already bounds $u$ from both sides when $t>0$. It is positive by openness.

#mk(7)[An affine function of the report attains the best worst absolute error $R(N)$ for estimating $u$ or $Q$. If $N=L(E)$ for a linear map $L$ on a $k$-dimensional real space $Y$ and nonempty convex $E subset.eq Y$, at most $4+k$ sites preserve this radius and a common optimal affine rule. When $R(N)< R(L(Y))$, at most $3+k$ suffice.]

== The affine rule

#proof[Two energies sharing a report force an error of at least half their separation. The open convex difference set $A-A$ excludes $(2R(N),0)$. Separate this point by a linear functional. Its coefficient on energy is positive since zero belongs to the open set. Normalize this coefficient to one. The functional then has oscillation at most $2R(N)$ on $A$. Center its range and solve for energy to obtain an affine rule. Subtract this rule from $U_R$ for the heat estimate. This recovers the affine principle #cite(8,<r8>) with added error coordinates #cite(9,<r9>).]

== A common certificate for all reports

#proof[Fix $d=2R(N)$. Use unknowns $(u,r,w) in RR times RR^2 times Y$. For each site impose its two rows and the floors on both
$ (u,r) quad "and" quad (u+d,r+L w) . $
Include one extra convex constraint $w in E-E$. A point in the intersection would represent two admissible observations at a shared report. The intersection is empty by openness at the supremum. By Helly, at most $4+k$ constraints witness this fact. If unrestricted error in $L(Y)$ increases the radius strictly, dropping the extra constraint permits the tested separation by convexity. Thus the witness must include the extra constraint. The remaining sites still exclude $d$. Their radius cannot exceed the old one and removing rows cannot decrease it. The optimum for the reduced table therefore also works for the full table.]

#mini[Here $z$ and the heat offset $U_R$ are fixed. If the endpoint rows are needed to define the shock, keep both as well. They only tighten the subtable, preserving its conclusion. The assertion concerns a chosen subtable, with repeats allowed in the Lean indexing.]

#tbl((2fr,.5fr,.9fr,1.35fr),
 [Report model],[$k$],[Sites],[If strictly informative],
 [Exact pair],[0],[4],[Not applicable],
 [One uncertain direction],[1],[5],[4],
 [Arbitrary planar convex error],[2],[6],[5],
)
#caption[Table 4.][The final column compares $L(E)$ with $L(Y)$, so the comparison itself depends on the uncertainty directions. For an exact pair, $L(E)=L(Y)={0}$.]

#sec(9)[Sharp examples with the shock retained]

All examples have $t=1$ and zero floors. The following rows define a jump with five auxiliary sites. To form the six-site experiment append $F=(5.5,0,50.5,13,10)$.
#tbl((.65fr,.65fr,.65fr,.65fr,.65fr,.65fr,1.55fr),
 [Site],[$tau$],[$s$],[$U$],[$P$],[$T$],[After deletion],
 [$L$],[110],[0],[$-250$],[1],[10],[Retained],
 [$R$],[10],[20],[300],[10],[20],[Retained],
 [$A$],[16],[0],[$-51$],[8],[10],[$(10.2,10)$],
 [$B$],[7],[$-3$],[4],[11],[9],[$(9.9,10.3)$],
 [$C$],[7],[3],[64],[11],[11],[$(9.9,9.7)$],
 [$D$],[11.5],[$-4.5$],[$-54$],[9],[7],[$(9.8,9.8)$],
 [$E$],[11.5],[4.5],[36],[9],[13],[$(9.8,10.2)$],
)
#caption[Table 5.][The query is $(10,0)$. The last column gives one pressure and temperature pair for the six-site deletion test described below.]

== Nonlinear dependence on pressure accuracy

For the five-site case assume $abs(e_P)≤a$, $abs(e_T)≤b$, $a,b≥0$. Put $h=min(a,1/4)$, $k=1/2-2h$ and let $P'$ denote the reported pressure.

#mk(8)[The sharp radius is $1+h/2-h^2$, achieved by $300-h^2-k(P'-10)$ for every $b$. The radius is 1 for pressure alone observed exactly. It saturates at $17/16$.]

#proof[Set $x=P-10$. Combining the lower rows from $A,B,C$ and the upper pair from $D,E$ gives $-1+k x < u < 1+2h^2+k x$. Thus the error is at most $1+h^2+k h$, also when $k=0$. For the reverse inequality, at $T=10$ and $0≤x≤1/2$ substitution yields
$ -1+2x+x^2/2 < u < 1+x/2-x^2/2 . $
Use the lower end at $x=0$ and the upper end at $x=2h$. Pressure errors $h,-h$ make the reports identical. Taking limits proves the bound.]

== Why the sites cannot be dropped

With $a=1/50$ and $b=1/4$ the radius is $631/625$. Deleting any auxiliary row permits a common report with energy gap $2.02$, forcing at least $1.01$. The same gap holds when pressure alone is exact. Use the energy pairs below. For $A,B,C$ use the listed pairs at low energy and the same pressure at $T=10$ at high energy. For $D,E$ retain $(10,10)$ on the low side and use $(10,9.8)$ or $(10,10.2)$ respectively on the high side.

With $F$ included, $-1<u<1$ is sharp, attained throughout at $P=T=10$. For $a=b=1/4$ removing any of the six sites permits a $2.02$ gap. For rows $A,B,C$ use $u=-1.12$ at the listed pair and $0.90$ at $(10,10)$. For $D,E,F$ use $-0.90$ at $(10,10)$ and $1.12$ at the listed pair or $(10.5,10)$ for $F$. The midpoint of each pair can be shared.

#slot[Four with exact readings.][For an independent example take $L=(49,0,-113,1,9)$, $R=(10,9,121,11,16)$ and add
$ (5,0,54.5,11,10), quad (15,0,-45.5,9,10), quad
(10,-5,-40,10,6), quad (10,5,60,10,14) . $
The first pair of lower rows and last pair of upper rows force width at most 2. Equality holds at $(10,10)$. Dropping the four rows in turn gives width $9/4$ at $(9.5,10)$, $(10.5,10)$, $(10,9.5)$ or $(10,10.5)$ respectively. Thus all four are necessary for radius 1.]

#sec(10)[Certifying feasibility and conditional error]

For a finite consistent capped table and a hidden query, set $r=(P,T)$ and use the functions of Theorem 1 evaluated at $g=(-P,T)$. Define a signed width
$ w(r)=min_j H_j - max_i L_i, quad
   W_* = max_(P≥p,T≥q) w(r) . $
This quantity concerns the worst error after an exact pair is supplied. The interval in Section 4 allows the pressures and temperatures at its two ends to differ.

#mk(9)[A law satisfying the strict floors exists exactly when $W_*>0$. In that case the optimal worst error for the pair is $W_* /2$. With rational input, integer witnesses certify either sign decision and yield rational affine coefficients in the positive case.]

#proof[Each function $H_j-L_i$ has quadratic part $-t norm(r)^2$. Their minimum is strictly concave and tends to $-infinity$ at infinity. The closed maximum exists and is unique. Perturb a boundary maximizer toward strict floors if necessary. Positive width gives a realizable interior energy. Conversely any legal energy gives positive width. At each allowed pair the width is the length of the exact conditional interval. Its supremum is $W_*$ when positive, proving the formula by Theorem 7.

Take active constraints from $H_j-L_i-W_*≥0$ and the two floors. There is a positive combination of at most three of their $r$-gradients equal to zero, with a pair row present. Otherwise a separating direction would improve the minimum. Normalize the pair weights to sum to one. Nonnegative slacks and this weighted stationarity then bound every feasible width by $W_*$ by concavity. To check all pairs at a candidate, a single scan for the largest lower and smallest upper value suffices.

For a fixed active list, differences of pair equalities cancel the quadratic term. Together with tight axes and normalized stationarity the resulting equations for $r$ and weights are linear. The field argument in #mono[BlockingOver] and #mono[BlockingCertificate] recovers witnesses over the input field, then clears denominators for rational data. Write $lambda_(i j)$ for the normalized pair weights. The energy estimate
$ hat(u)(r)= sum_(i,j) lambda_(i j) (H_j+L_i)/2 $
is affine since the curvatures cancel within every midpoint. Each admissible energy lies between the two weighted bounds. Their difference is at most $W_*$ because adding the nonnegative weighted floor slacks gives a concave quadratic maximized at the certified point. Thus $U_R-hat(u)$ attains the heat guarantee.]

== Small certificates for incompatible floors

The strict system has three variables $(u,P,T)$. Group each site's two tests, leaving the two floors separate. Helly gives at most four constraints. A consistent table can fail only with some floor involved, so three sites suffice. When each floor separately permits a law, two sites suffice. Both counts are necessary in compressive examples.

#lead[Table 2 revisited.][The triples $(u,P,T)=(37,7.1,0.1)$ and $(23.5,4,3)$ witness $P>7$ and $T>2$ separately. Together the floors require $(P-4)^2>9$ and $Delta(T)<8$, contradicting Section 5. #mono[BlockingTwo] certifies that neither row alone can witness the failure.]

#mini[Three active pair or floor constraints in the dual could name six sites. The smaller site counts come from grouping by physical site before applying Helly. #mono[BlockingThree] gives a consistent compressive table where three additional sites are needed even with both endpoints retained.]

#sec(11)[Computational cost of the width certificate]

The estimates in this section count tests of table sites for the signed width problem. They specialize the sampling arguments of Clarkson #cite(10,<r10>) and the theory of violator spaces #cite(11,<r11>). They assume an exact solution of each small optimization problem.

== Deterministic exchanges

A witness for a four-site subproblem contains its optimal $r$, width and multipliers. If that solution fails the global test, one more site suffices to force a strict decrease. In fact the active lower and upper values must be attained within the current subproblem. Any failure is therefore exposed by comparing one new lower or upper bound against those values. Strict concavity makes the old maximizing $r$ unique.

Solve the enlarged problem on five sites and preserve its value on four. To see the support count even for nonpositive widths, attempt a strict gap equal to the closed maximum. The unknowns are one energy and $(P,T)$. A site requires $L_i<u$ and $u+W_*<H_i$. The system is infeasible, so Helly supplies at most four sites including any necessary floors in the count. A smaller set can be padded to four with distinct old sites.

#lead[Finite termination.][Start on four distinct sites of an $n$-site table. Every legal exchange strictly decreases the width. The same unordered set cannot recur before termination. The stopping index from zero is less than $binom(n,4)$. This bound counts exchanges. It allows repeated scans of the original table.]

== Random sampling with two stages

Put $a=floor(sqrt(n))$, $m=min(n,8a)$. Draw a uniform subset of $m$ sites and solve it together with a mandatory set. Count as violations those additional sites that lower its optimum. The mean count is bounded by $4(n-m)/(m+1)$ by counting deletions of essential sites in subsets of size $m+1$. Accept when the count is at most $a$. Acceptance has probability at least $1/2$. Each accepted, unfinished round adds a site from a fixed optimal four-site set. After at most five accepted draws a scan succeeds, on at most $4a+m$ sites.

For each inner problem on $s$ sites start at unit weights. Draw 63 samples independently with replacement, proportionally to the weights. Accept if violations carry at most $1/8$ of total weight. Acceptance again has probability at least $1/2$. After each accepted failure double all violating weights. Total weight grows by at most $9/8$, while its product on an optimal four-tuple at least doubles.

#mk(10)[For $n≥1$, setting $l=4a+m$, the expected row visits in this recurrence are at most
$ 10 (n+26(floor(log_2 l)+1)l) ≤ 37450 n . $
The inner factor follows from the product potential and the acceptance bound. The outer factor counts up to five accepted draws with retries.]

#mini[The estimate excludes small solves, bit complexity, random generation and data structures. The CAE examples in Section 14 certify endpoints separately and provide no wall-clock benchmark for this recurrence.]

#sec(12)[Degree eight from three rational rows]

We now ask for the unconditional endpoints of the admissible heat interval when floors are imposed, before observing an exact pair. They need not share a field of degree two even though the two temperatures, pressures and energies of the jump are rational.

#mk(11)[Let the finite, consistent capped table and $t>0$, $p,q≥0$ be rational. Assume a compressive jump and feasibility with the floors. The following are bounds on degrees over $QQ$. One experiment attains all eight entries.]
#tbl((2.2fr,1fr,1fr,1fr,1fr),
 [Quantity],[Lower],[Upper],[Midpoint],[Radius],
 [Specific excess $Q$],[2],[2],[4],[4],
 [Heat flux $m Q$],[4],[4],[8],[8],
)
#caption[Table 6.][The radius is the sharp worst absolute error for a constant estimate. All entries refer to minimal polynomial degrees. The generic algebraic degree of polynomial optimization #cite(12,<r12>) does not use the common curvature of these rows.]

#proof[An observed reference gives a singleton and is immediate. Otherwise the closure of the feasible triples is given by weak inequalities, by mixing with a strict triple. At either endpoint the supporting normal is generated by at most three active rows. At least one has nonzero energy coefficient. Write their slacks as
$ c_i + d_i u + a_i dot r - k_i norm(r)^2/2, quad k_i=t abs(d_i), quad r=(P,T). $
Choose a curved row and subtract multiples to cancel the quadratic term. The remaining equations are lines in $r$ with affine dependence on $u$. If their normals span the plane, intersect. If they span one direction, stationarity projects the center of the chosen row onto that line. In rank zero take the center. Thus $r$ depends affinely on $u$ over the rationals. Substitution gives a nonzero polynomial of degree at most two. Indeed a nonconstant path gives a nonzero quadratic coefficient, and a constant path leaves the energy coefficient. The two endpoints together require at most two quadratic extensions. Multiplication by the mass flux adds at most one more. This proves all upper bounds.]

== Simultaneous attainment

Append $(6,2,72/5,2,2)$ to Table 2 and require $T>3$. The active endpoint tests at $T=3$ have pressures $4+sqrt(2)$ and $9/2-sqrt(185)/10$, respectively. The exact open heat interval is
$ (81/2-3sqrt(2), quad 781/20+sqrt(185)/4), quad m=sqrt(6)/4 . $
The square classes of $2$, $185$ and $6$ are independent. The two specific endpoints involve one radical each, and their sum and difference involve both. Multiplying either sum or difference by $m$ gives eight distinct conjugates. Indeed the coefficient of $sqrt(6)$ is nonzero and the two further terms have independent signs once its sign is fixed. Each flux endpoint likewise has four conjugates. The Lean proof obtains the degrees by field extensions.

#mini[The floor matters. In the consistent hidden case with $p=q=0$ the same-side structure of active constraints gives rational endpoints for rational input, as proved in #mono[QuadraticFlat.rational_search].]

#slot[Exact degree test.][More generally, for real $a,b,c,z$ with $a,b^2,c^2,z^2 in QQ$, the expression $z(a+b+c)$ has degree eight precisely when $a≠0$ and all seven nonempty subproducts of $b,c,z$ are irrational. Otherwise the degree is at most four. This is the criterion #mono[DegreeTest.maximum_iff].]

#sec(13)[Adaptive records and signed balances]

== What can a finite history identify?

A single reference sample with a point mass is one kind of observation. For a common material law, many sites or spatial windows can depend on integrals of that same law. The next criterion uses equality of weighted measurement kernels, an idea familiar from linear inverse problems #cite(13,<r13>). It applies along each realized history.

Let $D$ be open in a finite-dimensional real Euclidean space. A baseline $f$ satisfies strict smooth Hessian bounds as in Section 2 and has gradient in a fixed open set on $D$. A competing law $g$ satisfies the same conditions on $D$ and agrees with the germs of $f$ on $S subset.eq D$. Take finitely many finite nonnegative Borel measures $M_i$. Write $v_i=integral_D (g-f) dif M_i$, requiring integrability of the differences. The record changes from $b$ to $b+v$. A deterministic policy queries linear combinations of the record, choosing each next row from previous answers and terminating on each path. At $b$ let its actual rows be $a_1,...,a_m$.

#mk(12)[The replies determine $w dot (b+v)$ at this history precisely when some coefficients $c_j$ satisfy
$ sum_i (w_i - sum_j c_j a_(j i)) M_i = 0 quad "on" quad D without overline(S) . $
If this fails, one positive error floor holds for every decoder of this history, including nonlinear decoders.]

#proof[Matching the replies is equivalent by induction to $a_j dot v=0$ for every baseline row. Agreement extends by continuity to the closure of $S$, proving sufficiency. For necessity, test the restricted measures against smooth compactly supported functions on the hidden open set. If the target vanished on the common kernel of the rows, it would factor through them. Smooth tests separate finite measures, giving the stated identity. Otherwise choose a test in this kernel moving the target. Compact support and strict derivative bounds permit sufficiently small multiples of either sign. The two records give identical replies and separated targets. The floor can depend on the baseline and policy.]

== A separate consequence for numerical errors

Let $u$ have interval endpoints $l,h$ from the caloric experiment. Independently allow a signed error triple $X=D_0+x$, $Y=y-x$, $Z=-y$ with $abs(x)≤r, abs(y)≤s$. For the objective $a W+b Q+alpha X+beta Y+gamma Z$ the sharp constant-estimate radius is
$ abs(a-b)(h-l)/2 + abs(alpha-beta) r + abs(beta-gamma) s . $
Substitute Section 2 and choose the three free scalars at, or approaching, their extreme values. The common midpoint uses $u=(l+h)/2$ and $x=y=0$. Equal weights on all three errors leave only $D_0$.

#mini[The last formula is sharp on this product set. The numerical bounds and fixed sum must be justified separately. A particular finite volume method may realize fewer triples. The history result does not assume that a common material law can vary independently at every shock.]

#sec(14)[An executable caloric table experiment]

The command #mono[thermo] accepts exact rows with the columns #mono[volume], #mono[entropy], #mono[energy], #mono[pressure] and #mono[temperature], in that order. It reports the range compatible with the table and strict floors. It uses dimensionless values without inferring units. A cap is optional. In the application, the maximum row count is 256 and decimals can be reported to 0 through 24 places. These limits concern the implementation.

#tbl((1.1fr,.9fr,.7fr,2.7fr),
 [Case],[$t$],[$q$],[Result for $Q$ or reason for exclusion],
 [Planes],[Off],[0],[$(13,13.8)$, Table 1],
 [Lens],[1],[0],[$(31,32)$, Section 4],
 [Sensor],[1],[3],[$(81/2-3sqrt(2),81/2+3sqrt(2))$],
 [Double],[1],[3],[The two different radicals in Section 12],
 [Known],[1],[0],[Singleton $32$, query row present],
 [Blocked],[1],[4],[$T<T_c<4$ in Table 2],
 [Touch],[Off],[$16/3$],[Strict bounds collide at $u=16$],
 [Conflict],[Off],[1],[Query row forces $T=1$],
)
#caption[Table 7.][Eight certificates included as Lean sources. The pressure floor is zero throughout. In the uncapped Touch case the upstream tangent gives $u>16$ while the reverse inequality at $R$ gives $u<64-9T<16$. This is an empty set, never a point estimate.]

== The smallest outward grid and the best grid estimate

Let the closure of the attainable heat set be $[a,b]$. At scale $e in NN$, $e>0$, put $l=floor(e a)$ and $h=ceil(e b)$. Then $[l/e,h/e]$ is the smallest enclosing grid interval. A grid estimate $i/e$ with grid error $j/e$ succeeds exactly when
$ h-j ≤ i ≤ l+j . $
Thus $j=ceil((h-l)/2)$ is the least error numerator, with one or two possible centers. This rounding theorem also handles singletons and heat flux. It differs from Section 6 where the comparator and both outputs are discretized and the risk can be off-grid.

#lead[Case Double.][With $e=10^12$, the smallest enclosing grid interval is
$ [36.257359312880,42.450367627184] . $ The unique grid estimate for minimum grid error is $39.353863470032$ with error $3.096504157152$. The exact real interval is open.]

#slot[Independent checks.][The six files include normalized rows, options, a certificate, reported bounds, the result and Lean source. The archive verifier checks the proposed witness without repeating the search. The Lean build proves statements about the constants in the emitted file. It does not establish the correctness of parsing, the accuracy of user inputs or the physical suitability of a curvature bound.]

#mini[The sensor example gives a useful decision rule. If the material belongs to the capped class, Table 2 is exact and an additional measurement guarantees $T>3$, then the excess is confined to a band of width $6sqrt(2)$. The same calibration with a reported strict floor of 4 must be investigated for incompatible assumptions or measurements. Simply clipping a negative interval width to zero would erase that evidence.]

#sec(15)[Relation to earlier work]

Caloric tables have long been interpolated with thermodynamic consistency and stability constraints #cite(14,<r14>). We ask what every such law in a specified smooth class allows at the missing state. Our proposed contributions are the sharp site counts for the two information tasks, the instrument classifications in one compressive experiment and the certificates attaining the arithmetic bounds.

The squared gap, affine recovery on convex sets, Helly bounds and sampling arguments all have antecedents. A direct route to similar conclusions might combine these tools. The endpoints and examples here concern an additional set of restrictions on gradients, curvature and shock rows. The references below are selective. A longer comparison with source locations and search limits accompanies the repository record. We make no claim of priority.

#slot[Comparison to make in replication.][A direct benchmark should impose the same signs, smoothness, cap and strict inequalities, and allow all material laws meeting them. A fitted interpolant could select one heat value in the interval. A lower bound here requires distinct admissible laws returning identical information. A comparison of computational work should also distinguish verification of a supplied certificate from the search for one.]

== References

#{
set text(size: 11.25pt)
set par(leading:6.4pt, spacing:6.4pt, justify:false)
[
#bib(1,"https://web.gps.caltech.edu/~asimow/TJA_LindhurstLabWebsite/ListPublications/Papers_pdf/Seismo_1059.pdf#page=2",[G. A. Lyzenga and T. J. Ahrens. Shock temperature measurements in Mg₂SiO₄ and SiO₂ at high pressures. _Geophysical Research Letters_ 7 (1980), p. 142, Eq. (1).]) <r1>
#bib(2,"https://arxiv.org/pdf/astro-ph/0305164#page=9",[D. Ryu, H. Kang, E. Hallman and T. W. Jones. Cosmological shock waves and their role in the large scale structure of the universe. Astro-ph/0305164 (2003), Eq. (3).]) <r2>
#bib(3,"https://arxiv.org/pdf/1502.05666#page=10",[A. B. Taylor, J. M. Hendrickx and F. Glineur. Smooth strongly convex interpolation and exact worst-case performance of first-order methods. ArXiv 1502.05666, Theorem 4.]) <r3>
#bib(4,"https://arxiv.org/pdf/1603.00241#page=3",[D. Azagra and C. Mudarra. An extension theorem for convex functions of class $C^(1,1)$ on Hilbert spaces. ArXiv 1603.00241, Theorems 1.3–1.4.]) <r4>
#bib(5,"https://arxiv.org/pdf/1812.02419#page=2",[Y. Drori. On the properties of convex functions over open sets. ArXiv 1812.02419, Section 2.]) <r5>
#bib(6,"https://academicweb.nd.edu/~andyp/teaching/2013SpringMath366/DanzerGruenbaumKlee.pdf#page=2",[L. Danzer, B. Grünbaum and V. Klee. Helly’s theorem and its relatives. _Convexity_, Proceedings of Symposia in Pure Mathematics 7 (1963), p. 102.]) <r6>
#bib(7,"https://arxiv.org/pdf/2311.00611#page=8",[M. Casini, A. Garulli and A. Vicino. Adaptive threshold selection for set membership state estimation with quantized measurements. ArXiv 2311.00611, Eq. (20) and Theorem 1.]) <r7>
#bib(8,"https://www.sciencedirect.com/science/article/pii/0885064X86900099",[A. G. Sukharev. On the existence of optimal affine methods for approximating linear functionals. _Journal of Complexity_ 2 (1986), 317–322.]) <r8>
#bib(9,"https://arxiv.org/pdf/2004.00192#page=10",[M. Ettehad and S. Foucart. Instances of computational optimal recovery. Dealing with observation errors. ArXiv 2004.00192, Theorem 4.]) <r9>
#bib(10,"https://kenclarkson.org/lp/p.pdf#page=9",[K. L. Clarkson. Las Vegas algorithms for linear and integer programming when the dimension is small. Author manuscript, Theorems 3.4–3.5.]) <r10>
#bib(11,"https://arxiv.org/pdf/cs/0606087#page=21",[B. Gärtner, J. Matoušek, L. Rüst and P. Škovroň. Violator spaces. Structure and algorithms. ArXiv cs/0606087, Theorem 27.]) <r11>
#bib(12,"https://arxiv.org/pdf/0802.1233#page=9",[J. Nie and K. Ranestad. Algebraic degree of polynomial optimization. ArXiv 0802.1233, Sections 3.2–3.3.]) <r12>
#bib(13,"https://doi.org/10.1111/j.1365-246x.1968.tb00216.x",[G. Backus and F. Gilbert. The resolving power of gross earth data. _Geophysical Journal of the Royal Astronomical Society_ 16 (1968), 169–205, Eqs. (3.5)–(3.7).]) <r13>
#bib(14,"https://arxiv.org/pdf/physics/0510195#page=3",[G. A. Dilts. Consistent thermodynamic derivative estimates for tabular equations of state. ArXiv physics/0510195, Eqs. (3)–(6).]) <r14>
]
}

#sec(16)[Verification and limits]

The accompanying Lean 4.19.0 development uses the mathlib revision pinned by the KASUMI repository. In the table below, module names omit #mono[Impact]. The correspondence file records 1,452 declaration anchors in 250 modules, including supporting lemmas. The audit replays all 400 modules in the import closure, with 3,122 named declarations and 5,521 theorems including generated ones. The permitted axiom set is #mono[propext], #mono[Quot.sound] and #mono[Classical.choice].

#tbl((.48fr,1.7fr,2.1fr),
 [Section],[Module],[Representative entry],
 [2–3],[EnvelopePulse, EnvelopeTight],[#mono[rankine_hugoniot, tight_criterion]],
 [3],[BlockingRisk, Hessian],[#mono[on_germs, hessian_counterexample]],
 [4],[EnvelopeFour, EnvelopeSix],[#mono[four, six]],
 [4],[Four, Six],[#mono[sharp_four, sharp_six]],
 [5],[ThermometryLevel],[#mono[small_heat]],
 [6],[ThermometryCurve, ThermometryGrid],[#mono[comparison_unique, grid_unique]],
 [7],[ThermometryRigidity, BlockingScalar],[#mono[exact_derivative, scalar_iff]],
 [8],[BlockingRobust, BlockingSummary],[#mono[heat_best, compressed]],
 [9],[BlockingRectangle, BlockingSix],[#mono[binding_sharp, sharp]],
 [10–11],[Blocking, BlockingLinear],[#mono[verdict, linear]],
 [12],[DegreeShock, DegreeShockExample],[#mono[upper, exact_degrees]],
 [13],[MeasureHistory, EnvelopeJoint],[#mono[history_iff, any_decoder, joint_risk]],
 [14],[ReceiptQuantize, CaseDouble],[#mono[grid_optimum, exactWindow]],
)
#caption[Table 8.][See #mono[records/caloric/claims.tsv] for full module and namespace names. Each mapped declaration corresponds to an explicit axiom check. The audit file also records the source fingerprint and kernel totals.]

== Reproduce the two checks

From #mono[research/] after the repository's Lean setup, then in the CAE project with its Python runtime, run the commands below. Select a new output directory for each run.
#block(fill:tint,inset:8pt,width:100%)[
  #raw("python3 -B verify.py caloric\ncd ../kasumi-cae\nmake setup\nPYTHONPATH=. build/runtime/bin/python -B tests/encode_thermo.py\nbuild/runtime/bin/python -B cae.py thermo --table examples/thermo-double.csv \\\n  --t 1 --temperature 3 --out build/double\nbuild/runtime/bin/python -B cae.py verify-thermo build/double", block:true)
]

#lead[Scope.][The derivation assumes a single smooth potential. We impose no Mach cutoff on the compressive algebra. Shock admissibility beyond the stated jump conditions, the generation of vorticity, phase changes, moving interfaces, solid deformation and convergence for a three-dimensional coupled evolution require additional equations and estimates.]

#mini[Working paper for review. AI assistance was used in research, formalization, implementation and writing. The Lean declarations specify the verified hypotheses.]
