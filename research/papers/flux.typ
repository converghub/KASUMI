#import "style.typ": *
#show: paper.with(
  id: "WP 27",
  title: "Shock heating from a normal velocity drop",
  short: "Sharp heat bounds and recovery of shock strength",
  date: "30 December 2026",
)
#set text(size:12pt)
#set par(leading:8.15pt,spacing:11pt)
#show math.equation: set text(size:11.7pt)
#show math.equation.where(block:true): set block(above:9pt,below:9pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5.2pt),..body))
#let bib(n,body)=block(above:8pt,below:8pt,width:100%,
  grid(columns:(27pt,1fr),[#head("[" + str(n) + "]")],[#body]))
#let cite(n,dest)=link(dest,[\[#n\]])
#let cmd(body)=block(fill:tint,inset:9pt,width:100%,mono(body))
#label[Abstract] \
How much irreversible heating can be inferred across a shock if the upstream pressure is missing? Fix a stiffened gas, its upstream density $rho$ and the normal velocity drop $u>0$. Measure heat as the internal energy flux in excess of isentropic compression to downstream density. With $B=frac((gamma+1) rho u^3,12)$, we prove that the exact heat range is $(B,3B)$ and its unique minimax estimate under absolute loss is $2B$. Each interior reading identifies a unique pressure pair. We give a sharp stability bound for a bounded Mach coordinate, nested rational enclosures and Lean proofs for both forward and inverse certificates.

= 1#h(.65em)What a missing pressure costs

Two shocks can agree on upstream density and velocity loss yet produce very different heat fluxes $q$. Take $gamma=7/5$ and $rho=u=1$ in consistent units. Then $B=0.2$. The possible fluxes fill the gap between $0.2$ and $0.6$, even with the entire material law fixed. At a known incident normal Mach number $N=2$, the same inputs give $q approx 0.378645$.

#{
  set text(size:9.7pt)
  let X(w)=23pt+411pt*w
  let Y(c)=150pt-63pt*(c - 1)
  let val(g,w)={
    let a=2/(g+1)
    let f=(1 - a)*(2 - a)/3
    let s=1+2*(1 - a)*w+3*f*w*w
    if w==0 {1} else {3 - (1 - w)*(calc.pow(1 - a*w,1 - g) - s)/(f*w*w*w)}
  }
  box(width:100%,height:183pt)[
    #place(top+left,head[Correction $C=q/B$])
    #for v in (1,1.5,2,2.5,3){
      place(top+left,dx:1pt,dy:Y(v)-4pt,text(fill:grey,str(v)))
      place(top+left,line(start:(X(0),Y(v)),end:(X(1),Y(v)),stroke:.5pt+rule))
    }
    #for (w,s) in ((0,[0]),(.25,[¼]),(.50,[½]),(.75,[¾]),(1,[1])){
      place(top+left,dx:X(w)-2.5pt,dy:154pt,text(fill:grey,s))
      place(top+left,line(start:(X(w),Y(3)),end:(X(w),Y(1)),stroke:.5pt+rule))
    }
    #for (x,g,c) in ((191,1.4,teal),(287,2,ink),(369,5,rust)){
      place(top+left,line(start:(x*1pt,4pt),end:(x*1pt+18pt,4pt),stroke:1.7pt+c))
      place(top+left,dx:x*1pt+24pt,text(fill:c,weight:"bold")[$gamma=$ #g])
      for i in range(160){
        let l=i/160
        let r=(i+1)/160
        place(top+left,line(start:(X(l),Y(val(g,l))),end:(X(r),Y(val(g,r))),stroke:1.5pt+c))
      }
    }
    #for (x,y) in ((0,1),(1,3)){
      place(top+left,dx:X(x)-2.8pt,dy:Y(y)-2.8pt,circle(radius:2.8pt,fill:white,stroke:1pt+ink))
    }
    #place(top+left,dx:X(.75)-3pt,dy:Y(val(1.4,.75))-3pt,circle(radius:3pt,fill:teal))
    #place(top+left,dx:346pt,dy:102pt,text(fill:teal,weight:"bold")[$N=2$])
    #place(top+left,dx:151pt,dy:169pt,text(fill:grey)[Shock strength $w=1-N^(-2)$])
  ]
}
#caption[Figure 1.][The open circles are limits. For a given material the curve rises strictly, so a heat reading between the limits locates one shock strength. Increasing the exponent raises the correction at fixed $N$. The dot marks the example above.]

#lead[Data and scope.][The flux follows the downstream convention of Ryu et al. #cite(1,<ryu>). A velocity jump and a sound speed can estimate Mach number #cite(2,<vazza>). We remove that sound speed from the data. The result covers all finite $N>1$ under a single material law and positive effective pressure. Section 4 treats a pressure floor.]

#slot[Reading the result.][With $N$ unknown the estimate $0.4$ guarantees absolute error at most $0.2$. A reading of $0.3$ places $N$ near $1.483$. Exactly $0.6$ is impossible. Section 8 shows how to verify these decisions.]

#mini[The measurements describe two traces at one point of an adiabatic, inviscid shock. The bounds do not include errors in locating the front, reconstructing these traces or modeling the material.]

#linebreak-section(2)[Which part of the energy jump is heat?]

Orient the normal from upstream to downstream. In the shock frame the two normal speeds are $V$ and $V/r$, where $r=rho_2/rho>1$ is the compression and $rho=rho_1>0$. Mass flux is $J=rho V$. The measured drop $u=V(1-1/r)$ is unchanged by a common velocity boost. Tangential velocity is continuous. A laboratory Mach number cannot replace $N$ below.

== Material and jump conditions

Use one stiffened gas #cite(3,<raj>) with exponent $gamma>1$, pressure shift $p_infinity>=0$, offset $e_0$ and heat capacity $c_v>0$. For density $eta$ and effective pressure $P=p+p_infinity>0$ we use
$ e=e_0+p_infinity/eta+P/((gamma-1)eta), quad
  c^2=gamma P/eta, quad s/c_v=log(P/eta^gamma)+"const". $
Use fixed reference units in the logarithm. The ideal gas has zero pressure shift. From here on, $p,P$ and $c$ denote upstream quantities. Write $d>0$ for the rise in either pressure. Mass, momentum and energy conservation give
$ d=J u, quad e_2-e_1=(p+d/2)(1/rho-1/(r rho)), quad
  K=rho V^2=gamma P+(gamma+1)d/2. $
Indeed insert $1-1/r=d/K$ into the energy jump and use the caloric law. Thus $N=V/c>1$. With $alpha=2/(gamma+1)$ and $w=1-N^(-2)$, both in $(0,1)$,
$ d/K=alpha w, quad r=1/(1-alpha w), quad u=alpha w V. $

== A reference state at the final density

Isentropically compress the incoming material to $r rho$. The effective pressure there is $P r^gamma$. The two energies at this density contain identical offset terms. Subtracting them yields
$ q=J(e_2-e(r rho,s_1))=V/(r(gamma-1)) (P+d-P r^gamma). $
This is power per area. Subtracting $q$ from $J(e_2-e_1)=(p+d/2)u$ leaves the signed reversible contribution. The reference state follows from the material law without a separate flow solution. A thermometer reading behind the shock alone does not give $q$.

#lead[Changing the experiment.][For an ideal gas, expanding the shocked material isentropically back to the original density #cite(4,<rafikov>) gives a different energy excess. Each of the two specific thermal energies at the final density acquires the factor $r^(1-gamma)$ on release. The resulting flux is $r^(1-gamma)q$. This distinction persists for finite shocks.]

#slot[Scale.][For $rho$ in kilograms per cubic metre and $u$ in metres per second, $rho u^3$ has units of watts per square metre. Dividing $q$ by $J$ gives joules per kilogram. A conversion to power per volume would require additional geometric information.]

#mini[In Lean, the state is a #mono[Fluid] and its pressure rise is a positive real. The flux above is #mono[Fluid.formula]. At zero rise the heat is zero, but division by the cubic baseline would be undefined.]

#linebreak-section(3)[A sharp cubic comparison]

Set $R=(gamma+1)/(gamma-1)$. At fixed upstream state the map $d mapsto r=K/(K-d)$ is strictly increasing from $(0,infinity)$ onto $(1,R)$. Solving for its inverse gives
$ d=(2 gamma P(r-1))/((gamma+1)-(gamma-1)r). $
Moreover $u=d/sqrt(rho K)$ increases strictly with $d$. The baseline has two useful forms,
$ B=(gamma+1)/12 rho u^3=((gamma+1)d^3)/(12 K sqrt(rho K)). $
The pressure expression contains the actual shock impedance. Replacing $K$ by its acoustic limit $gamma P$ changes the result away from weak shocks.

#lead[Theorem 1.][For each fixed upstream state, $C=q/B$ is a strictly increasing bijection of positive pressure rises onto $(1,3)$. Both constants are sharp for each individual material.]

#proof[Eliminate $P,d$ in Section 2 using $K$ and $r$. Write $q=frac(V K F(r),2r^2)$ and $D(r)=(r-1)^3/r$. Then
$ F(r)=((gamma+1)r-(gamma-1)-((gamma+1)-(gamma-1)r)r^gamma)/(gamma(gamma-1)),
 quad C=6/(gamma+1) frac(F(r),D(r)). $
Both functions and both first derivatives vanish at one. For $r>1$ we have $D',D''>0$ and
$ F''(r)=(gamma+1)(r-1)r^(gamma-2), quad
  frac(F''(r),D''(r))=(gamma+1)/2 r^(gamma-1)/(1+r^(-1)+r^(-2)). $
The curvature ratio increases strictly. The zero-endpoint rule for derivative ratios #cite(5,<pinelis>) applies twice. Indeed for $1<x<y$ the ratios of increments over $(1,x)$ and $(x,y)$ equal derivative ratios at two ordered interior points by Cauchy's mean value theorem. With positive denominator increments the combined ratio lies strictly between them. First apply this to the derivatives, then to $F,D$. Integrating the second derivative twice gives $frac(F(r),(r-1)^3) → (gamma+1)/6$ as $r$ decreases to one. Hence $C → 1$. At $r=R$ the coefficient of $r^gamma$ vanishes and direct substitution gives $C=3$. Continuity fills the open interval.]

== Connection with thermalization efficiency

For the conventional efficiency $delta=frac(2q,rho V^3)$, the gas formulas of Kang et al. #cite(6,<kang>) and Schaal and Springel #cite(7,<schaal>) give, with $tau=(P+d)/P$,
$ delta=frac(2(tau-r^gamma),gamma(gamma-1)N^2 r), quad
  C=(3 delta)/(delta_infinity w^3), quad delta_infinity=4/(gamma+1)^2. $
The weak cubic also follows from the ideal-gas entropy expansion #cite(8,<lindborg>). The additional question here is the strict ordering of $delta/w^3$. Growth of $delta$ alone would leave it undecided. In these variables Theorem 1 yields the sharp bounds
$ frac(delta_infinity,3)w^3 < delta < delta_infinity w^3. $

#slot[Pressure asymptotics.][The weak end has $q$ proportional to $d^3$ to leading order. At the strong end $K/d → (gamma+1)/2$, so that $q tilde.op frac(d^(3/2),sqrt(2(gamma+1)rho))$. These statements hold with the upstream pressure fixed.]

#linebreak-section(4)[The exact inverse at fixed velocity drop]

Now hold the complete material law, $rho$ and $u>0$ fixed. Let the upstream pressure vary over $P>0$. In this experiment $B$ stays constant as the normalized heat traverses its full range. Denote the correction at strength $w$ by $C_alpha (w)$.

#lead[Theorem 2.][Every $q in (B,3B)$ is realized by exactly one pair $(p,d)$. No other flux is possible. If only the fixed data are known, the supremum of the absolute error of any answer $z$ is $B+abs(z-2B)$. Thus the unique minimax answer is $2B$ and the sharp error is $B$.]

#proof[For each $0<w<1$ prescribe
$ V=u/(alpha w), quad d=(rho u^2)/(alpha w), quad
  P=(rho u^2(1-w))/(gamma alpha^2 w^2), quad p=P-p_infinity. $
These data satisfy Section 2 and have $r=1/(1-alpha w)$. Conversely these formulas are forced by the jumps. The correction in Section 3 depends only on $gamma,r$, and $r$ traverses $(1,R)$ exactly once. Hence a reading selects one $w$, and conversely. The larger of the two distances to $B$ and $3B$ is the stated supremum. Both endpoints can be approached arbitrarily closely.]

#slot[Weak shocks at fixed drop.][Here $w$ tending to zero sends both $P$ and $d$ to infinity while $d/P$ tends to zero. At the strong end $P$ tends to zero and $d$ tends to $rho u^2/alpha$. A bound on pressure can therefore materially change the inference.]

== A floor on upstream pressure

#lead[Theorem 3.][For $P>=h>0$, the exact heat set is $(B,B C_alpha (w_h)]$ where
$ y=(h gamma alpha^2)/(rho u^2), quad w_h=2/(1+sqrt(1+4y)). $
This includes $p>=0$ when $h=p_infinity>0$.]

#proof[The condition is $y w^2+w<=1$. The left side increases strictly for positive $w$ and equals one at $w_h in (0,1)$. Apply Theorem 2 and strict monotonicity.]

#tbl((1.5fr,1.25fr,1.35fr,1fr),
  [Effective pressure], [Heat set], [Best estimate], [Sharp error],
  [$P>0$], [$(1/4,3/4)$], [$1/2$], [$1/4$],
  [$P>=9/4$], [$(1/4,3/8]$], [$5/16$], [$1/16$],
)
#caption[Table 1.][At $gamma=2$, $rho=u=1$, one has $C=r$ by Section 5. The floor gives $w_h=1/2$. The maximum $3/8$ is attained at $d=3$. Midpoint and radius in the second row follow directly from the half-open interval. The unrestricted estimate would exceed every allowed flux.]

#{
  set text(size:9.6pt)
  let X(q)=115pt+312pt*(q - .25)/.5
  box(width:100%,height:78pt)[
    #for (q,s) in ((.25,[0.25]),(.3125,[0.3125]),(.375,[0.375]),(.5,[0.50]),(.625,[0.625]),(.75,[0.75])){
      place(top+left,dx:X(q)-10pt,dy:57pt,text(fill:grey,s))
      place(top+left,line(start:(X(q),4pt),end:(X(q),52pt),stroke:.5pt+rule))
    }
    #for (y,t,m,n,c,fc) in ((14pt,[$P>0$],.5,.75,teal,white),(41pt,[$P>=9/4$],.3125,.375,rust,rust)){
      place(top+left,dx:5pt,dy:y - 4pt,text(fill:c,t))
      place(top+left,line(start:(X(.25),y),end:(X(n),y),stroke:1.9pt+c))
      place(top+left,dx:X(.25)-3.3pt,dy:y - 3.3pt,circle(radius:3.3pt,fill:white,stroke:1.3pt+c))
      place(top+left,dx:X(n)-3.3pt,dy:y - 3.3pt,circle(radius:3.3pt,fill:fc,stroke:1.3pt+c))
      place(top+left,dx:X(m)-3.35pt,dy:y - 3.35pt,square(size:6.7pt,fill:ink))
    }
  ]
}
#caption[Figure 2.][Possible heat fluxes for Table 1 on a common scale. Squares mark the minimax answers. The filled circle marks the shock satisfying $P=9/4$.]

#mini[For a positive pressure shift the unrestricted interval permits negative physical pressure. Its use requires a material model that is valid over the pressure range under consideration.]

#linebreak-section(5)[Nested rational bounds at every strength]

A direct evaluation of Section 2 can lose accuracy for weak shocks. The pressure defect is third order in the relative pressure rise. To isolate the one real power, set
$ A=frac((1-alpha)(2-alpha),3), quad H(w)=(1-alpha w)^(1-gamma),
 quad T(w)=1+2(1-alpha)w+3A w^2. $
Substitution of $r=1/(1-alpha w)$ into Section 3 gives
$ C_alpha (w)=3-(1-w)frac(H(w)-T(w),A w^3). $
For $n>=0$ introduce positive coefficients and a finite sum, with $S_0=0$,
$ b_0=2, quad R_n=frac(2+(n+1)alpha,n+4), quad
  b_(n+1)=b_n R_n, quad S_n=sum_(k=0)^(n-1) b_k w^k. $
Approximate the remaining tail with a geometric series of ratio $t w$. For $0<=t<=1$ put
$ E_n (t)=3-(1-w)(S_n+frac(b_n w^n,1-t w)), quad t_+=max(alpha,R_n), quad t_-=min(alpha,R_n). $
Set $L_n=E_n (t_+)$ and $U_n=E_n (t_-)$. Since $R_n-alpha=(2-3alpha)/(n+4)$, the two choices of rate exchange roles at $gamma=2$.

#lead[Theorem 4.][For $0<alpha,w<1$, write $m=max(alpha,R_0)<1$. Then
$ L_n<=L_(n+1)<=C_alpha (w)<=U_(n+1)<=U_n, $
$ U_n-L_n <= b_n w^n <= min(6/(n+3),2(m w)^n). $
For $gamma=2$ both endpoints equal $r$ already at $n=0$.]

#proof[Set $cal(L)f=(1-alpha w)f'-2(1-alpha)f$. Then $cal(L)H=0$, and the derivative of $f/H$ has the sign of $cal(L)f$. For $f=T+A w^3 S_n$ the recurrence gives $cal(L)f=-(n+3)A b_n w^(n+2)$. Adding $frac(A b_n w^(n+3),1-t w)$ to $f$ changes its residual to
$ frac(A b_n w^(n+3),(1-t w)^2) ((n+4)(t-R_n)(1-t w)+t(t-alpha)w). $
The sign is nonnegative at $t_+$ and nonpositive at $t_-$. Both trials agree with $H$ at zero. The minus sign in $C_alpha$ reverses their order. Next, $R_(n+1)$ is a convex combination of $R_n$ and $alpha$. At fixed $t$,
$ E_(n+1)(t)-E_n (t)=frac((1-w)b_n w^(n+1)(t-R_n),1-t w). $
Since $E_n$ decreases in $t$, $L_n$ is nondecreasing and $U_n$ is nonincreasing in $n$. Each endpoint lies between $3-(1-w)S_n-b_n w^n$ and $3-(1-w)S_n$. Use $R_n<=m$ and $R_n<=(n+3)/(n+4)$ to bound $b_n$. For $alpha=2/3$ all ratios coincide, giving the stated identity.]

#slot[Relation to hypergeometric bounds.][The tail starting at index $n$ in the infinite series for $(H-T)/(A w^3)$, divided by $b_n w^n$, is the Gauss function with parameters $1,gamma+2+n$, denominator $4+n$ and argument $alpha w$. Its successive term ratios lie between $alpha w$ and $R_n w$. Karp #cite(9,<karp>) and Johansson #cite(10,<johansson>) give related bounds. The proof above works entirely with finite sums.]

#linebreak-section(6)[Sharp polynomial error and inverse stability]

Extend $C_alpha$ to the closed interval by $C_alpha (0)=1$ and $C_alpha (1)=3$. Only the interior corresponds to finite shocks with positive rise and effective pressure. Define
$ A_n=3-(1-w) S_n, quad
  P_n=A_n-b_n w^n=1+sum_(k=1)^n (b_(k-1)-b_k)w^k. $
The coefficients of positive powers are strictly positive because all $R_n$ lie in $(0,1)$.

#lead[Theorem 5.][For every integer $n>=0$ and $0<=w<=1$,
$ 0<=C_alpha (w)-P_n (w)<= b_n w^(n+1). $
The constant $b_n$ is the least possible for this polynomial. In particular $P_n$ converges uniformly in both the material and strength parameters.]

#proof[Section 5 gives $P_n<=C_alpha<=A_n$ in the interior. Now $A_(n+1)=P_n+b_n w^(n+1)$ yields the improved power. At zero $P_n=1$, and at one $P_n=3-b_n$. The latter endpoint forces the constant. Finally $b_n<=6/(n+3)$ independently of $alpha$.]

#lead[Theorem 6.][The largest lower bound on all secant slopes of $C_alpha$ is $kappa=1-alpha/2=gamma/(gamma+1)$, even if the endpoints are excluded. Thus for any two strengths $x,y$ in the closed interval,
$ abs(x-y)<=frac(gamma+1,gamma) abs(C_alpha (x)-C_alpha (y))<=2 abs(C_alpha (x)-C_alpha (y)). $]

#proof[Every $P_n$ of positive degree has linear coefficient $kappa$. Its higher terms increase on the unit interval. Pass the resulting slope inequality to the limit. The degree-one estimate gives $1+kappa w<=C_alpha (w)<=1+kappa w+(1+alpha/2)w^2$. The secant from $w/2$ to $w$ therefore has slope at most $kappa+2(1+alpha/2)w$. Let $w$ tend to zero.]

== What changes with the material?

#slot[Theorem 7.][At a fixed $0<w<1$ the correction increases strictly with $gamma$. More precisely, for $0<a<=b<1$,
$ frac((1-w)w(b-a),2)<=C_a (w)-C_b (w)<=6w(b-a). $]

#proof[As functions of $alpha$, the ratios have increments $(n+1)(b-a)/(n+4)$. Induction in the recurrence, using $b_n<=6/(n+3)$ and $R_n<=(n+3)/(n+4)$, bounds each coefficient increment between zero and $6(b-a)$. In the difference of the two $A_n$, keep only the linear term for the lower bound and sum a geometric series for the upper bound. Let $n$ tend to infinity and use the definition $alpha=2/(gamma+1)$.]

#slot[Conditioning.][For known $B$ a flux discrepancy $epsilon$ bounds the strength discrepancy by $epsilon/(B kappa)$ between compatible readings. This estimate need not be small when $u$ is small. Also $frac(dif N,dif w)=N^3/2$ and Section 4 gives $P$ proportional to $(1-w)/w^2$. Neither transformation is uniformly stable on the full interval.]

#linebreak-section(7)[How to check a reported interval]

For rational inputs $gamma,rho,u$, recompute $alpha,B$ and check their domains. The real theorems allow any compatible material with this exponent and density. The checker tests rational inequalities by integer arithmetic. It does not need floating-point values of $r^gamma$, a reference solution or a particular search procedure.

== Two endpoint tests for the inverse

First test $B<q<3B$ using exact fractions. In the absence of a Mach reading, a failure excludes the datum. Otherwise Section 4 supplies a unique strength $w_*$. For rational trial strengths $l,h$ in $(0,1)$, allow different orders $i,j$ at the two ends.

#lead[Theorem 8.][If $U_i (l)<=q/B<=L_j (h)$, then $l<=w_*<=h$. Positive Mach endpoints $N_L,N_U$ enclose the true $N$ whenever
$ 1-N_L^(-2)<=l, quad h<=1-N_U^(-2). $
Here $U_i (l)$ evaluates the upper correction at $l$ and $L_j (h)$ the lower correction at $h$.]

#proof[The two tests imply $C_alpha (l)<=C_alpha (w_*)<=C_alpha (h)$. Apply strict monotonicity first in $w$, then in positive $N$. The last comparison requires no square root.]

At order zero, solving $E_0 (t)=c$ for $c=q/B$ gives $w=(c-1)/(2-t(3-c))$. The two rates give an initial bracket. The software refines the two sides independently on an integer grid. Search accuracy and the error in truncating the series are separate. A proposed bracket is justified by its endpoint tests even if the search stops early.

== Integer replay of an endpoint

Write $alpha=a/b$, $w=x/y$ with positive integers. Start $(D,S,Z)=(1,0,2)$. At step $k$ put $m=b y(k+4)$ and $j=(2b+(k+1)a)x$, then update simultaneously,
$ (D,S,Z) mapsto (m D,m(S+Z),j Z). $
Induction gives $D>0$, $S=D S_n$ and $Z=D b_n w^n$ after $n$ steps. Clearing the remaining positive denominators writes $E_n (t)=3-F/G$ with integers $F,G$ and $G>0$. For a proposed rational $p/d$ with $d>0$, the sign of $(3G-F)d-G p$ is the sign of $E_n (t)-p/d$.

#slot[Fixed Mach.][The checker also verifies $w,r,d,P$ and both displayed intervals for $C,q$. An exact observation outside the unrounded bounds is excluded. A reading between unequal bounds remains undetermined. Equality of both bounds with the reading proves compatibility. When $gamma=2$ this exact case holds even at order zero.]

#tbl((1.5fr,1.3fr,1.4fr),
  [Reported reading], [Free Mach], [Fixed Mach],
  [Outside exact open range], [Excluded], [Excluded by model],
  [In range, outside $[B L_n,B U_n]$], [Compatible], [Excluded],
  [Inside $[B L_n,B U_n]$ and range], [Compatible], [Equality or unresolved],
)
#caption[Table 2.][A fixed Mach may exclude readings allowed at other strengths. The software uses the unrounded rational enclosure for its fixed-Mach test.]

#mini[The Lean declarations #mono[Free.certify] and #mono[Fixed.certify] turn successful checks into statements about real shocks for each compatible equation of state. The free report retains the minimax error from before any optional heat observation. Its rounded display can be wider than the exact open interval.]

#linebreak-section(8)[From a heat observation to a Mach interval]

Use $rho=u=1$ throughout this section. All numerical examples take $P>0$ with no further floor. For $gamma=7/5$ and $N=2$ we obtain $alpha=5/6$, $w=3/4$ and hence $r=8/3$, $d=8/5$, $P=16/35$. The two rational tails in Section 5 enclose the heat without evaluating a fractional power.

#tbl((.62fr,1.3fr,1.3fr,1.1fr),
  [Order $n$], [Lower heat], [Upper heat], [Width before rounding],
  [0], [0.333333333333], [0.386666666667], [$5.33 times 10^(-2)$],
  [4], [0.376176060267], [0.378958798364], [$2.78 times 10^(-3)$],
  [8], [0.378439204352], [0.378664752143], [$2.26 times 10^(-4)$],
  [16], [0.378642475024], [0.378644827849], [$2.35 times 10^(-6)$],
  [32], [0.378644680753], [0.378644681257], [$5.03 times 10^(-10)$],
  [64], [0.378644681236], [0.378644681237], [$5.38 times 10^(-17)$],
)
#caption[Table 3.][The interval is $[B L_n,B U_n]$ rounded outwards to twelve decimal places. Widths are approximate, to three significant digits. The audited #mono[CaseAir] proof checks the order-32 report at its original precision. Other rows illustrate the same recurrence.]

== Withholding the Mach number

Now suppose $q=3/10$ is measured instead. Thus $q/B=3/2$. At order zero the two rates are $17/24$ and $5/6$, giving the bracket $[8/15,2/3]$. With 32 terms the #mono[CaseInverse] certificate gives, after further outward rounding,
$ 0.5452441312413 <= w <= 0.5452441312414, $
$ 1.4828965123773 <= N <= 1.4828965123775. $
This is a different shock from the one in Table 3. Retaining the prescribed $N=2$ would exclude this measurement.

== Exact equality and apparent agreement

#slot[Exact.][At $gamma=2$ and $N=4$, the correction is $r=8/3$, giving $q=2/3$. The cubic cancellation at this exponent already appears as an integer identity in Stapleton #cite(11,<stapleton>). The rational reading $2/3$ passes. The decimal consisting of a zero, a decimal point and 36 sixes equals the displayed lower bound but lies strictly below $2/3$. The checker excludes it.]

#slot[Undetermined.][Take $gamma=3$, $N=2$ and the proposed reading $52/75$. The order-32 interval contains the reading and has positive width. The certificate checks inclusion only. Substitution in Section 2 gives the exact answer $52/75$ in this example, illustrating what a sound but incomplete test can leave undecided.]

#slot[Near the endpoint.][With no Mach input, $gamma=3$ gives the open heat set $(1/3,1)$. The upper endpoint is impossible. The reading $1-10^(-60)$ is possible, with Mach number about $1.291 times 10^30$. Its rounded upper strength can display as one. The rational witnesses in #box[#mono[CaseNearLimit]] remain strictly inside the unit interval.]

#mini[At the opposite extreme, #mono[CaseWeak] has $N=1+10^(-59)$ and $gamma=7/5$. Its displayed lower heat is $0.2$. The exact heat is strictly greater by Theorem 1. In both regimes the displayed bounds serve as enclosures, while decisions use the rational comparisons in Section 7.]

#linebreak-section(9)[Reproduction and limits of the guarantee]

Use the environments specified in the repository. From #mono[research/] run
#cmd[python3 -B verify.py flux #linebreak()
  python3 -B check_records.py]
The first command rebuilds and replays the Lean proofs. The second compares source fingerprints and recorded declarations across the project. The archived run reused 27 previously compiled local modules and replayed the full closure. Lean 4.19.0 with pinned mathlib reports 80 modules, 537 named results and 997 theorem declarations including generated ones. The audit and kernel counts agree. The reported axioms are #mono[propext], #mono[Quot.sound] and #mono[Classical.choice].

#tbl((.75fr,1.6fr,2.05fr),
  [Section], [Module suffixes], [Selected declarations],
  [2, 3], [Jump, Slope, Law], [#mono[velocity_cube, comparison, sharp]],
  [4], [Identify, Risk, Limited], [#mono[inverse, guarantee_iff, restricted]],
  [5], [Enclose, Nested, Remainder], [#mono[certified, nested, uniform_error]],
  [6], [Local, Modulus, Order], [#mono[best_taylor, sharp_slope, by_gamma]],
  [7], [Window, ForwardCheck, Export], [#mono[inverse_cover, Fixed.certify, Free.certify]],
  [8], [CaseAir, CaseInverse, Rejection], [#mono[verified, rounded_mutation]],
)
#caption[Table 4.][Add #mono[ImpactFlux] to each suffix in #mono[proofs/formal/]. The file #mono[records/flux/claims.tsv] maps 183 named declarations in 53 modules. Eleven saved cases include weak, strong and near-limit data. A further 13 altered records are proved to fail their corresponding checks.]

== Running the example

From #mono[kasumi-cae/] after #mono[make setup], choose an unused output directory.
#cmd[`py=build/runtime/bin/python` #linebreak()
  `$py -B cae.py flux --gamma 7/5 --rho 1 --drop 1 --mach 2 --terms 32 --out build/air` #linebreak()
  `$py -B cae.py verify-flux build/air` #linebreak()
  `PYTHONPATH=. $py -B tests/encode_flux.py`]
Replace `--mach 2` with `--heat 0.3` and choose a fresh directory to reproduce the inverse. Replay regenerates the input, result and proof files without invoking Lean. The last command compares the eleven generated proof files byte for byte with the audited examples. The input parser, software implementation and this text lie outside the kernel proofs.

#lead[Interpretation.][A discrepancy can reflect a wrong normal, poor trace reconstruction, a different thermodynamic path or numerical heating #cite(12,<meenakshi>). These tests alone cannot attribute its cause. No error bound for general three-dimensional gas, liquid and deformable-solid interaction follows. Free boundaries, vorticity, phase transfer and the separation of five heat sources require additional equations and error controls.]

#linebreak-section(10)[Related work and references]

The ideal-gas heat observable, its Mach dependence and both limiting constants follow from earlier gas dynamics. The derivative comparison and geometric tail bounds also have precedents. The proposed contribution is the fixed-drop realization and uniqueness result for every real $gamma>1$, together with its sharp stability estimates and a checkable route from rational input to pressure, heat and inverse claims. Priority remains open.

== Local heat and integrated heat

In KASUMI WP 24, §4, the sheared solution has sound speed $a(y)$ varying transversely, density $1/a(y)^2$ and drop $u=N a(y)(1-1/r)$ at constant $N$. Thus both $B$ and $q$ are proportional to $a(y)$ and their ratio is constant. More generally, wherever the integrals exist and $integral B>0$,
$ frac(integral q,integral B)=frac(integral B C_alpha (w),integral B). $
The ratio then measures a weighted average. The local inverse cannot, in general, identify a varying shock strength from that average alone.

== References
#[
  #set text(size:11.5pt)
  #set par(leading:6.5pt,spacing:8pt,justify:false)
  #bib(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/pdf/astro-ph/0305164v1#page=9")[Cosmological Shock Waves and Their Role in the Large-Scale Structure of the Universe]. ApJ 593, 599-610, Eq. (3).] <ryu>
  #bib(2)[F. Vazza, G. Brunetti and C. Gheller (2009). #link("https://arxiv.org/pdf/0808.0609v2#page=7")[Shock waves in Eulerian cosmological simulations: main properties and acceleration of cosmic rays]. MNRAS 395, 1333-1354, Eq. (7).] <vazza>
  #bib(3)[C. Anbu Serene Raj, S. Vishnu Prasad, G. Rajesh and A. Sameen (2024). #link("https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/pseudosteady-shock-refractions-over-an-airwater-interface/C104BE41658B1D7CB93CAB039E2812AB")[Pseudosteady shock refractions over an air-water interface]. JFM 998, A49, §2.2 and App. A.] <raj>
  #bib(4)[R. R. Rafikov (2016). #link("https://arxiv.org/pdf/1601.03009v1#page=2")[Protoplanetary Disk Heating and Evolution Driven by Spiral Density Waves]. ApJ 831, 122, Eqs. (5)-(9).] <rafikov>
  #bib(5)[I. Pinelis (2006). #link("https://pages.mtu.edu/~ipinelis/lhosp/borwein.pdf#page=3")[On l’Hospital-type rules for monotonicity]. J. Inequal. Pure Appl. Math. 7(2), Art. 40, §1.] <pinelis>
  #bib(6)[H. Kang, D. Ryu, R. Cen and J. P. Ostriker (2007). #link("https://arxiv.org/pdf/0704.1521v1#page=14")[Cosmological Shock Waves in the Large-Scale Structure of the Universe: Nongravitational Effects]. ApJ 669, 729-740, Eqs. (A13)-(A14).] <kang>
  #bib(7)[K. Schaal and V. Springel (2015). #link("https://arxiv.org/pdf/1407.4117v2#page=5")[Shock finding on a moving mesh - I. Shock statistics in non-radiative cosmological simulations]. MNRAS 446, 3992-4007, Eqs. (6)-(9).] <schaal>
  #bib(8)[E. Lindborg (2019). #link("https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/note-on-acoustic-turbulence/DEA95DC62A51818181F274EBE324DA09")[A note on acoustic turbulence]. J. Fluid Mech. 874, R2, Eqs. (2.11)-(2.14).] <lindborg>
  #bib(9)[D. B. Karp (2015). #link("https://arxiv.org/pdf/1409.3071v1#page=8")[Representations and inequalities for generalized hypergeometric functions]. J. Math. Sci. 207, 885-897, Theorem 7 and Corollary 2.] <karp>
  #bib(10)[F. Johansson (2019). #link("https://arxiv.org/pdf/1606.06977v2#page=7")[Computing hypergeometric functions rigorously]. ACM Trans. Math. Softw. 45, §4.1, Theorem 1.] <johansson>
  #bib(11)[D. Stapleton (2026). #link("https://github.com/drakestapleton/omega-principia/blob/165c3a385a16606b105ce454b177927302cb2622/proofs/FluidMechanicsRankineHugoniotLaw.lean#L569-L604")[FluidMechanicsRankineHugoniotLaw.lean], §3, identity for $gamma=2$. Pinned source in omega-principia, revision #mono[165c3a385a16].] <stapleton>
  #bib(12)[M. Meenakshi, R. Weinberger, C. Pfrommer and T. Berlok (2026). #link("https://arxiv.org/pdf/2603.26882v2#page=4")[Identifying heating processes in simulations with an entropy-based scheme: A single jet episode in a galaxy cluster]. A&A 715, A270, §2.4 and Appendix A.] <meenakshi>
]

#mini[The accompanying #mono[records/flux/prior-art.md] compares conventions, formulas and formal results. Its source register includes versions and locations. We inspected third-party Lean statements without rebuilding those libraries. AI assistance was used for the mathematics, formalization, software and writing.]
