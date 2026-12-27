#import "style.typ": *
#show: paper.with(
  id:"WP 06",
  title:"Tighter rational bounds for a six-term shock energy balance",
  short:"Certified energy bounds on nonuniform time grids",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
Separating spatial and temporal errors in a three-continuum shock model requires a certified value of an exponential. We reuse two coefficients of a rational enclosure while keeping its denominator and numerator degree limit. Using the largest time step gives a sharp upper bound on the ratio of new to original widths at each positive order. The ratio is below $1/103$ at all such orders and below $1/60948$ from order eight onward. One positive step is worst at fixed total time. The same sharp constants govern the excess of a six-component error bound over its pressure floor, even with one rational gauge of positive width. A finite selector retains the original order zero and never requires a higher order for the same tolerance. We prove these results in Lean and check 610 rational input lines independently.
]

#mini[Keywords #h(5pt) Shock heating · Rational enclosures · Verified computation · Optimal recovery]

= 1#h(.65em)When does a tighter calculation help?

A pressure measurement may leave the same total energy compatible with several allocations between shock heating and compression work. A second uncertainty arises in evaluating the spatially discretized evolution in continuous time. The same scalar enters the spatial error with a plus sign and the temporal error with a minus sign. It drops out of their sum. Reporting them separately requires controlling its error.

#lead([A decision at equality.])[
For two gauges covering $[2,4]$, a sum interval $[4,8]$ and one step of length $1/112$, ask for an additional error of at most $1/20391840$. A previous enclosure first succeeds at order three. The modified one succeeds at order one, exactly on the threshold.
]

#let ordergraph = {
  let fx(n) = 35pt + 33pt*n
  let fy(q) = 10pt + 5.1pt*q
  let pre(n) = calc.log(960)+n*calc.log(119)
  let post(n) = if n==0 {pre(n)} else {
    pre(n)+calc.log(119/(n*calc.pow(2,n+1)/calc.fact(n+2)))
  }
  set text(size:9pt)
  box(width:100%,height:157pt)[
    #for q in (0,5,10,15,20,25) {
      place(top+left, dx:0pt,dy:fy(q)-4pt, text(fill:grey,if q==0 {[$1$]} else {[$10^(-#q)$]}))
      place(top+left,line(start:(fx(0),fy(q)),end:(fx(8),fy(q)),stroke:.42pt+rule))
    }
    #for n in range(9) {
      place(top+left,dx:fx(n)-2.1pt,dy:143pt,text(fill:grey,str(n)))
    }
    #for (f,col) in ((pre,rust),(post,teal)) {
      let path = range(1,9).map(i=>curve.line((fx(i),fy(f(i)))))
      place(top+left,curve(curve.move((fx(0),fy(f(0)))), ..path,stroke:1.35pt+col))
      for i in range(9) {
        place(top+left,dx:fx(i)-2.3pt,dy:fy(f(i))-2.3pt,circle(radius:2.3pt,fill:col))
      }
    }
    #place(top+left,line(start:(fx(0),fy(post(1))),end:(fx(8),fy(post(1))),
      stroke:(paint:grey,thickness:.7pt,dash:"dashed")))
    #for (i,f,col) in ((1,post,teal),(3,pre,rust)) {
      place(top+left,dx:fx(i)-4.8pt,dy:fy(f(i))-4.8pt,circle(radius:4.8pt,stroke:.8pt+col))
    }
    #place(top+left,dx:320pt,dy:8pt,box(width:126pt)[
      #set par(justify:false,leading:4.2pt)
      #head[Energy half-width]\
      versus order $n$
      #v(3pt)
      #text(fill:rust,weight:"bold")[Original] #h(4pt) $h_n$\
      #head[Hybrid] #h(4pt) $hat(h)_n$
      #v(4pt)
      The dashed line marks the allowed half-width. Rings mark the first accepted orders.
    ])
  ]
}
#v(1pt)
#ordergraph
#caption([Figure 1.])[The pressure contribution to the worst error stays at $1/14$. Only the half-width decreases. Lines join values at integer orders on a logarithmic scale. Section 8 gives the exact fractions.]

We improve the certificate for one projected finite-volume calculation. A smaller interval at a fixed order need not mean a smaller final bound when both algorithms stop at their own first success. The result concerns accuracy and order. It gives no execution-time multiplier.

The coefficient estimate follows from a classical alternating expansion. Our focus is the effect of replacing the endpoints in an entire product, the worst admissible time grid, and the resulting stopping rule for six coupled quantities. We do not claim historical priority.

#linebreak-section(2,[From a pressure observation to six entries])

== 2.1#h(.45em)Physical assumptions

We use the pressure family of KASUMI WP 01 [1]. Each of $N>=1$ adjacent tiles contains two planar shocks with matching traces between tiles, before collisions. The three compressible continua have $gamma=2$, unit specific heat at constant volume, nonnegative pressure shifts and weights $1,2,1$. The solid is fluidized and isotropic. Heating at a shock is the transported excess internal energy over isentropic compression to the same density. The convention matters [2]. A tangential shear can carry vorticity. The reduction below concerns integrated contributions in this prescribed flow.

Let $p_i$ be the effective pressure ratio on tile $i$. Ordered intervals $[l_i,u_i] subset.eq [ell,v]$, $1<ell<=v$, constrain the ratios. Both endpoint lists must be nondecreasing under the same labelling. Let $[a,b] subset.eq [sum_i l_i,sum_i u_i]$, $a<=b$, be the effective interval for their sum. Our conditional set consists of all such vectors $p$. Define
$ G=sum_i p_i, quad S=sum_i f(p_i), quad f(p)=(p-1)^2/(p+3), quad W=G-S . $
The maximum-norm loss is the largest absolute error among the reported components, in common energy units. No probability law enters the guarantee.

== 2.2#h(.45em)The common history after projection

Take nonnegative physical step lengths $Delta t_i$ with total $T$ within the pressure window. Put
$ T<= (ell-1)/(16(3ell+1)), quad rho=(3v+4)/2, quad
x_i=(128 Delta t_i)/(17rho), quad s=sum_i x_i, quad m=max_i x_i . $
For an empty step list take $s=m=0$. The projection erases the individual pressure ratios from the numerical evolution. Write $U,B,F$ for the *total* energy increments under continuous semidiscrete evolution, backward Euler, and stopping at the first predictor at each step, respectively. Each trajectory advances from its own previous state. With $K=N/rho$,
$ U=K(1-e^(-2s)), quad B=K(1-product_i (1+x_i)^(-2)), quad
 F=K(1-product_i (1-x_i)^2). $

#lead([The comparison.])[
Let $lambda=4T$. The reported order of entries is compression, shock heat, drag heat, spatial error, temporal error and iteration error. Their exact values are
$ (C,Q,D,X,Y,J)=(lambda(W-N),lambda S,4lambda N, U-lambda(G+3N), B-U, F-B). $
Their sum is $F$. The last three terms carry their signs.
]

The signed sum $X+Y+J=F-lambda(G+3N)$ needs no approximation of $U$. Evaluating $X$ and $Y$ individually does. We retain $B,F$ exactly for rational inputs. Given an interval for $U$, the two entries share the same unknown inside it. Separate perturbations of the two entries would describe a different recovery problem.

#tight[#slot([Scope.])[The common projection is essential. Pressure-dependent fluxes, different constitutive laws, or a different numerical history require a new reduction. The formulas impose no upper limit on a laboratory translation. They do not certify arbitrary subsonic and supersonic solutions of the coupled field equations.]]

#linebreak-section(3,[Two coefficients determine a smaller interval])

== 3.1#h(.45em)The original family and the modification

For $n>=0$, let $c_0=1$, $c_1=c_2=0$ and
$ (j+3)c_(j+3)=(j+1)c_(j+1)+2c_j, quad
p_n (x)=sum_(j=0)^n c_j x^j, quad
r_n^u (x)=((1-x)p_n (x)+u x^(n+1))/(1+x). $
The coefficient sequence lies in $[0,1]$ by induction. Its generating function is $(1+x)e^(-2x)/(1-x)$ on $abs(x)<1$, as follows by matching coefficients in $(1-x^2)C'=2x^2 C$, $C(0)=1$. The geometric tail therefore puts $e^(-2x)$ between $r_n^0 (x)$ and $r_n^1 (x)$ for $0<=x<1$. These were the endpoints in [1, Appendix A].

Fix a common cap $z$ with $0<=x<=z<1$. The series evaluator already stores $c_(n+1)$ and $c_(n+2)$. Set
$ d_n=c_(n+2)-c_(n+1), quad
u_n (t)=c_(n+1)+t d_n, quad
[a_n,b_n]="hull"{u_n (0),u_n (z)}. $
Here “hull” is the smallest closed interval containing both points. For fixed $z$ each new numerator has degree at most $n+1$ and the denominator is still $1+x$.

#lead([Theorem 1. Local containment and nesting.])[
For $n>=1$, $0<=x<=z<1$,
$ r_n^0 (x) <= r_n^(a_n) (x) <= e^(-2x) <= r_n^(b_n) (x) <= r_n^1 (x). $
The new intervals nest as $n$ increases. Their width is exactly
$ (z abs(d_n) x^(n+1))/(1+x). $
]

#emph[Proof.] The recurrence gives $d_1=2/3$ and
$ n(n+3) d_(n+1) = -2(n+1)d_n, quad
 theta_n = (2(n+1))/(n(n+3)) in (0,1] quad (n>=1). $
For the identity, the case $n=0$ is immediate, and the sum of the two equations at $n$ and $n+1$ reduces to $(n+1)$ times the recurrence at $j=n+1$. Hence $d_(n+1)=-theta_n d_n$. As $u_n (t)$ interpolates between two valid coefficients for $t in [0,1]$, both endpoints lie in $[0,1]$. Subtraction proves the width formula.

Write the two endpoints of order $n+1$ in the basis of order $n$. Their last coefficients become $u_n (x)$ and $u_n (x(1-z theta_n))$. Both arguments lie in $[0,z]$. Since $r_n^u (x)$ increases weakly with $u$, this proves nesting. Every later interval lies within its own original pair, which brackets the target and has width at most $x^(n+1)$ at order $n$. Letting the order grow proves containment in each fixed new interval. #box[$square.stroked.small$]

#slot([Why keep order zero?])[At $n=0$ both proposed coefficients vanish. Their common value yields $(1-x)/(1+x)$, strictly below even the old order-three lower bound when $0<x<1$ since $c_3=2/3$. The hybrid rule uses the original pair at zero. It makes no assertion that this pair is the best possible order-zero enclosure.]

== 3.2#h(.45em)How close are the local coefficients to optimal?

For $n>=1$ and $0<z<=1/14$ allow exact real coefficients for the same lower-degree terms. Let $H(x)=(1+x)e^(-2x)$. The coefficient giving the exact value at $x>0$ is
$ u_n^* (x)=(H(x)-(1-x)p_n (x))/x^(n+1)
 = c_n + 1/(n!) integral_0^1 (1-t)^n H^((n+1)) (t x) dif t . $
The last expression follows from Taylor’s integral remainder. It is monotone since $H^((k)) (x)=(-2)^k e^(-2x)(1+x-k/2)$ has fixed sign for $k=n+2$ on this interval. Thus the optimal endpoints are $c_(n+1)$ and $u_n^* (z)$. This is a one-sided version of the monotone derivative principle in Streeter and Dillon [3, Theorem 1].

At $x=z$, the order $n+1$ pair in the preceding proof bounds the exact coefficient. Consequently the least local coefficient width lies between $(1-z theta_n)z abs(d_n)$ and $z abs(d_n)$. The latter costs only rational operations. This local optimality comparison is a paper argument. It does not assert optimality over all rational functions or all reporting procedures.

#linebreak-section(4,[Uniform bounds over the whole time grid])

For $P_k=sum_i x_i^k$ and a list of steps $L=(x_i)_i$, put
$ M_L (u)=product_i r_n^u (x_i), quad Delta_L (u,w)=M_L (w)-M_L (u) . $
Write $g_n=Delta_L (0,1)$ and $hat(g)_n=Delta_L (a_n,b_n)$ at $n>=1$. We also use $hat(g)_0=g_0$. Empty products equal one. The original and new energy half-widths for the total $U$ are $h_n=K g_n/2$ and $hat(h)_n=K hat(g)_n/2$.

#lead([Lemma 2. Product estimate.])[
For any $n>=0$, $x_i>=0$, $s<=1/14$ and $0<=u<=w<=1$,
$ (w-u)e^(-2s) P_(n+1) <= Delta_L (u,w) <= (w-u) P_(n+1)/(1+s). $
For $n>=1$ and $m<=z<1$, the product pair with $u=a_n$, $w=b_n$ brackets $e^(-2s)$.
]

#emph[Proof.] Every factor lies between $t(x)=(1-x)/(1+x)$ and $1/(1+x)$, by $0<=c_j<=1$. Nonnegativity and Theorem 1 give the enclosure. Replace the factors one by one. Each local difference is $(w-u)x_i^(n+1)/(1+x_i)$. The upper bound follows by using $product_i (1+x_i)>=1+s$. Using the lower factors on all remaining steps gives
$ Delta_L (u,w)>= (w-u) Z sum_i x_i^(n+1)/(1-x_i)
 >= (w-u)Z (P_(n+1)+P_(n+2)), quad Z=product_i t(x_i). $
The estimate $e^(-2s)<=Z(1+P_3)$ follows from the bound in [1, Appendix B]. To see it directly, expand the logarithm
$ log(e^(-2s)/Z) <= (2P_3)/(3(1-s^2)) <= P_3/(1+P_3) <= log(1+P_3). $
Use $P_3<=s^3$ for the middle inequality. Since $P_3 P_(n+1)<=s^2 m^(n+2)<=P_(n+2)$, the lower bound follows. #box[$square.stroked.small$]

#lead([Theorem 3. Uniform reduction.])[
For a permitted physical schedule of positive duration, $n>=1$ and $m<=z<=1/68$,
$ 201 hat(g)_n < 2g_n, quad n>=8 ==> 59357 hat(g)_n < g_n . $
The inequalities hold unchanged for total energy half-widths.
]

#proof[
From Section 2, $s<=16(ell-1)/(17(3ell+1)(3v+4))<1/68$. For the strict inequality take $v=ell$ to maximize this expression and use
$ 36[(3ell+1)(3ell+4)-64(ell-1)] = (18ell-49)^2+47 . $
Divide the upper estimate for $hat(g)_n$ by the positive lower estimate for $g_n$. Since $(1+s)e^(-2s)>=1-s$,
$ (1-s)hat(g)_n <= z abs(d_n) g_n, quad hat(g)_n/g_n < abs(d_n)/67 . $
Now $abs(d_n)<=2/3$ always and $abs(d_n)<=abs(d_8)=16/14175$ for $n>=8$. The result includes the constant choice $z=1/68$, which avoids a maximum-step scan.
]

#v(4pt)
#align(center,table(columns:(73pt,..(44pt,)*7,54pt),align:(left,..(center,)*8),
[Order $n$],[1],[2],[3],[4],[5],[6],[7],[8],
[$d_n$],[$2/3$],[$-2/3$],[$2/5$],[$-8/45$],[$4/63$],[$-2/105$],[$2/405$],[$-16/14175$],
))
#caption([Table 1.])[The signs alternate, and the magnitudes decrease strictly from order two onward. The exact expression $d_n=-(n(-2)^(n+2))/(2(n+2)!)$ follows by induction from Theorem 1. Thus $67/abs(d_8)=949725/16>59357$. These inequalities compare widths at equal order.]

#linebreak-section(5,[The exact worst grid at a prescribed total])

Theorem 3 allows a cap independent of the partition. Using the largest step itself gives the following exact result. Appendix A extends it to rational observations and six-component reports.

#lead([Theorem 4. Sharp reduction with the actual maximum.])[
Fix $0<s<=1/14$, $n>=1$. Over all finite nonnegative lists of total $s$, when $z=m$,
$ max hat(g)_n/g_n = s abs(d_n). $
Equality holds precisely for one positive step, allowing any number of zero steps. For the schedules of Section 2 the largest possible ratio is $s_* abs(d_n)$, where
$ s_* = 16/(17(33+12 sqrt(7))) approx 0.014535765 . $
]

#emph[Proof.] We first compare two product differences on the *same* list, with $0<=u<=w<=1$ and $q=w-u$. Let $g(L)=Delta_L (0,1)$ and $E(L)=Delta_L (u,w)-q g(L)$. The excess $E$ vanishes for a single step. For the list $L'$ obtained by prepending $x$ to $L$, put $h=x^(n+1)/(1+x)$. Direct subtraction gives
$ E(L')=r_n^u (x) E(L)+q u h g(L) - q h(M_L (1)-M_L (w)). $
Here $0<=r_n^u (x)<=1$, $h<=x$ and $0<=g(L)<=P_(n+1) (L)$ by Lemma 2. Place a largest entry last. If $E(L)<=b$ for a nonnegative $b$, then $E(L')<=b+q x P_(n+1)$ using the power sum on the full list. This avoids any assumption on the sign of $E(L)$. Induction gives $E<=q(s-m)P_(n+1)$. In fact the argument allows any one distinguished entry in place of $m$.

If $q=m r$ with $r>0$, rearranging that last bound gives
$ Delta_L (u,w)+(s-m)r(g_n-m P_(n+1)) <= s r g_n . $
By Lemma 2, $g_n>=(1-2s)P_(n+1)>m P_(n+1)$ since $m<=s<=1/14$ and $s>0$. Thus the correction on the left is positive precisely when $m<s$. For $u=a_n$ and $w=b_n$, take $r=abs(d_n)$ to get
$ hat(g)_n/g_n <= m abs(d_n)(1+(s-m)/(1-2s)) <= s abs(d_n) . $
If $m=s$, zero entries contribute factors of one and the local width ratio is exact.

To maximize $s$ take $v=ell$ and the full allowed time. Putting $p=ell-1>0$ gives
$ 16/(17s)= 9p+33+28/p >= 33+12 sqrt(7) . $
Equality requires $p=2 sqrt(7)/3$. Thus the maximum requires one positive step, the full window, and $ell=v=1+2 sqrt(7)/3$. Over these real schedules the minimum original-to-new width ratio is approximately $103.194$ across positive orders and $60948.805$ across orders at least eight. #box[$square.stroked.small$]

== 5.1#h(.45em)Why the largest step alone can mislead

One cannot simply claim $hat(g)_n/g_n<=m abs(d_n)$. Take two equal positive steps $x$ and $n=2$. With $l=(1-x)/(1+x)$ and $h=x^3/(1+x)$, direct expansion gives
$ hat(g)_2/g_2 = z abs(d_2)(2l+((4-2z)/3)h)/(2l+h) > z abs(d_2) quad (x<=z<1/2). $
This contradicts that proposed bound at $z=m=x$. Taking $z=s=2x$ also shows why the sharp statement requires the actual maximum. The uniform Theorem 3 allows either choice when $s<1/68$.

#linebreak-section(6,[What changes in the six reported numbers?])

== 6.1#h(.45em)A pressure contribution that no calculation removes

Let $S_-,S_+,W_-,W_+$ be the attainable endpoints from Section 2. Denote the smallest worst error of a common, realizable report of $(G,S,W)$ by $r$. The pressure theorem of [1] gives
$ r=max((b-a)/2,(S_+-S_-)/2,(W_+-W_-)/2,
 (S_++W_+-a)/3,(b-S_- -W_-)/3). $
The extrema follow from the fixed-sum minimum and maximum of $S$ at $a,b$. At a fixed sum, equalize free ratios and clip to their intervals for the minimum. Fill the highest-index intervals first from the lower endpoints for the maximum [4]. From these extrema one obtains an attaining triple $(g,q,g-q)$. This triple can be rational even when a realizing profile requires irrational values.

Let $R=lambda r$ and $A=lambda(b-a)/2$. Consider the independent interval model where every pressure vector can be paired with every $U in [V-h,V+h]$ and the report must use one such pair. For the actual scheme $U$ is a fixed function of the schedule. The interval model guarantees the report for that value and, more conservatively, for all other values in the enclosure.

#lead([Proposition 5. Optimal certificate and its excess.])[
The least worst absolute component error in the independent model is
$ cal(B)(h)=max(R,A+h). $
Use the pressure triple above and the energy $V+e$, where
$ e="clip"(lambda(g-(a+b)/2),[-h,h]). $
At equal order $n>=1$ and $T>0$, writing $B_n=cal(B)(h_n)$ and $hat(B)_n=cal(B)(hat(h)_n)$,
$ hat(B)_n<=B_n, quad 201(hat(B)_n-R)<=2(B_n-R). $
]

#emph[Proof.] Compare a report with truths having the reported scalar energy to obtain the lower bound $R$. Independently, the spatial component has endpoints $V-h-lambda(b+3N)$ and $V+h-lambda(a+3N)$, giving $A+h$. Put $w=lambda(g-(a+b)/2)$. Then $abs(w)<=A$. The clipped choice costs at most $h+abs(e)<=A+h$ in time. In space the worst error is
$ A+h+abs(w-e)=max(A+h,A+abs(w))<=max(A+h,R), $
since $A+abs(w)=lambda max(g-a,b-g)<=R$. The other components cost at most $R$.

The excess above $R$ is $(h-(R-A))_+$, with $t_+=max(t,0)$. If $0<=hat(h)<=c h$ for $0<=c<=1$, the excess at $hat(h)$ is at most $c$ times the original excess. Apply Theorem 3. #box[$square.stroked.small$]

#slot([Sharpness of the excess ratio.])[The same argument transfers Theorem 4. When $R=A$, the excess equals the half-width. One positive step attains the fixed-total ratio. A single gauge suffices. Appendix A shows why no smaller universal multiplier works even if the inputs must be rational and the band has positive width. If $R>A$, both bounds can coincide with $R$ even when the two half-widths differ substantially.]

== 6.2#h(.45em)How to reproduce the pressure triple

Write $L(g)$ for the fixed-sum minimum of $S$. The implementation uses
$ g=max(a,b-r,S_++W_+-2r), quad q=max(L(g), S_+-r,g-W_- -r). $
The three intervals required to cover $G,S,W$ at radius $r$ are compatible by the formula for $r$. To check attainability, move each extremizing pressure vector to sum $g$ along a segment to a box endpoint. Each response changes by at most $r$, so the interval for $q$ overlaps the full continuous range on that slice. The joint center theorem in [1] gives the displayed choice.

#linebreak-section(7,[The first order that certifies a tolerance])

Fix an allowed extra error $epsilon>=0$ and write $y=R-A+epsilon$. Proposition 5 reduces the requirement $cal(B)(h)<=R+epsilon$ to $h<=y$. At order zero use $h_0$ unchanged. For positive orders let
$ Y_n= K/2 m abs(d_n) P_(n+1) . $
The pilot quantity $Y_n$ uses powers, a maximum and coefficients. It requires no product of rational approximants and no evaluation of the exponential.

#lead([Theorem 6. At most two positive candidates.])[
If $y>0$, let $j$ be the least positive order with $33Y_j/34<=y$. Every positive order below $j$ fails. The next order satisfies $66 hat(h)_(j+1)<=y$. Testing $hat(h)_j$ therefore determines the first acceptable positive order.
]

#proof[
Lemma 2 gives $33 Y_n/34<=hat(h)_n<=Y_n$, since $e^(-2s)>=1-2s>=33/34$ in the pressure window. Theorem 1 gives $abs(d_(n+1))<=abs(d_n)$, and $P_(n+2)<=s P_(n+1)$. Thus $68Y_(n+1)<=Y_n$. The pilot decreases to zero and a first crossing exists. At this crossing $66hat(h)_(j+1)<=66Y_j/68=33Y_j/34<=y$. The lower estimate excludes earlier success.
]

== 7.1#h(.45em)Finite search including order zero

+ Validate the data, compute the pressure center and obtain $y$. Test $h_0<=y$. A preliminary rejection when $(6/7)(K/2)P_1>y$ is safe by Lemma 2.
+ If zero fails and $y=0$, return `symbolic`. Otherwise find the first pilot crossing by integer bisection.
+ Test the exact new half-width at the candidate. Take that order on equality or success and its successor otherwise. Construct the report using the clipped energy.

The bisection works on indices $j-1=0,dots,k$, with
$ k=floor(log_14 ceil((N+1)/(2rho y))). $
Indeed $h_k<=K/(2 dot 14^(k+1))<y$. The original lower bound $(6/7)(K/2)P_(k+1)<=h_k$ and $P_(k+2)<=P_(k+1)/68$ imply that the pilot at order $k+1$ passes. The number of candidate *orders* does not bound the bit cost of rational arithmetic. Recomputing the final report may also repeat a sweep at the chosen order.

#lead([Corollary 7. Earlier or equal.])[
For valid inputs the original selector and the hybrid selector fail together, exactly when $T>0$ and $y=0$. Otherwise the hybrid order is minimal within its own family and at most the original selected order.
]

#proof[
For $T=0$ all widths vanish. For $T>0$ the original width is positive at every finite order. The same holds for each new positive order by $m>0$, $d_n!=0$ and Lemma 2. If $y>0$ the argument above supplies an order, and the original sequence tends to zero as well. Theorem 3 and the common zero order make every original success a hybrid success at that same index.
]

== 7.2#h(.45em)Why a real symbol may be needed

A separate paper argument shows that a rational report cannot meet the zero budget at positive time, even if it uses a different enclosure family. Indeed $y=0$ forces $epsilon=0$ and $R=A$. The two exact spatial endpoints are $2A$ apart. A report accurate to $A$ must put its spatial entry at their midpoint $U-lambda((a+b)/2+3N)$. For rational data $s>0$ is rational. If $e^(-2s)$ were algebraic, raising to the denominator of $2s$ would make an integer power of $e$ algebraic, contradicting Hermite [5]. The midpoint therefore cannot be rational. This argument also covers $A=0$.

#linebreak-section(8,[Two thresholds and a pressure floor])

== 8.1#h(.45em)A one-unit change in the tolerance denominator

For two identical pressure intervals $[2,4]$ take $[a,b]=[4,8]$ and $T=1/112$ in one step. Then $rho=8$, $K=1/4$, $lambda=1/28$ and $s=m=1/119$. The sum determines the largest diameter and $r=2$. The pressure center has $g=6$ and $q=4/3$, with $R=A=1/14$. The exact half-widths are
$ h_n=1/(960 dot 119^n), quad hat(h)_0=h_0, quad hat(h)_n= abs(d_n)/119 h_n quad (n>=1). $
Here $y=epsilon$, so it suffices to compare these fractions directly with the request.

#align(center,table(columns:(108pt,97pt,97pt,112pt),align:(left,center,center,right),
[Allowance],[Hybrid order],[Original order],[Hybrid excess],
[$1/960$], [0],[0],[$1/960$],
[$1/20391840$],[1],[3],[$1/20391840$],
[$1/20391841$],[2],[3],[$1/2426628960$],
[$10^(-30)$],[10],[14],[$approx 6.572 dot 10^(-31)$],
[$0$],[No order],[No order],[—],
))
#caption([Table 2.])[At equality, the first candidate is accepted. Tightening the tolerance by changing one denominator advances the hybrid choice from order one to two. The original choice stays at order three.]

For the second row, the original selector returns $h_3=1/1617752640$, smaller than the selected $hat(h)_1$. Both guarantee the requested accuracy. For comparison, the original at order *one* has $h_1=1/114240$, which is $178.5$ times the new half-width at that order. The order-one hybrid report is
$ (2/21,1/21,2/7,-1730879/4078368,-1569/90630400,28321/815673600). $
It sums to $F=237/56644$ exactly. The spatial entry is negative and much larger in magnitude than the reported bound. The bound controls the error in estimating that entry.

== 8.2#h(.45em)A case where reducing width cannot lower the bound

Take $[2,5/2]$ and $[13/2,7]$, with total $[69/8,9]$, pressure band $[2,7]$, and $T=1/128$ in one step. These are the readings in [1, Section 8]. Then
$ R=1621/267520, quad A=3/512, quad R-A=107/535040 . $
At zero order $h_0=4/10675>R-A$. At first order both estimates reach the best possible radius $R$, even though their half-widths are
$ h_1=8/4536875, quad hat(h)_1=32/5784515625, quad h_1/hat(h)_1=318.75 . $

#lead([A practical distinction.])[Use equal orders to measure the gain in enclosure width. Use equal tolerances to compare the orders needed. Once the pressure floor is reached, further shrinking the computational width cannot lower this particular worst error.]

== 8.3#h(.45em)Why the adjustment can matter

For the second example $g=36863/4180$ and $lambda(g-(a+b)/2)=R-A$. Whenever $0<h<=R-A$ the optimal shift in Proposition 5 is $+h$. A report using the unshifted midpoint would instead have spatial error $A+h+(R-A)=R+h$. The clipped choice reaches $R$ without any further calculation.

#linebreak-section(9,[Executable evidence])

== 9.1#h(.45em)An exact comparison on rational data

Use the pinned dependencies in the research directory. Run the first command below to check the Lean proofs. The second reads from standard input.

#block(inset:(left:8pt))[
`python3 verify.py hybrid --keep`\
`python3 run.py hybrid`
]

Two valid input lines and the first four fields of their respective outputs follow.

#block(fill:tint,width:100%,inset:8pt)[
`one auto  2 4 4 8 1/20391840 1 1/112 2 4 2 4`\
`two order 2 4 4 8 2          2 1/224 1/224 2 4 2 4`
#v(3pt)
`one ok 1 3`\
`two fixed 2 2`
]

Each line supplies an identifier, mode, pressure band, effective sum interval, extra tolerance or fixed order, number of steps, the steps, and pairs of pressure endpoints. On success the first two numbers are the hybrid and original orders. The remaining 21 fractions contain the pressure center, the two information terms, the half-width, shift, bound, four energy values, six estimates and four comparisons. The fixed-order mode applies the original and hybrid formulas at the same index.

In `examples/check_hybrid.py` the independent calculation enumerates every stationary face and vertex for up to four gauges. It recovers the series coefficients by factorial sums and bounds the exponential with two consecutive alternating partial sums. It verifies the pressure triple, every energy endpoint, all six reported entries, closure and the attained worst error. For automatic selection it checks every earlier order separately. No sample is a substitute for the quantified proofs.

#tight[#table(columns:(1fr,73pt,73pt,83pt),align:(left,right,right,right),
[Outcome],[Initial set],[Additional],[Total],
[Automatic report],[132],[167],[299],
[Fixed order],[0],[82],[82],
[Symbolic only],[27],[0],[27],
[Invalid data or syntax],[7],[13],[20],
[All input lines],[166],[262],[428],
table.hline(stroke:.5pt+rule),
[Lower order / same order, automatic],[84 / 48],[147 / 20],[231 / 68],
[Used order zero, automatic],[26],[13],[39],
[Needed the next positive candidate],[7],[49],[56],
[Selected bound smaller / equal / larger],[69 / 28 / 35],[55 / 14 / 98],[124 / 42 / 133],
)]
#caption([Table 3.])[Rows below the line concern the 299 automatic reports alone. Comparisons use the original first acceptable order for the same data and tolerance. The initial set reuses all 166 inputs in a positive-order prototype experiment, with the hybrid algorithm now used on every line.]

== 9.2#h(.45em)Stress cases

Of 330 reports at positive time and positive order, 120 had one positive step and attained the ratio in Theorem 4. All 210 with multiple positive steps lay strictly below it. In 21 cases the ratio exceeded $m abs(d_n)$ as predicted in Section 5.1. The suite includes 65 exact contacts with the permitted half-width in automatic mode, and 112 positive-time reports at order eight or above. Deliberate concentration near thresholds means that the frequencies do not predict a typical application.

#linebreak-section(10,[Formal evidence and relation to earlier work])

== 10.1#h(.45em)Tracing each claim

The eight modules below prove 67 named results. The twelve in Appendix B prove 85 more. The 194 entries in `records/hybrid/claims.tsv` also include selected earlier results.

#tight[#table(columns:(95pt,100pt,1fr),
[Result],[Lean module],[Selected theorems],
[Theorem 1],[`ReviewCage`],[`diff_rule`, `local_nested`, `local_inside`],
[Lemma 2],[`ReviewProduct`],[`enclosed`, `width_subinterval`],
[Theorem 3],[`ReviewPhysical`],[`pressure_clock`, `physical_certificate`, `fixed_cap`],
[Rational evaluation],[`ReviewRational`],[`kernel_eq`, `bracketed`, `reduced_cost`],
[Proposition 5],[`ReviewReceipt`],[`certified_receipt`, `genuine_six`, `comparison`],
[Theorem 6],[`ReviewPilot`],[`pilot_result`, `firstIndex_ok`],
[Positive orders],[`ReviewAuto`],[`selected_none`, `automatic_ok`, `automatic_six`],
[Corollary 7],[`ReviewHybrid`],[`same_none`, `earliest`, `never_later`, `hybrid_six`],
)]

The audit uses Lean 4.19.0 with a pinned mathlib, trust level zero and a kernel replay of the local import closure. The allowed foundational dependencies are propositional extensionality, classical choice and quotient soundness. The local optimality comparison in Section 3.2 and the transcendence argument in Section 7.2 remain paper proofs. For Corollary 9 the formal statements use the exact radicals. The integer comparisons are also checked in Appendix B. The printed manuscript, interface, runtime and test harness are outside the statements checked in Lean.

== 10.2#h(.45em)Which results are specific to this model?

Taylor enclosures and rational approximation of exponentials have a long history [3, 6]. Formal Taylor models have also been developed for elementary functions and differential equations [7, 8]. Interval uncertainty in energy-balance reconciliation has been studied in process engineering [9]. We fix the local denominator, control a product over nonuniform steps and propagate the result to a common attainable six-component estimate. The exponential alone could be evaluated once at the total $s$. We make no optimality or speed claim against such alternatives.

An AI coding assistant contributed to the arguments, formalization, tests and text. This manuscript has not been peer reviewed.

== References
#tight[
#ref(1)[KASUMI WP 01 (2026). #link("https://github.com/converghub/KASUMI/blob/f4419eb252ec7826592804f6dbbac10814c0d191/research/output/pdf/pressure.pdf")[The cost of balance in shock heating from interval pressure data]. Sections 2–8 and Appendices A–C. Working paper.]
#ref(2)[K. Schaal and V. Springel (2015). #link("https://doi.org/10.1093/mnras/stu2386")[Shock finding on a moving mesh. I. Shock statistics in non-radiative cosmological simulations]. #emph[MNRAS] 446, 3992–4007.]
#ref(3)[M. Streeter and J. V. Dillon (2023). #link("https://arxiv.org/abs/2308.00679")[Sharp Taylor polynomial enclosures in one dimension]. arXiv:2308.00679.]
#ref(4)[M. Bianchi, A. Cornaro and A. Torriero (2013). #link("https://doi.org/10.7153/mia-16-25")[Majorization under constraints and bounds on the second Zagreb index]. #emph[Math. Inequal. Appl.] 16, 329–347. Theorems 2 and 8.]
#ref(5)[C. Hermite (1873). #link("https://doi.org/10.3931/e-rara-101019")[Sur la fonction exponentielle]. Gauthier-Villars, Paris. ETH-Bibliothek, Rar 22000.]
#ref(6)[E. B. Saff, A. Schönhage and R. S. Varga (1976). #link("https://www.math.kent.edu/~varga/pub/paper_94.pdf")[Geometric convergence to $e^(-z)$ by rational functions with real poles]. #emph[Numer. Math.] 25, 307–322.]
#ref(7)[C. Traut and F. Immler (2018). #link("https://isa-afp.org/entries/Taylor_Models.html")[Taylor models]. #emph[Archive of Formal Proofs].]
#ref(8)[S. Park and H. Thies (2024). #link("https://doi.org/10.4230/LIPIcs.ITP.2024.30")[A Coq formalization of Taylor models and power series for solving ordinary differential equations]. #emph[LIPIcs, ITP] 309, article 30.]
#ref(9)[M. Vocciante, V. Mantelli, N. Aloi, A. P. Reverberi and V. G. Dovì (2014). #link("https://doi.org/10.3303/CET1439280")[Application of interval analysis to the reconciliation of process data when models subject to uncertainties are used]. #emph[Chem. Eng. Trans.] 39, 1675–1680.]
]

#linebreak-section("A",[Sharpness with rational pressure measurements])

The maximizing pressure in Theorem 4 is irrational, and the maximizing band has zero width. An implementation taking rational data with nonzero measurement uncertainty might therefore admit a better universal bound. We address that question using a single gauge.

#lead([Theorem 8. Least universal multipliers.])[
Fix $n>=1$, use $z=m$, and write $c=s_* abs(d_n)$. For rational data as in Section 2 with $T>0$,
$ hat(h)_n <= s abs(d_n) h_n <= c h_n, quad
hat(B)_n-R <= s abs(d_n) (B_n-R) <= c (B_n-R). $
In either comparison the number $c$ is the least multiplier valid on all such inputs. This remains true if $N=1$, $ell<v$ and the sole pressure and sum intervals both equal $[ell,v]$. The width ratio $hat(h)_n/h_n$ is then strictly below $c$. We state the second comparison without division, since $B_n-R$ may be zero on other data.
]

== A.1#h(.45em)How far is a band from the maximum?

Since $K>0$, Theorem 4 gives the width bound after scaling by $K/2$. Proposition 5 transfers it to excess, using $0<s abs(d_n)<=c<1$. To see why smaller constants fail, take one step occupying the full allowed window. Put $ell_* = 1+2 sqrt(7)/3$ and $D_0=(3ell+1)(3v+4)$. Direct expansion gives
$ D_0-(ell-1)(33+12 sqrt(7))=9(ell-ell_*)^2+3(3ell+1)(v-ell), $
$ s_*-s=s_* (9(ell-ell_*)^2+3(3ell+1)(v-ell))/D_0. $
In particular $s<s_*$ whenever $ell<v$. For $0<delta<=1$ choose rational endpoints $ell_*<ell<v<ell_*+delta$. The numerator on the right is less than $delta (9+3(3ell+1))<delta D_0$, using $9<4(3ell+1)$ and $3v+4>7$. Thus $s_*-delta<s<s_*$. The one-step width ratio $s abs(d_n)$ can exceed any prescribed $y<c$ by taking $delta<=s_*-y/abs(d_n)$. This proves sharpness for the rational widths.

== A.2#h(.45em)One gauge also realizes the excess

Use that same band as both intervals of the sole gauge. The sum coordinate forces worst error at least $(v-ell)/2$ before multiplication by $lambda$. Reporting the midpoint and its own two responses attains it. Indeed $f'(p)=1-16/(p+3)^2$ lies in $[0,1]$ for $p>=1$, so the same is true of the derivative of $p-f(p)$. Hence $R=A=lambda (v-ell)/2>0$. Both excesses equal the corresponding positive half-widths. The very same rational example disproves every $y<c$ for the six-component excess. #box[$square.stroked.small$]

#lead([Corollary 9. Two ranges of orders.])[
The least multipliers for both comparisons across $n>=1$ and across $n>=8$ are respectively
$ (2s_*)/3 < 1/103, quad (16s_*)/14175 < 1/60948 . $
]

By Table 1 the two ranges include an order realizing their largest $abs(d_n)$. Apply Theorem 8 separately at those orders. The reciprocal multipliers lie strictly between $103$ and $104$, and between $60948$ and $60949$, as follows by squaring after isolating the positive radical. These integers summarize the exact constants. The bounds concern excess above $R$. The full guarantee can stay unchanged.

#linebreak-section("B",[Tests of sharpness and proof correspondence])

== B.1#h(.45em)Rational approach to the limiting band

In addition to the 428 lines in Table 3, we check 182 fixed-order reports. From the research directory, with the verified modules retained, run

#block(inset:(left:8pt))[
`python3 -B examples/check_hybrid_sharp.py build/hybrid-sharp-cases`
]

For $k in {1,2,4,6,8,12,16,20,24}$ take $Q=10^k$, $j=floor(2 Q sqrt(7)/3)$ and
$ ell=1+(j+1)/Q, quad v=ell+1/Q. $
The pressure width is $1/Q$. The gap $s_*-s$ is between zero and $2/Q$ by Appendix A. We use one step, the full window, one gauge and orders $1,2,3,4,8,10$. The resulting 54 ratios agree with the equality in Theorem 4 at each total. We compare each ratio with the irrational upper bound by integer squares. Rounded reciprocals appear below.

#align(center,table(columns:(100pt,130pt,140pt),align:(left,right,right),
[Band width],[$h_1/hat(h)_1$],[$h_8/hat(h)_8$],
[$10^(-1)$],[105.701042],[62429.677734],
[$10^(-2)$],[103.445540],[61097.522213],
[$10^(-4)$],[103.196262],[60950.292527],
[$10^(-6)$],[103.193769],[60948.819822],
table.hline(stroke:.5pt+rule),
[Limit],[103.193744],[60948.804946],
))
#caption([Table 4.])[A single gauge with a narrowing pressure band. The two columns also give the ratios of original to new excess above $R$. The limit row uses the exact constants from Corollary 9.]

== B.2#h(.45em)Splitting a fixed time

For each of the 32 ordered compositions of six, let each part give that many sixths of the full window for $[2,4]$. Insert a zero step at both ends. Run orders $1,2,3,8$ on this one-gauge problem. Of these 128 reports, four use just one positive step and attain equality at the given $s$. On the 124 other reports the width ratio lies strictly below $s abs(d_n)$. Every one of the 31 split grids at order two exceeds $m abs(d_2)$. Across both experiments the test also checks the positive correction in Section 5, the failure of direct substitution at order zero and equality of the width and excess ratios.

== B.3#h(.45em)Additional Lean results

The following modules have prefix `HybridSharp`. The theorem names are in `Kasumi.HybridSharp`.

#tight[#table(columns:(95pt,120pt,1fr),
[Result],[Module suffixes],[Selected theorems],
[Section 5],[`Product`, `Grid`, `Extrema`],[`omit_one`, `compensated`, `sharp_ratio`, `fixed_best`],
[Sections 3 and 5.1],[`Exception`],[`zero_missing`, `equal_pair_failure`],
[Theorem 4],[`Clock`, `Mesh`, `Physical`],[`schedule_max`, `physical_upper`, `physical_best`, `best_all`, `best_late`],
[Theorem 8],[`Transfer`, `Near`, `Rational`],[`rational_strict`, `gauge_limit`, `rational_best`, `same_time`],
[Theorem 8 and Corollary 9],[`OneGauge`, `Reports`],[`one_radius`, `best_excess`, `best_excess_all`, `best_excess_late`],
)]
