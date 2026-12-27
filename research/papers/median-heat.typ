#import "style.typ": *
#show: paper.with(
  id:"WP 10",
  title:"How accurately must three pressures be measured to separate shock heat?",
  short:"A sharp six-component guarantee before measurement",
  date:"27 December 2026",
)

#set par(leading:7.25pt)
#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
For a prescribed three-continuum shock train we find the least uniform error in six energy components, over arbitrary estimators of the full history and three noisy pressures. The exact history supplies two pressure sums. A median alone retains the optimal guarantee. Its proof applies to every symmetric decision problem with those sums. For heat we reduce the extremal pair of pressure triples to a single strictly decreasing equation. A quartic test decides equality even when subdivision cannot reach the optimizer. The resulting rational algorithm finds the coarsest admissible dyadic tolerance. Compared with a sufficient third-moment requirement, the allowable tolerance increases by a factor of 64 in an example and by unbounded factors along an explicit family. The main results are formalized in Lean.
]
#mini[Keywords #h(5pt) Optimal recovery · Moment constraints · Shock heating · Exact arithmetic]
#v(3pt)
= 1#h(.65em)The calibration question

A flow model keeps integrated histories for three unresolved regions. It also records three normalized pressure readings, each with an unknown error bounded by $d$. Before the readings arrive, how large may $d$ be if each of six energy components must be accurate to $E$? Working Paper 09 [1] controlled an intermediate cubic moment. The heat itself involves reciprocals. The two targets can have different worst pressure configurations.

#let figure = {
  let x(b) = 28pt + 284pt*b
  let y(r) = 127pt - 68pt*r
  let gap(b) = {
    let c = 5/128
    let q = 1/128
    let u = c+(1-q)*b
    let v = c+q*(1-b)
    (1/(c*(1+c)) - q/(u*(u+q)) - (1-q)/(v*(v+1-q))) /512 * 5005/24
  }
  set text(size:9.3pt)
  box(width:100%,height:153pt)[
    #for (r,t) in ((0,[0]),(.5,[0.5]),(1,[1]),(1.5,[1.5])) {
      place(top+left,dx:4pt,dy:y(r)-4pt,text(fill:grey,t))
      place(top+left,line(start:(x(0),y(r)),end:(x(1),y(r)),stroke:.4pt+rule))
    }
    #for (a,t) in ((0,[0]),(.125,[$1/8$]),(.5,[$1/2$]),(1,[1])) {
      place(top+left,dx:x(a)-5pt,dy:134pt,text(fill:grey,t))
    }
    #place(top+left,line(start:(x(0),y(1)),end:(x(1),y(1)),stroke:(paint:grey,thickness:.75pt,dash:"dashed")))
    #let pts = range(1,501).map(i=>curve.line((x(i/500),y(gap(i/500)))))
    #place(top+left,curve(curve.move((x(0),y(0))),..pts,stroke:1.4pt+teal))
    #for (a,col) in ((.125,rust),(.5,teal)) {
      place(top+left,line(start:(x(a),y(0)),end:(x(a),y(gap(a))),stroke:.6pt+col))
      place(top+left,dx:x(a)-2.7pt,dy:y(gap(a))-2.7pt,circle(radius:2.7pt,fill:col))
    }
    #place(top+left,dx:328pt,dy:15pt,box(width:119pt)[
      #set par(justify:false,leading:4.4pt,spacing:7pt)
      #text(weight:"bold",fill:grey)[Target at 1]\
      Shock half-difference divided by $E$.

      #text(fill:rust,weight:"bold")[$b=1/8$]\
      The target fails.

      #head[$b=1/2$]\
      The cubic witness misses this failure.
    ])
  ]
}
#figure
#caption([Figure 1.])[Only the split $b$ between two outer displacements is varied. For pressure ratios in $[2,130]$, $T=1/128$, $E=24/5005$ and $d=1/256$, one admissible pair already exceeds the target. Sections 4 and 11 give the pair and exact values.]

The least feasible exponent in $d=2^(-j)$ is $j=9$ in this example. The earlier cubic requirement needs $j=15$. These exponents specify error tolerances on the same normalized scale. The comparison assumes the same physical observations and gives no hardware bit count.
#linebreak-section(2, [Model and main result])
#set par(leading:7.5pt)

We use the train of [1, Sections 7–8]. Three unresolved tiles have opposed shock fronts, interphase slip, a fluidized solid phase and the prescribed shifted pressure laws with adiabatic exponent two. For effective pressure ratios $p_j in [ell,H]$, $1<ell<H$, write
$ Delta=H-ell, quad x_j=(p_j-ell)/Delta, quad S_i=sum_(j=1)^3 x_j^i, quad c=(ell+3)/Delta. $
The exact history records tile count, integrated phase masses, momenta, total and internal energies, pressure powers through degree two, and separate normal and shear velocity marginals. Two properties matter. The history determines $S_1,S_2$ at time zero. Conversely, matching these sums suffices for equality of the entire prescribed history. Indeed, the physical sums are $3ell+Delta S_1$ and $3ell^2+2ell Delta S_1+Delta^2 S_2$. The archive proves the two history properties using the model equations.

== 2.1#h(.45em)What is being estimated?

For nonnegative time steps totaling $0<=T<=(32(1+(ell+3)/(2(ell-1))))^(-1)$, let $U,W,Z$ be the per-tile internal-energy changes under continuous projected evolution, backward Euler and its stopped predictor. Put
$ P=sum_j p_j, quad Q=sum_j frac((p_j-1)^2,p_j+3). $
In order of compression work, shock heat, drag heat, spatial error, time error and iteration error, the model gives the six entries
$ (4T(P-3-Q), 4T Q, 48T, 3U-4T(P+9), 3(W-U), 3(Z-W)). $
Their sum is $3Z$. The projection, schedule and other model parameters are fixed when comparing trains. Absolute error is bounded simultaneously in all six entries.

== 2.2#h(.45em)The optimal error

The full data include $V in [0,1]^3$ with $abs(V_j-x_j)<=d$, $d>=0$. The reduced data include only a real $v$ within $d$ of the median of $X=(x_1,x_2,x_3)$. Each rule may use the complete history. No probability distribution is assumed.

#lead([Theorem 1.])[
Set $q=min(2d,1/2)$. For $b in [0,1]$, define $u=c+(1-q)b$, $w=c+q(1-b)$ and
$ G_c (q,b)=frac(1,c(c+1))-frac(q,u(u+q))-frac(1-q,w(w+1-q)). $
The least uniform error, over all estimators in either data model, is
$ R(d)=frac(32T,Delta) G_c (q,b_star) . $
The maximizing split $b_star$ is determined by a single equation in $[q,1/2]$ given in Section 5. For $T>0$, $R$ increases strictly up to $d=1/4$ and is constant thereafter.
]

Thus a bound $E$ is achievable if and only if $R(d)<=E$. Sections 7–9 turn this statement into an inverse rule and an exact rational decision procedure.
#linebreak-section(3, [What a median preserves])
#set par(leading:7.5pt)

Fix a symmetric decision problem. A true triple $X$ and a proposed answer $r$ determine a predicate $A(X,r)$ unchanged by permuting $X$. For instance, one may ask that each of six absolute errors be below its own tolerance. No structure on the possible answers is needed. A successful rule must satisfy the predicate on every allowed input.

#lead([Theorem 2.])[
Given exact $S_1,S_2$, a successful rule using three noisy readings exists if and only if one using just the noisy median exists, for every such predicate.
]

== 3.1#h(.45em)How far can the two outer entries move?

Consider sorted triples $(x,t,z)$ and $(y,u,w)$ with identical $S_1,S_2$. Suppose $t>=u$. The two identities give
$ t-u=(y-x)+(w-z), $
$ (y-x)(t+u-x-y)=(w-z)(z+w-t-u). $
The second factors in the products are nonnegative. If $y<x$, then $w>z>=t>=u$ and the right product is strictly positive while the left is nonpositive. If $w<z$, then $x<y<=u<=t$ and the opposite contradiction results. Hence $x<=y$ and $z<=w$. Reversing the two triples if needed proves
$ abs(x-y)+abs(z-w)=abs(t-u). $
The conclusion includes ties. If the medians agree, so do the sorted triples.

== 3.2#h(.45em)One vector works for the whole set

#proof[
A rule requiring a median can use the median of the noisy readings. The formula
$ "med"(x,y,z)=min(max(x,y),max(min(x,y),z)) $
shows that its error is at most $d$.

Conversely, fix the exact sums and one reported median $v$. Among all compatible sorted triples the diameter of every coordinate is at most $2d$ by Section 3.1. For each coordinate take the supremum of its possible values minus $d$ and clip the result to $[0,1]$. Each possible coordinate lies within $d$ of the resulting number. Feed this one synthetic vector to the full rule. Its answer works simultaneously for the entire set of triples and, by symmetry, in any ordering. On empty sets the input to the full rule can be chosen arbitrarily.
]

A pairwise bound on outputs would generally be insufficient to prove this theorem for arbitrary losses. Here the full intersection of the three families of input intervals supplies a common vector.

For a particular observation, discarding the two outer readings can still lose information. With $d=1/4$ and $v=1/2$, both $(0,3/4,3/4)$ and $(1/4,1/4,1)$ have $S_1=3/2$, $S_2=9/8$. Yet the full report $(0,1/2,1/2)$ forces each entry to be at most $3/4$. Since $sum_j x_j (3/4-x_j)=0$, only the first sorted triple remains.
#linebreak-section(4, [From six entries to one reciprocal gap])
#set par(leading:7.5pt)

For a normalized triple $X$ put
$ F_c (X)=sum_j 1/(c+x_j), quad f(a)=1/a, quad L(a,h)=f(a)-f(a+h). $
The identity $(p-1)^2/(p+3)=p-5+16/(p+3)$ gives
$ 4T Q=4T(P-15)+frac(64T,Delta) F_c (X). $
Only this last sum varies when the first two pressure sums are fixed. It affects compression work and shock heat with opposite signs. The other four entries are already determined. We seek the largest possible difference between two values of $F_c$ at identical observations.

== 4.1#h(.45em)A parametrization of every pair

Use the sorted notation of Section 3 and suppose $t>u$. Write
$ a=t-u, quad b=(w-z)/a, quad s=w-x-a. $
Then $0<=b<=1$. The equal-sum identity gives
$ s-a=(z-t)+(u-y)>=0. $ Also $x+a+s=w<=1$, so $a<=1/2$. To solve for the remaining positions, center the squares at $x$. Their equality reads
$ a^2+2a(u-x)=(y-x)^2+2(w-x)(w-z)-(w-z)^2. $
Substituting $y-x=(1-b)a$ and $w-z=b a$ gives $a(u-x)=(w-z)s$. Thus after subtracting $x$ from each entry the two triples are
$ X_0&=(0,a+b s,(1-b)a+s), \
  Y_0&=((1-b)a,b s,a+s). $
Conversely, their first two sums agree identically. For a common noisy median, $a<=2d$.

== 4.2#h(.45em)Two directions of expansion

Write the reciprocal difference at base $C=c+x$ as
$ D(C,a,b,s)=L(C,(1-b)a)-L(C+b s,a)+L(C+(1-b)a+s,b a). $
For $m,n>0$ and $h>=0$ define
$ J(m,n,h)=frac(1/m+1/(n+h),n(m+h))=frac(m+n+h,m n(m+h)(n+h)). $
Subtraction gives $L(m,h)-L(n,h)=(n-m)h J(m,n,h)$. The first expression for $J$ shows that increasing all four denominators $m,n,m+h,n+h$ cannot increase $J$.

#lead([Lemma 3.])[
For $0<=b<=1$, $x,a,s>=0$ and $x+a+s<=1$,
$ 0<=D(c+x,a,b,s)<=D(c,a,b,1-a)=G_c (a,b). $
]
Section 5 proves the two expansions. No assumption on distinct entries is needed there. Although the parametrization came from sorted triples, the inequality holds for all $b in [0,1]$. This enlargement is useful only if the final maximizing pair can actually occur in sorted order. Section 6 verifies that it can.
#linebreak-section(5, [Filling the band and choosing the split])
#set par(leading:7.5pt)

#proof[
For an increase of $s$ to $s'$ with $C$ fixed, put $m=C+b s$, $n=C+(1-b)a+s$, and use primes for their updated values. The increase of $D$ is
$ b a (s'-s)[J(m,m',a)-J(n,n',b a)]. $
All four denominators in the second kernel dominate the corresponding ones in the first. For example $n-m=(1-b)(a+s)$ and $n+b a-(m+a)=(1-b)s$. This proves monotonicity and gives a strict increase when $a>0$, $0<b<1$ and $s'>s$. Since $D(C,a,b,0)=0$, it also proves nonnegativity.

Next expand to the left, changing $(c+x,s)$ to $(c,s+x)$. The third term of $D$ is unchanged. The increase of $D$ is
$ x(1-b)a[J(c,c+x,(1-b)a)-J(c+b(s+x),c+x+b s,a)]. $
The same four comparisons give nonnegativity. Expanding to the right again until $s=1-a$ gives the upper bound in Lemma 3. Grouping the six reciprocals yields $G_c$ as stated in Theorem 1.
]

== 5.1#h(.45em)A single decreasing equation

For $0<=q<=1/2$ write $u_b=c+(1-q)b$, $w_b=c+q(1-b)$ and
$ K(q,b)=J(u_b,u_b,q)-J(w_b,w_b,1-q). $
As $b$ increases, $u_b$ strictly increases and $w_b$ does not increase. Hence $K$ is continuous and strictly decreasing on $[0,1]$. At $b=q$ the starting points agree, so $K(q,q)>=0$. At $b=1/2$, use
$ J(m,m,h)=frac(2m+h,(m(m+h))^2). $
The numerators coincide. The first unsquared denominator exceeds the second by $(1-2q)/4>=0$, hence $K(q,1/2)<=0$. There is a unique root $b_star (q) in [q,1/2]$.

#lead([Lemma 4.])[
$G_c (q,b_star (q))=max_(0<=b<=1) G_c (q,b)$. For $q>0$ the maximizing split is unique.
]

#proof[
For $b<b'$ the change $G_c (q,b')-G_c (q,b)$ equals
$ q(1-q)(b'-b)[J(u_b,u_(b'),q)-J(w_b,w_(b'),1-q)]. $
The first kernel in the bracket lies between its two diagonal values. The second kernel does too, with the inequalities reversed. Thus the bracket lies between $K(q,b')$ and $K(q,b)$. Thus the objective increases up to the root and decreases afterwards. For $q>0$, splitting each nontrivial interval on one side of the root at its midpoint proves strictness. At $q=0$ the objective vanishes everywhere.
]

This finite-difference argument also controls numerical approximation. If $l<=b_star (q)<=r$ with $l,r in [0,1]$, the same bracket gives
$ G_c (q,l)<=G_c (q,b_star (q))<=G_c (q,l)+q(1-q)(r-l)K(q,l). $
The right endpoint is computed without evaluating any algebraic root.
#linebreak-section(6, [The largest admissible separation])
#set par(leading:7.5pt)

Let $M(q)=G_c (q,b_star (q))$. We still need to rule out a smaller separation giving a larger gap. In the reciprocal expansion
$ G_c (q,b) = f(c)+f(c+q+b-q b)+f(c+1-q b) \
  -f(c+(1-b)q)-f(c+(1-q)b)-f(c+1), $
the variables $q$ and $b$ enter symmetrically. This identity holds on the whole unit square.

#lead([Lemma 5.])[
$M$ is strictly increasing on $[0,1/2]$.
]

#proof[
First examine the diagonal. With $z=q(1-q)$, grouping the two subtracted fractions in Section 2 gives
$ G_c (q,q)=frac(1,c(c+1))-frac(1,c(c+1)+z frac(z,c+3z)(3c+2+z)). $
For example, the grouped fraction before simplification is $(c+3z)/[(c+z)((c+z)^2+c+2z)]$. Both $z$ and $z/(c+3z)$ increase strictly on the range of interest. Hence $G_c (q,q)$ increases strictly with $q$ up to $1/2$.

Take $0<=a<q<=1/2$ and $b=b_star (a)$. Then $a<=b<=1/2$. If $q<=b$, use symmetry and the increase towards $b_star (b)>=b$ to get
$ M(a)=G_c (b,a)<G_c (b,q)=G_c (q,b)<=M(q). $
If $b<q$, use the same argument up to the diagonal and move along it,
$ M(a)=G_c (b,a)<=G_c (b,b)<G_c (q,q)<=M(q). $
The first weak inequality covers $a=b=0$.
]

== 6.1#h(.45em)Attainment at identical observations

Lemmas 3–5 show that the reciprocal diameter is at most $M(q)$ for $q=min(2d,1/2)$. Equal medians have zero difference by Section 3. For the converse set $b=b_star (q)$ and take
$ X&=(0,q+b(1-q),1-b q), \
  Y&=((1-b)q,b(1-q),1), quad V=(X+Y)/2. $
The order within both lists follows from $q<=b<=1/2$. The sums and sums of squares agree. The three absolute coordinate differences are $(1-b)q,q,b q$, so $V in [0,1]^3$ is compatible with both lists. The reciprocal difference is exactly $M(q)$.

Consequently any scalar rule using all reports and both sums incurs error at least $M(q)/2$ on one of these inputs. In the physical model the two trains obtained by $p_j=ell+Delta x_j$ share the complete history. The shock heat differs by $64T M(q)/Delta$.
#linebreak-section(7, [A rule and the greatest admissible width])
#set par(leading:7.5pt)

Given exact sums $a,e$ and a median report $v$, let $cal(F)$ be the set of all $F_c (X)$ with these data. Put
$ hat(F)=sup cal(F)-M(q)/2. $
On inputs with an empty feasible set the answer may be arbitrary. For nonempty sets the diameter bound and the presence of the true value give $abs(hat(F)-F_c (X))<=M(q)/2$. This particular shift uses a uniform radius. A center of the particular feasible interval could improve individual answers [2, Section 1].

Set $P=3ell+Delta a$ and
$ hat(Q)=P-15+16 hat(F)/Delta. $
Substitute $hat(Q)$ for $Q$ in Section 2. The two affected errors are negatives of one another. All remaining entries are exact and the estimated sum stays $3Z$. The simultaneous error bound is $R(d)$. Taking $v="med"(V)$ gives the same guarantee from the full vector. Section 6 proves that no smaller bound can hold. This completes the value and attainment parts of Theorem 1.

== 7.1#h(.45em)Continuity without following the root

The bound $J(c,c,0)=2/c^3$ controls the change of the maximum even when the optimizing split varies. Indeed, choose $0<=a<=q<=1/2$ and $b=b_star (q)$. By symmetry,
$ 0<=M(q)-M(a)<=G_c (b,q)-G_c (b,a)<=frac(2(q-a),c^3). $
For the last inequality use the secant in Section 5. Dropping the second nonnegative kernel and replacing the first by $J(c,c,0)$ bounds the bracket above. The remaining factor $b(1-b)$ is at most one.

In particular, $R$ is continuous. It vanishes at zero, increases strictly through $1/4$ for positive $T$ by Lemma 5, and stays constant once $q=1/2$. At zero time it vanishes everywhere. These facts prove the remaining assertions of Theorem 1.

#lead([Theorem 6.])[
For $T>0$ and $0<=E<R(1/4)$ there exists a unique $d_star in [0,1/4)$ with $R(d_star)=E$. A uniform guarantee is possible precisely when $0<=d<=d_star$. For $E>=R(1/4)$ all nonnegative tolerances are feasible.
]

#proof[
Apply the intermediate value theorem on $[0,1/4]$ and use strict increase and saturation. In particular, equality is feasible even at the largest finite tolerance.
]

The estimator in this section is a mathematical existence construction. The program determines attainable accuracy before data collection. It does not evaluate $sup cal(F)$ or simulate the projected evolution.
#linebreak-section(8, [An equality test using a quartic])
#set par(leading:7.5pt)

Suppose $c,q,B$ are rational. We want to compare $M(q)$ with $B$. For $q=0$ return the comparison with zero. Otherwise $0<q<=1/2$. Use the quadratics $U(b)=u_b (u_b+q)$, $V(b)=w_b (w_b+1-q)$ of Section 5, both strictly positive on $[0,1]$. Define
$ P(b)&=(B-G_c (q,b))U(b)V(b) \
      &=(B-1/(c(c+1)))U(b)V(b)+q V(b)+(1-q)U(b) \
      &=a b^4+h b^3+k b^2+l b+m. $
Here $U,V,P$ are local polynomial names. When $B=M(q)$, the quartic has $P(r)=P'(r)=0$ at $r=b_star (q) in (0,1)$. For the slope use $partial_b G_c (q,b)=q(1-q)K(q,b)$. Equivalently, this is a polynomial identity upon clearing denominators. The leading coefficient $a<0$ because $B<1/(c(c+1))$. Moreover $P(0),P(1)>0$ because $B>0$ and the endpoint gaps vanish.

== 8.1#h(.45em)Recovering the split from the level

Form the coefficients of $16a P-(4a b+h)P'$,
$ A=8a k-3h^2, quad D=12a l-2h k, quad F=16a m-h l. $
One more elimination gives
$ L&=2k A^2-4a A F-3h A D+4a D^2, \
  N&=l A^2-3h A F+4a D F. $

#lead([Lemma 7.])[
At equality, $L>0$ and $r=-N/L$. For arbitrary $B$, equality holds exactly when this candidate belongs to $[q,1/2]$, has zero score and has value $G_c (q,r)=B$. Reject a vanishing denominator.
]

#proof[
With $C=6a r^2+3h r+k$ and $J=4a r+h$, expand around $r$,
$ P(b)=(b-r)^2[C+J(b-r)+a(b-r)^2]. $
The bracket is positive at both endpoints. Since $a<0$, concavity gives $C>0$. Substitution of $l=-4a r^3-3h r^2-2k r$ and $m=3a r^4+2h r^3+k r^2$ yields
$ L r+N=0, quad L=32a C^2(4a C-J^2)>0. $
This proves the formula. Conversely a candidate passing the three tests equals the unique zero of the score, so the level is the maximum.
]

The algebra is a special case of polynomial remainder elimination [3]. The sign of $L$ avoids an ambiguous multiple-root branch. We evaluate the original score and gap after elimination.
#linebreak-section(9, [Finite decisions with rational data])
#set par(leading:7.5pt)

A physical band and time are given by rational numbers, with $T>0$. For a trial $d$ and an allowance $E>=0$, use $B=E Delta/(32T)$ and $q=min(2d,1/2)$.

#lead([Algorithm 1.])[
+ If $q=0$, compare zero with $B$. Otherwise test equality by Lemma 7.
+ Bracket $b_star (q)$ by $[l,r]$ starting at $[0,1/2]$. If $K(q,1/2)>=0$, set both endpoints to $1/2$.
+ At any step use
  $ L=G_c (q,l), quad U=L+q(1-q)(r-l)K(q,l). $
  Return a strict sign if $U<B$ or $B<L$.
+ Otherwise bisect. Keep the right half when the score at the midpoint is nonnegative and the left half otherwise. Repeat the preceding test.
]

#proof[
Section 5 gives $L<=M(q)<=U$. The width after $j$ subdivisions is at most $2^(-j-1)$. By Section 7, $U-L<=2^(-j) J(c,c,0)$. Unless equality has already been returned, this bound eventually falls below $abs(M(q)-B)$. All comparisons use only rational arithmetic.
]

== 9.1#h(.45em)Choosing a sensor tolerance

Test $d=1/4$ first. If it fails, Theorem 6 gives a largest admissible $d_star$. Apply the same exact decision at each midpoint of $[0,1/4]$. After $n$ subdivisions the lower endpoint is feasible, the upper endpoint is infeasible and the interval length is at most $1/(4 dot 2^n)$. The zero budget has $d_star=0$.

For $E>0$, a least passing nonnegative integer $j$ with $d=2^(-j)$ always exists by continuity at zero. Doubling a bound on the exponent and then searching the bracket finds this integer. The theorem excludes every coarser exponent even for a rule using the full raw vector and history.

== 9.2#h(.45em)A non-dyadic equality case

Take $ell=2$, $H=23057/121$, $T=1/128$ and $d=1/234$. Direct substitution gives
$ c=121/4563, quad q=1/117, quad b_star (q)=4/39, quad R(d)=2317651/219211200. $
The optimizer cannot equal $m/2^j$ for any natural numbers $m,j$, because $3$ does not divide $4 dot 2^j$. A loop waiting for equality at a dyadic split would miss it forever. Algorithm 1 recognizes this example immediately. The formal proof checks the root, the value and the returned equality sign.
#linebreak-section(10, [How much does direct heat design save?])
#set par(leading:7.5pt)

The earlier transfer [1, Corollary 6] used a fraction $0<xi<1$ and required uniform accuracy $xi^3/32$ for the normalized third moment. With $s=Delta xi/4$ and $B_0=ell+3$, its simultaneous energy target was
$ E_0 (xi)=frac(384 T s^3,B_0 (B_0+4s)(B_0+s)(B_0+3s)). $
A common denominator gives $E_0 (xi)=(32T/Delta) D_0 (c,xi)$ with
$ D_0 (c,xi)=f(c)+2f(c+3xi/4)-2f(c+xi/4)-f(c+xi) \
  =D(c,xi/2,1/2,xi/2). $
For $xi=1$ this formula gives $R(1/4)$.

#lead([Theorem 8.])[
For $T>0$ and $0<xi<1$, a unique largest admissible width $d_star$ exists for $E_0 (xi)$. If $c<=xi/8$, then
$ frac(xi,32)<d_star<frac(xi,4). $
For any tolerance $d_3$ meeting the previous moment requirement,
$ d_star>frac(d_3,8xi^2) $
on those bands. The improvement factor is unbounded over the family.
]

#proof[
The first expansion in Section 5 is strict for positive separation and interior split. Starting from $s=0$ and then increasing $s$ past $xi/2$ to $1-xi/2$ proves
$ 0<D_0 (c,xi)<G_c (xi/2,1/2)<=M(xi/2). $
Hence $0<E_0 (xi)<R(xi/4)$ and Theorem 6 applies.

For every admissible $q$ we have $M(q)<=L(c,q)$. To see this, write $G_c (q,b)=L(c,1)-L(u_b,q)-L(w_b,1-q)$. The second term being subtracted, $L(w_b,1-q)$, is at least $L(c+q,1-q)$ since $w_b<=c+q$. The first term being subtracted is nonnegative.

Set $q=xi/16$. The condition $c<=xi/8$ gives $2f(c+xi/4)<=f(c+q)$. Also $2f(c+3xi/4)>f(c+xi)$, hence $L(c,q)<D_0 (c,xi)$ and $R(xi/32)<E_0 (xi)$.

By [1, Theorem 1] the moment requirement forces $d_3<1/4$ and $d_3 (1-2d_3)/4<=xi^3/32$, so $d_3<=xi^3/4$. Combining gives the claimed factor. Finally choose $ell=2$, $H=2+40/xi$ and $T=1/128$. Then $c=xi/8$ and the factor grows without bound as $xi$ decreases to zero.
]

The comparison is with a sufficient transfer based on an intermediate moment. It does not describe a change in the optimal error for that moment itself.
#linebreak-section(11, [A factor of 64 in tolerance])
#set par(leading:7.5pt)

Return to the calibration problem of Figure 1. Choose $ell=2$, $H=130$, $T=1/128$ and $xi=1/16$. The span is $Delta=128$, the shift is $c=5/128$ and $R(d)=M(q)/512$. The two targets are
$ E_0=24/5005, quad xi^3/32=1/131072. $
These numbers allow a short proof without running either search.

== 11.1#h(.45em)A passing and a failing width

At $d=1/512$ we have $q=1/256$. The upper bound in Section 10 gives
$ R(1/512)<=frac(L(5/128,1/256),512)=1/220<24/5005. $
At $d=1/256$ use $q=1/128$ and the two pairs of Section 6 shown below. All entries in the table are normalized.

#tight[
#table(columns:(58pt,1.2fr,1.2fr,1fr),align:(left,left,left,left),
[Split $b$],[First triple $X$],[Second triple $Y$],[Shock half-gap],
[$1/2$],[$(0,129/256,255/256)$],[$(1/256,127/256,1)$],[$6644640/1476575177$],
[$1/8$],[$(0,135/1024,1023/1024)$],[$(7/1024,127/1024,1)$],[$191450976/27742094275$],
)
]
#caption([Table 1.])[In each row the physical shock half-difference equals $frac(G_c (1/128,b),512)$. Each pair admits its own common midpoint vector and identical history. The two rows need not agree in their observations.]

The first split was extremal for the cubic moment. Its shock half-gap is about $0.0045000$, below $24/5005 approx 0.0047952$. The second half-gap is about $0.0069011$, strictly above the target. Hence the second row rules out every estimator at $d=1/256$. The common report there is
$ V=(7/2048,131/1024,2047/2048). $
Each of these conclusions uses exact rational comparisons in the proof archive.

== 11.2#h(.45em)What the designer can change

By monotonicity the least passing exponent is nine. Substituting $d=2^(-15)$ and $2^(-14)$ in the third-moment criterion gives pass and fail respectively. The least passing exponent under that requirement is fifteen. Thus the two methods permit the following per-pressure absolute error limits.

#tight[
#table(columns:(1fr,104pt,131pt),align:(left,center,center),
[Required quantity],[Normalized error],[Pressure-ratio error],
[Third moment before transfer],[$1/32768$],[$1/256$],
[Six energy components directly],[$1/512$],[$1/4$],
)
]
#caption([Table 2.])[Multiply the normalized tolerance by $Delta=128$ to recover pressure-ratio units. Both comparisons use an exact first and second power sum. Neither assumes a reference solution.]
#linebreak-section(12, [Reproducing the decisions])
#set par(leading:7.5pt)

After setup, run `python3 verify.py median-heat --keep` and start `python3 run.py median-heat`. The next queries request the fractional design, two decisions around its least exponent, an interval for the exact largest width after fifteen subdivisions, and the interior equality of Section 9.

```
fraction 2 130 1/128 1/16
probe 2 130 1/128 1/512 24/5005
probe 2 130 1/128 1/256 24/5005
width 2 130 1/128 24/5005 15
probe 2 23057/121 1/128 1/234 2317651/219211200
```
The replies are
```
ok 24/5005 9 1/512 minimum
ok lt true
ok gt false
ok 21/8192 337/131072 1/131072
ok eq true
```

The width reply gives a passing lower endpoint, a failing upper endpoint and the difference. Thus the largest continuous tolerance is strictly between $0.0025634$ and $0.0025712$. The risk comparison uses the order of $R(d)$ relative to $E$. Equality counts as feasible.

== 12.1#h(.45em)An independent polynomial calculation

For independent verification we use the affine triples in Section 6 and work with the original physical formula. For each candidate split $b$ multiply
$ 2E-4T[sum_(p in X^p) frac((p-1)^2,p+3)-sum_(p in Y^p) frac((p-1)^2,p+3)] $
by the product of all six factors $p+3$. Here the superscript denotes the physical lists, with repetitions counted. For $q>0$ and $E>0$ the resulting polynomial is positive at $0$ and $1$. By Section 5 the number of distinct roots in the interval is zero, one or two according as $R(d)<E$, $R(d)=E$ or $R(d)>E$. The Python implementation counts roots using a rational Sturm sequence [4]. It handles zero cases directly.

For the interval outputs, the independent code differentiates the physical formula entry by entry and checks the resulting endpoints with the same root count. Of 1,115 distinct comparison problems, 1,005 used a Sturm count. The console returned all 957 expected responses. These include four rational interior tangencies and perturbations of each target by $plus.minus 10^(-36)$, nine broad bands, and thirty invalid inputs.

The scripts use exact rational arithmetic for these checks. The plotted curve in Figure 1 uses floating point only for illustration.
#linebreak-section(13, [Independent checks and formal coverage])
#set par(leading:7.5pt)

== 13.1#h(.45em)Testing the data compression

On the lattice of step $1/64$, all 47,905 sorted triples form 36,328 groups indexed by the first two sums. There are 13,726 distinct unordered pairs within groups. In each, the first and last displacements add in absolute value to the median displacement. Among the candidate ranges indexed by their first and last medians, 2,149 contained at least three possibilities. A common synthetic vector worked for each entire range.

We evaluated shock heat and compression work separately in three physical pressure bands. For all 65 lattice tolerances $j/128$, $j=0,dots,64$, the largest observed half-gap never exceeded the continuous maximum. All three bands attained equality at saturation.

A second enumeration retained all permutations. It used 343 true triples and 343 raw vectors on the lattice of step $1/6$, across seven tolerances. Out of 823,543 tests, grouping compatible inputs by the two sums and the vector gave 118,833 nonempty cases, counting tolerances separately. In 378 of these cases the vector reduced the conditional heat range compared with its median alone. The worst conditional diameter over all data remained identical at every tolerance.

== 13.2#h(.45em)Lean entry points

The modules below have prefix `MedianHeat`. The record for this paper lists all source declarations corresponding to the results.

#tight[
#table(columns:(95pt,134pt,1fr),align:(left,left,left),
[Result],[Module suffixes],[Entry points],
[Theorem 1],[`Minimax`, `Joint`],[`minimax`, `upper`, `closed_sum`],
[Theorem 2],[`Ordering`, `Decision`],[`movement`, `decision_equivalence`],
[Lemma 3],[`Expansion`, `Strict`],[`fill`, `extend_strict`],
[Lemmas 4–5],[`Root`, `Peak`],[`single_root`, `fixed_optimum`, `peak_strict`],
[Lower pair],[`Witness`, `Lower`],[`common_reports`, `forced`],
[Theorem 6],[`Threshold`, `Packet`],[`width_exists`, `largest_width`],
[Lemma 7],[`Eliminate`, `Contact`],[`repeated`, `contact_iff`],
[Algorithm 1],[`Compare`, `Plan`, `Precision`],[`result_spec`, `decision`, `optimal_design`],
[Theorem 8],[`Gain`, `Family`],[`factor_gain`, `unbounded_gain`],
[Examples],[`Equality`, `Example`],[`equality_sign`, `sample_minimum`, `sample_old`],
)
]

Lean 4.19.0 and pinned mathlib are used at trust level zero with warnings as errors, axiom checks and kernel replay. The proofs cover the statements and pure rational calculations in the declarations. In Lemma 4 the archive proves uniqueness of the score root and optimality there. Uniqueness of the maximizer for positive separation is a paper corollary via the strict score and secant bounds. It does not verify the prose, input parser, plots or independent Python program.
#linebreak-section(14, [Prior work and scope])
#set par(leading:7.5pt)

Working Paper 09 [1] solved the third-moment problem for the same observations. The present target depends on a shifted reciprocal sum. Sharma [5, Corollary 1] gives inequalities connecting arithmetic and harmonic means and variance on a positive interval. Our extremal problem also specifies three equally weighted entries and a common noisy report. Kraus, Vassilevski and Zikatanov [6, Section 2] study the best polynomial approximation of a reciprocal. Our decision class includes arbitrary nonlinear rules using the two exact power sums.

The pair construction has a familiar algebraic background. Matching the first two power sums of triples makes the associated monic cubics differ only by a constant. This is the three-entry instance of the algebra behind ideal Prouhet–Tarry–Escott pairs [7, Section 2.1]. Here the pressure locations are real and the objective includes both a distance constraint and a reciprocal gap.

Indistinguishable inputs and centers of feasible sets are classical tools of optimal recovery [2]. Foucart [8] studies optimal estimation of nonlinear quantities, including order statistics of linear functionals on convex models. In Theorem 2 the median is the input. The answer space and symmetric success predicate are arbitrary. The comparison holds uniformly over observations and the exact-moment sets need not be convex.

Our proposed contributions for review are the symmetric decision equivalence for triples, the exact finite-tolerance heat formula, the equality decision in this setting, and the unbounded gain over a specified intermediate accuracy requirement. Searches on finite moment problems, order statistics, harmonic means, extremal reciprocal sums and optimal recovery have not established historical priority.

The result assumes exact lower sums and the prescribed train and projection. It does not address general three-dimensional vortex interactions, arbitrary solid constitutive laws, uncertain lower moments, or local temperature errors. An AI coding assistant contributed to the mathematics, proofs, implementation and writing. This working paper has not been peer reviewed.

== References

#tight[
#ref(1)[KASUMI Working Paper 09 (2026). #emph[Minimax recovery of the third moment from two sums and a noisy median.] This collection.]
#ref(2)[M. Ettehad and S. Foucart (2020). Instances of computational optimal recovery. Dealing with observation errors. #link("https://arxiv.org/pdf/2004.00192")[arXiv:2004.00192], Section 1.]
#ref(3)[C. D’Andrea, T. Krick, A. Szanto and M. Valdettaro (2018). Closed formula for univariate subresultants in multiple roots. #link("https://arxiv.org/pdf/1612.05160")[arXiv:1612.05160], version 3.]
#ref(4)[P. Pébay, J. M. Rojas and D. C. Thompson (2022). Sturm’s theorem with endpoints. #link("https://arxiv.org/pdf/2208.07904")[arXiv:2208.07904], Theorem 1.2.]
#ref(5)[R. Sharma (2008). #link("https://files.ele-math.com/articles/jmi-02-11.pdf")[Some more inequalities for arithmetic mean, harmonic mean and variance]. #emph[J. Math. Inequal.] 2, 109–114.]
#ref(6)[J. K. Kraus, P. S. Vassilevski and L. T. Zikatanov. Polynomial of best uniform approximation to $x^(-1)$ and smoothing in two-level methods. #link("https://arxiv.org/pdf/1002.1859")[arXiv:1002.1859].]
#ref(7)[P. Borwein, P. Lišonek and C. Percival (2003). #link("https://www.daemonology.net/papers/pte.pdf")[Computational investigations of the Prouhet–Tarry–Escott problem]. #emph[Math. Comp.] 72, 2063–2070.]
#ref(8)[S. Foucart. #link("https://foucart.github.io/publi/OR_NonlinearQ_v3.pdf")[Optimal algorithms for nonlinear estimation with convex models]. Manuscript, Section 2.]
]
