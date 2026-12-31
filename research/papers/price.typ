#import "style.typ": *
#show: paper.with(
  id: "WP 39",
  title: "Can a heat estimate reach its bound?",
  short: "Signed certificates for interval measurements",
  date: "30 December 2026",
)
#let tbl(cols,..xs) = tight(table(columns:cols,inset:(x:5pt,y:5pt),..xs))
#let sc(n,title) = linebreak-section(str(n),title)
#set text(size:12.4pt)
#set par(leading:8.6pt,spacing:12.5pt)
#show math.equation: set text(size:12.1pt)
#show math.equation.where(block:true): set block(above:11pt,below:11pt)
#let sources = (
  "https://link.springer.com/article/10.1007/BF01386090",
  "https://arxiv.org/abs/1405.7675",
  "https://arxiv.org/abs/1802.09872",
  "https://arxiv.org/abs/1706.10269",
  "https://isa-afp.org/entries/Farkas.html",
  "https://arxiv.org/abs/2409.08119",
  "https://epubs.siam.org/doi/abs/10.1137/1012015",
  "https://arxiv.org/abs/2004.00192",
)
#let cite(n) = link(sources.at(n - 1), "[" + str(n) + "]")
#let bib(n,author,title,wherein) = ref(n,[#author #link(sources.at(n - 1),title). #wherein])

#label[Abstract] \
Measured heat totals constrain several nonnegative contributions. Some must be strictly positive. With interval coefficients a reported upper bound may be sharp yet impossible to reach. For a finite observation table we give a complete test with one signed weight per reading. An optimal set of weights can prove exclusion of the endpoint by a single strict comparison. Attainment requires every optimal set of weights to have zero residual on all required coordinates. We derive the exact scalar minimax error, including the cost of changing the centre. Lean verifies the results over linearly ordered fields. For rational tables, rational witnesses suffice even when the unknowns and the proposed error bound are real.

= 1#h(.65em)Two positive contributions

Suppose $x,z>0$. An exact total gives $x+z=1$. A second instrument reports $x=1/2 plus.minus 1/2$. The possible values of $x$ form the open interval $(0,1)$. The estimate $1/2$ needs an error allowance of $1/2$, although no individual state realizes that error.

#{
  let X(u) = 27pt + 398pt*u
  box(width:100%,height:86pt)[
    #place(top+left,dx:X(0),dy:8pt,text(fill:grey,size:10pt)[Possible heat $x$])
    #place(top+left,dx:X(.5)-24pt,dy:8pt,head[Centre])
    #place(top+left,line(start:(X(0),41pt),end:(X(1),41pt),stroke:2.4pt+teal))
    #for (u,l) in ((0,[0]),(.5,[$1/2$]),(1,[1])) {
      place(top+left,dx:X(u)-4.4pt,dy:36.6pt,circle(radius:4.4pt,fill:if u==.5 {teal} else {white},stroke:1.6pt+teal))
      place(top+left,dx:X(u)-9pt,dy:54pt,box(width:18pt,align(center,l)))
    }
  ]
}
#caption[Figure 1.][Every smaller radius misses an allowed heat. The two hollow circles denote excluded values.]

Two proofs of the same bound $x<=1$ have different uses. The second instrument directly bounds $x$ by 1. The total also bounds $x$ by 1, with the positive amount $z$ left over. Only the latter proof directly certifies $x<1$.

#lead[Question.][If a sharp endpoint is absent, must some optimal combination of the readings reveal a positive residual on a required coordinate? Theorem 6 gives an affirmative answer, including for intervals and redundant measurements.]

We separate the mathematical certificate from its use in a gas, liquid and solid balance. The application on page 11 explains why one transformed heat coordinate can be zero. Each test is conditional on the observed table. We make no assumption about a noise distribution or the availability of a reference solution.

#sc(2,"What the intervals mean")

Let $K$ be a linearly ordered field. Let $I$ index finitely many readings and $J$ finitely many state coordinates. All inequalities between vectors are componentwise. Choose $d in K^J$ with $d>=0$ and require
$ x in P_d quad <=> quad x>=0 " and " (d_j>0 => x_j>0) " for every " j. $
Only the support of $d$ matters. Its magnitude sets no positive lower bound.

Reading $i$ has centre $y_i$ and absolute allowance $r_i>=0$. Its row $A_i$ lies between given vectors $l_i<=h_i$. Write $A in [l,h]$ for this product of intervals. We ask which $x in P_d$ satisfy $abs(A_i dot x-y_i)<=r_i$ simultaneously.

#tbl((1.4fr,1.1fr,1.1fr,1.3fr), [Set], [Upper test], [Lower test], [Meaning],
 [Outer $F_d$], [$l_i dot x<= y_i+r_i$], [$h_i dot x>=y_i-r_i$], [Some $A$ works],
 [Inner $G_d$], [$h_i dot x<= y_i+r_i$], [$l_i dot x>=y_i-r_i$], [Every $A$ works])
#caption[Table 1.][Both tests apply to every row of one state. $F_0$ denotes the same outer constraints with all sign requirements relaxed to nonnegativity.]

#lead[Lemma 1.][For each $x in P_d$ the meanings in Table 1 are exact. In the inner test the same state must work for all choices of the coefficients.]

#proof[Monotonicity in the coefficients follows from $x>=0$. This proves the inner assertion by using the two endpoint matrices, and proves necessity for the outer one. Conversely put $p=l_i dot x$, $q=h_i dot x$ and $s=y_i-r_i$. If $p>=s$ use $l_i$. Otherwise $p<s<=q$, and the row
$ l_i + (s-p)/(q-p) (h_i-l_i) $
produces $s$. The factor is in $[0,1]$. Choose each row independently.]

== Scope of the compatibility test

The outer test is the nonnegative case of interval compatibility #cite(1). The quantifiers follow the distinction between possible and guaranteed satisfaction of interval constraints #cite(2). Dependencies matter #cite(3). If several entries must arise from a common material parameter, the first row of Table 1 may admit spurious states. The second remains sufficient for every such parameter. With exact coefficient rows the two tests coincide, even for zero measurement allowance and a set confined to a lower-dimensional face.

#sc(3,"A signed weight for each instrument")

For $w in K^I$ define a vector $k(w)$ and a scalar $C(w)$ by
$ k_j (w) = sum_i min(w_i l_(i j), w_i h_(i j)), quad
  C(w) = sum_i (w_i y_i + abs(w_i) r_i). $
For $x in F_0$, multiplying the upper test by a positive weight or the lower test by a negative one gives
$ k(w) dot x <= C(w). $
In particular, if $k(w)>=u$, the vector $w$ proves the bound $u dot x <= C(w)$ for every allowed state. We call $C(w)$ the price of this proof.

#lead[Theorem 2.][The outer set is empty if and only if some $w$ satisfies
$ k(w)>=0, quad C(w)<=0, quad C(w)< d dot k(w). $
If $F_d$ is nonempty, the following are necessary and sufficient tests. Each row asks for its own $w$ with $k(w)>=u$.]

#tbl((1.8fr,2.5fr),[Claim for every $x in F_d$],[Further conditions on $w$],
 [$u dot x <= B$],[$C(w)<=B$],
 [$u dot x < B$],[$C(w)<=B$ and $C(w)< B + d dot (k(w)-u)$])
#caption[Table 2.][The empty-set test and the strict upper test both admit equality in the weak price comparison. Strictness then comes from a required positive coordinate.]

#proof[For sufficiency, the weak bound was proved above. If $C(w)=B$ in the strict test, one coordinate has $d_j>0$ and $k_j (w)>u_j$. Thus $u dot x<k(w) dot x$ on $F_d$. The empty-set test uses the same argument with $u=0$ and $B=0$. Necessity follows from Lemmas 3 and 4 for emptiness and strict bounds, and Theorem 5 for weak bounds.]

The two price comparisons have different jobs. For $d=0$ the extra comparison simply requires a strict price improvement. For $d!=0$ a positive residual on an optional coordinate cannot settle equality. The example on page 1 has $d=(1,1)$. Weights $(0,1)$ and $(1,0)$ both cost 1. Of these two, only $(1,0)$ leaves a positive residual on $z$.

== Example with a zero price

Suppose $x,z>0$ and the only instrument reads $x+z=0$ exactly. The weight $1$ gives $k=(1,1)$ and $C=0$. No negative price is available, yet the readings are impossible. With both coordinates allowed to vanish, the same table instead has the solution $(0,0)$.

#sc(4,"From weak inequalities to strict signs")

Use matrix notation $M x<=g$ with one row per inequality. For the outer set the paired rows and their right sides are
$ (l_i, y_i+r_i), quad (-h_i, r_i-y_i). $
We recall the finite alternative in the form used here. There is a nonnegative solution of $M x<=g$ if and only if
$ v>=0, quad M^top v>=0 quad => quad v dot g >= 0. $

#proof[The forward direction follows by summing rows. For the converse, eliminate one nonnegative variable $s$. After fixing the others its constraints are $a_i s<=b_i$, where $b_i$ is the residual. Retain $b_k>=0$ when $a_k>=0$ and impose $a_k b_i-a_i b_k>=0$ when $a_i<0<=a_k$. Each reduced row comes from nonnegative multipliers with a nonnegative coefficient of $s$. Thus every dual test on the reduced system lifts to one on the original. By induction the reduced system has a solution. The base case with no variables follows by testing the individual rows. Restore
$ s=max ( {0} union {b_i/a_i : a_i<0} ). $
All lower constraints hold by construction. The retained rows and pair comparisons give each upper constraint, including rows with $a_k=0$.]

#lead[Lemma 3.][For $d>=0$ the system $x in P_d$, $M x<=g$ is infeasible exactly when some $v>=0$ satisfies
$ M^top v>=0, quad v dot g<=0, quad v dot g<d dot (M^top v). $]

#proof[Replace the system by the weak inequalities
$ s>=0, quad p>=0, quad M p - s g <= g - M d. $
Given $x$, choose $s>=0$ large enough that $(1+s)x>=d$, and let $p=(1+s)x-d$. Finiteness and the required signs suffice. Conversely recover $x=(p+d)/(1+s)$. Apply the finite alternative to the augmented matrix. Its final column $-g$ gives the middle inequality.]

Proof assistants already support several approaches to linear duality, including verified simplex in Coq #cite(4), the Farkas and Motzkin alternatives in Isabelle/HOL #cite(5) and ordered-field duality in Lean #cite(6). This proof uses elimination so the same argument works over the rationals and the field of the physical unknowns.

#sc(5,"Compressing the rows without losing strictness")

Write $alpha_i,beta_i>=0$ for the two multipliers on reading $i$ and put $w_i=alpha_i-beta_i$. For any component with $l<=h$, comparison of the two signs gives
$ alpha_i l - beta_i h <= min(w_i l,w_i h). $
The contribution of the two multipliers to the right side is at least the signed contribution because
$ w_i y_i + abs(w_i) r_i <= alpha_i (y_i+r_i)+beta_i (r_i-y_i). $
Conversely, taking $alpha_i=max(w_i,0)$ and $beta_i=max(-w_i,0)$ gives equality in both comparisons. Compression can only increase the coefficient vector and decrease its price. It therefore preserves the strict test in Lemma 3, which proves the emptiness claim of Theorem 2.

#lead[Lemma 4.][Suppose $F_d$ is nonempty. Every $x in F_d$ has $u dot x < B$ if and only if the second row of Table 2 admits a witness.]

#proof[Add the row $-u dot x<=-B$. A strict bound says precisely that the augmented system has no solution. By Lemma 3 there are nonnegative multipliers $v$ on the original rows and $t$ on the new row with
$ M^top v>=t u, quad v dot g<=t B, $
$ v dot g-t B < d dot (M^top v-t u). $
If $t=0$, Lemma 3 would already exclude $F_d$. Hence $t>0$. Divide by $t$ and compress the original multipliers as above. This gives the strict test. Its converse follows from the signed upper bound on page 3.]

== Why the coefficient order matters

The proof uses $l<=h$ in the compression step. Swapping them gives a valid description of the inner set, but the signed outer test need not apply to that swapped description. For the inner set one may retain both inequalities and use Lemma 3 directly. On page 10 the inner set is empty while the outer set is nonempty. Rejection in the inner test alone would discard valid readings.

#sc(6,"A matching state or an improving direction")

A closed candidate $p$ obeys $p>=0$ and $M p<=g$. A direction $z$ improves $u$ when
$ z>=0, quad M z<=0, quad u dot z>0. $
For every $x in F_d$, $x+t z$ remains in $F_d$ for $t>=0$. Its objective exceeds any proposed bound for a sufficiently large $t$ in the field.

#lead[Theorem 5.][Assume $F_d$ is nonempty. Exactly one of the following holds.
+ There is an improving direction.
+ There is a match, consisting of $p in F_0$ and $w$ with $k(w)>=u$ and $u dot p=C(w)$.

In the second case this common value is the least upper bound of $u dot x$ on $F_d$.]

#proof[The two outcomes are incompatible by the signed inequality. Assume there is no improving direction. Seek $p,v>=0$ simultaneously under
$ M p<=g, quad -M^top v<=-u, quad -u dot p + g dot v<=0. $
The finite alternative requires, for all $q,z,t>=0$ with $M^top q>=t u$ and $M z<=t g$, that $u dot z<= q dot g$. If $t>0$, combine the two inequalities to get
$ t u dot z <= q dot (M z) <= t q dot g. $
If $t=0$, absence of an improving direction implies $u dot z<=0$. Feasibility implies $q dot g>=0$. The simultaneous system therefore has a solution. Weak duality forces $u dot p=v dot g$. Compressing $v$ gives a price at most $v dot g$ and at least $u dot p$, hence a match.

If $T<u dot p$ and every permitted value were at most $T$, use Lemma 4 at $B=(T+u dot p)/2$. Its signed bound also holds weakly at $p$, contradicting $B<u dot p$. Thus every smaller bound fails on $F_d$.]

== Witness size and the unbounded case

Consequently any weak upper bound $B$ on $F_d$ yields a match of price at most $B$. This proves the final necessity in Theorem 2, and establishes existence without requiring that the state space be bounded. One side uses $abs(I)$ weights and $abs(J)$ candidate coordinates. This count says nothing about the bit lengths of rational witnesses.

For instance, with two positive coordinates and the sole reading $x=1$, the direction $(0,1)$ proves that the second coordinate has no finite upper bound. The first coordinate still has a match with price 1. A missing column need not invalidate every reported quantity.

#sc(7,"Which endpoints belong to the range?")

Fix $u$ and define $V(u)={u dot x : x in F_d}$. The set $V(u)$ is an interval in the order of $K$. For values $s<t$ the fraction $(q-s)/(t-s)$ gives a convex combination of the two states at any level $q in [s,t]$. The row inequalities and required signs survive this combination.

Assume $F_d$ is nonempty. If $q$ is absent, all values lie strictly on one side of $q$. Theorem 2 tests this with $u,B=q$ or $-u,B=-q$. An equivalent primal test appends both rows $u dot x<=q$ and $-u dot x<=-q$ and asks for feasibility with the original signs. One can therefore verify a claim about a single rational level without first computing either extremum.

#lead[Theorem 6.][Assume $F_d$ is nonempty and let $B$ be the least upper bound of $V(u)$. Then $B$ is excluded precisely when
$ exists w, quad k(w)>=u, quad C(w)=B, quad
  exists j, quad d_j>0 " and " k_j (w)>u_j. $
Equivalently the endpoint is attained if and only if every optimal $w$ satisfies $k_j (w)=u_j$ on every required coordinate.]

#proof[If the endpoint is excluded, all values are strictly below $B$. Theorem 2 supplies a price at most $B$. Any price is an upper bound, so this one equals $B$. The strict comparison becomes
$ sum_j d_j (k_j (w)-u_j)>0. $
Every summand is nonnegative. At least one must be positive, giving the claimed coordinate. Conversely such a coordinate forces strictness on every allowed state by the same signed inequality.]

== Interpreting a solver's single answer

The excess $k_j (w)-u_j$ is the dual slack of coordinate $j$. Its role is related to complementarity in linear programming #cite(7). The test needs just one favourable optimal vector to prove exclusion. A single optimal vector with zero slack on all required coordinates need not establish attainment. In Section 1 the weights $(0,1)$ do exactly that while $(1,0)$ prove exclusion. A permitted state at the proposed endpoint would settle attainment in a single check.

The same reasoning tests a lower endpoint by changing the sign of $u$. It handles singleton ranges as well. If both prices force a unique value and the table is feasible, every permitted state realizes it.

#sc(8,"The exact price of a scalar estimate")

Let $a<=b$ bound a target row $u$. Allow every $u in [a,b]$ for every $x in F_d$. For a chosen centre $c$ a radius $R$ is valid when
$ abs(u dot x-c)<=R quad "for all such pairs " (u,x). $
By Lemma 1 this includes every choice of measurement matrix and state consistent with the table. Setting $a=b$ recovers an exactly known target. This is a local worst-case question in optimal recovery #cite(8), with the table already fixed.

#lead[Theorem 7.][Assume $F_d$ is nonempty. A valid radius exists exactly when both $-a$ and $b$ have matches as in Theorem 5. Let $L$ be the price for $-a$ and $U$ that for $b$. Put
$ m=(U-L)/2, quad E=(U+L)/2. $
Then $E>=0$ and the exact criterion for every $c,R$ is
$ E+abs(c-m)<=R. $
Thus $m$ is the unique centre achieving the smallest radius $E$.]

#proof[As $x>=0$, the smallest and largest objective values at any one state are $a dot x$ and $b dot x$. Validity is equivalent to the two upper bounds
$ (-a) dot x<=R-c, quad b dot x <= R+c. $
A finite guarantee therefore rules out improving directions on both sides. Theorem 5 supplies the matches. Conversely they make the exact requirements $L<=R-c$ and $U<=R+c$. The greater of $L+c$ and $U-c$ is $E+abs(c-m)$. At any permitted state, $-L<=a dot x<=b dot x<=U$, so $E>=0$. If $R=E$, the comparison forces $c=m$.]

#caption[Sign convention.][The enclosing interval is $[-L,U]$. The price $L$ can be negative. Using $L$ as the left endpoint reverses the meaning of the lower certificate.]

Every smaller radius at a given centre fails for some allowed pair, even if neither endpoint is attained.

== Checking a guarantee without establishing optimality

For a safe allowance alone one can omit the two closed candidates. It suffices to show $k(v)>=-a$, $C(v)<=R-c$, $k(w)>=b$ and $C(w)<=R+c$. Theorem 2 makes these tests necessary as well. Thus one can verify a rounded estimate by comparing its centre and allowance with two signed sums. This does not establish that the true error ever reaches that allowance.

#sc(9,"Why rational witnesses suffice")

Suppose the interval endpoints, measurements, allowances and sign vector are rational. Give the same table to an arbitrary linearly ordered field $K$ by its canonical embedding of the rationals. A proposed threshold $B$, centre $c$ or allowance $R$ may be any element of $K$.

#lead[Theorem 8.][Feasibility is unchanged by the embedding. For a rational objective, membership of a rational level is unchanged. When $F_d$ is nonempty, a finite upper bound over $K$ implies a rational match with the same least upper bound in both fields. The common endpoint has the same attainment status in both fields.]

#proof[For any rational system, a rational feasible point lifts. Rational infeasibility supplies the separator of Lemma 3, whose finite comparisons are also valid in $K$. This proves descent without approximating an unknown state. Append the two level rows of Section 7 to obtain the membership assertion.

If the rational objective were unbounded over the rationals, Theorem 5 would give a rational improving direction. It lifts to $K$, where it can be scaled by any nonnegative element of $K$. This contradicts a bound there. Hence there is a rational match. The state, weights and exact equality lift, so Theorem 5 gives the same least upper bound over $K$. Apply the level assertion to that rational value.]

For the strict test at $B$, take the common optimum. If it lies strictly below $B$, the rational optimal weights suffice. If it equals $B$, strictness requires exclusion at a rational endpoint. Theorem 6 in the rationals gives a rational optimal vector with positive slack on a required coordinate. Its comparisons lift to $K$.

#lead[Corollary 9.][If $F_d$ is nonempty and a radius is valid over $K$ for rational table and target intervals, two rational matches give the exact formula of Theorem 7 over both fields, simultaneously for all proposed centres and radii.]

#proof[Apply Theorem 8 to $-a$ and $b$. The two matches and their signed prices satisfy Theorem 7 in each field.]

The argument needs neither completeness of $K$ nor density of the rationals in it. Comparing a rational price with an externally supplied threshold in $K$ still requires a sound interpretation of that threshold.

#sc(10,"An interval example with a shared gain")

Two positive heats $x,z$ obey
$ x+z=3, quad 1<=alpha x<=3/2, quad 1<=alpha<=2. $
The second row therefore uses $y_2=5/4$, $r_2=1/4$. A target $beta x-z$ has coefficient $1<=beta<=2$. Under the product assumption the target gain $beta$ may be chosen independently of $alpha$.

The outer set requires $1/2<=x<=3/2$ with $z=3-x$. In contrast, a state working at every $alpha$ would require both $x>=1$ and $2x<=3/2$. Thus the inner set is empty. The outer set contains the two states below.

#tbl((1.2fr,1.2fr,1fr,1fr,.65fr),[Objective], [State $(x,z)$], [$w$], [$k(w)$], [$C(w)$],
  [$-x+z$], [$(1/2,5/2)$], [$(1,-1)$], [$(-1,1)$], [$2$],
  [$2x-z$], [$(3/2,3/2)$], [$(-1,3)$], [$(2,-1)$], [$3/2$])
#caption[Table 3.][Both rows are matches. In particular the negative weight on the second measurement uses its upper coefficient 2 in the first row.]

For the first match $C=3-5/4+1/4=2$. For the second match $C=-3+3(5/4+1/4)=3/2$. This checks both objectives with signed arithmetic and the same two original observations.

The lower target value is $-2$, with $alpha=2$, $beta=1$. The upper value is $3/2$, with $alpha=1$, $beta=2$. The minimax centre is $-1/4$ with radius $7/4$. Reporting zero adds $1/4$ to that radius.

== When the two gains are identical

Now impose $beta=alpha$. The actual target becomes $alpha x+x-3$. Its extrema are $-3/2$ and 0, since $alpha x$ and $x$ simultaneously reach their respective lower bounds at $(alpha,x)=(2,1/2)$ and upper bounds at $(1,3/2)$. This gives centre $-3/4$ and radius $3/4$.

#{
  let X(a)=112pt+(a + 2)*83pt
  box(width:100%,height:81pt)[
    #for (i,name,a,b,col) in ((0,"Independent",-2,1.5,teal),(1,"Shared",-1.5,0,rust)) {
      let Y=12pt+i*35pt
      place(top+left,dy:Y - 5pt,text(size:10pt,weight:"bold",fill:col,name))
      place(top+left,line(start:(X(a),Y),end:(X(b),Y),stroke:2pt+col))
      for (v,s) in ((a,if i==0 {[$-2$]} else {[$-3/2$]}),(b,if i==0 {[$3/2$]} else {[$0$]})) {
        place(top+left,dx:X(v)-3pt,dy:Y - 3pt,circle(radius:3pt,fill:col))
        place(top+left,dx:X(v)-18pt,dy:Y + 6pt,box(width:36pt,align(center,text(size:10pt,s))))
      }
    }
  ]
}
#caption[Figure 2.][Target intervals on the same scale. The product guarantee remains valid under the additional equality, but its optimality need not transfer.]

#sc(11,"Why the distinction matters for five heats")

In the application of WP 40, $H,D,F,S,L$ denote shock, drag, liquid viscosity, solid viscosity and slip heating. Here $L$ denotes slip heat alone. The admissible family has $H,D,F,L>0$ and $7F<=2S$, $S<7F$. Use the coordinates
$ x=(H,D,u,v,L), quad u=2S-7F, quad v=7F-S. $
The inverse gives $F=(u+2v)/7$, $S=u+v$. The required sign vector is $d=(1,1,0,1,1)$. Both viscosities can heat the material even when $u=0$.

== A single exact reading

Suppose a hypothetical instrument gives $S=1$. Then $0<v<=1$ and $F=(1+v)/7$. The attainable liquid heat range is $(1/7,2/7]$. To see the two different endpoint tests, restrict the table to the $u,v$ columns. The omitted positive coordinates are arbitrary and have zero cost.

#tbl((.9fr,.88fr,1.1fr,1.3fr,1.3fr), [Objective], [Weight], [Closed state], [Dual slack], [Endpoint for $F$],
 [$-F$], [$-1/7$], [$(1,0)$], [$(0,1/7)$], [$1/7$ excluded],
 [$F$], [$2/7$], [$(0,1)$], [$(1/7,0)$], [$2/7$ attained])
#caption[Table 4.][The first positive slack falls on a mandatory coordinate, the second on an optional coordinate. The state in the last row is itself admissible.]

The centre $3/14$ needs radius $1/14$. Declaring $u>0$ would incorrectly exclude the upper endpoint. Relaxing $v>0$ to $v>=0$ would incorrectly include the lower one. Neither mistake changes the minimax radius, so checking that radius alone misses both mistakes.

== From an interval calculation to a physical claim

WP 40 verifies the coefficient bounds for actual thermal readings and comparison calculations. It calls #mono[rational_price] on the outer table. To establish a lower bound for a family with shared parameters it also constructs physical trials using inner data. The variables and assumptions here are those of the specified family. The present algebra alone cannot certify that any state solves a three-dimensional coupled flow problem. It gives no error estimate on unobserved field values and no model discrepancy allowance.

#caption[Implementation.][The files #mono[ImpactHullChart] and #mono[ImpactHullPrice] in WP 40 provide the change of variables and the transfer to the physical output row. The exact condition for zero coefficient width is in #mono[ImpactHullExact]. No sensor isolating $S$ is assumed to be available in the application.]

#set text(size:12pt)
#set par(leading:7.4pt,spacing:10pt)
#sc(12,"Formal record and related work")

The proof files use #mono[Kasumi.Impact.Cone] and its namespace #mono[Price]. The record maps each named lemma to an anchor in #mono[records/price/claims.tsv]. The file prefix in Table 5 is #mono[ImpactCone]. Lean places the variable index before the row index, so #mono[A j i] denotes the coefficient of variable $j$ in reading $i$.

#tbl((1.45fr,2.2fr,2.05fr),[Result],[File suffix],[Lean declaration],
 [Lemma 1],[Interpolation],[#mono[existence], #mono[robust]],
 [Theorem 2],[Signed, PriceBounds],[#mono[signed_iff], #mono[strict_upper_iff]],
 [Lemmas 3, 4],[Strict, PriceNormalize],[#mono[strict_iff], #mono[raw_strict_iff]],
 [Theorem 5],[PriceBounds, PriceWitness],[#mono[unbounded_iff], #mono[match_iff]],
 [Theorem 6],[PriceAttain],[#mono[unattained_iff], #mono[attained_iff]],
 [Theorem 7],[PriceCenter, PriceWitness],[#mono[minimax], #mono[paired]],
 [Theorem 8],[PriceRational],[#mono[rational_lub_iff]],
 [Corollary 9],[Price],[#mono[rational_minimax]])
#caption[Table 5.][The imported #mono[ImpactBracket] supplies rational interval arithmetic, including division with a zero test and outward rounding with total width increase below $2/2^p$ for precision $p$. The numerical examples on pages 1, 10 and 11 are hand calculations.]

#tight[
From the repository root use the Lean 4.19.0 environment in #mono[research/README.md]. Run the following commands to list the dependencies and recheck the proofs.

#raw("cd research\npython3 -B verify.py price --list\npython3 -B verify.py price",block:true)

The recorded audit covers 34 modules, 145 named lemmas and theorems, and 242 kernel theorem checks including generated declarations. The only reported axioms are #mono[propext], #mono[Classical.choice] and #mono[Quot.sound]. This proof verifies mathematical conditions on the evidence. It supplies no verified implementation of simplex or time bound on finding the evidence.
]
== Related work and references

#tight[
The interval and duality results below provide the background for this work. Our focus is a single checkable description of rejection, exclusion at equality, and the exact price of a reported centre on the same table. We make no priority claim.

#bib(1)[W. Oettli and W. Prager.][Compatibility of approximate solution of linear equations with given error bounds for coefficients and right-hand sides][_Numerische Mathematik_ 6, 405–409, 1964.]
#bib(2)[M. Hladík.][AE solutions and AE solvability to general interval linear systems][arXiv 1405.7675, 2014.]
#bib(3)[E. Garajová, M. Hladík and M. Rada.][Interval linear programming under transformations. Optimal solutions and optimal value range][_Central European Journal of Operations Research_ 27, 601–614, 2019.]
#bib(4)[X. Allamigeon and R. D. Katz.][A formalization of convex polyhedra based on the simplex method][arXiv 1706.10269, revision 2018.]
#bib(5)[R. Bottesch, M. W. Haslbeck and R. Thiemann.][Farkas' lemma and Motzkin's transposition theorem][_Archive of Formal Proofs_, 2019.]
#bib(6)[M. Dvorak and V. Kolmogorov.][Duality theory in linear optimization and its extensions, formally verified][_Annals of Formalized Mathematics_ 2, 2026.]
#bib(7)[A. C. Williams.][Complementarity theorems for linear programming][_SIAM Review_ 12(1), 1970.]
#bib(8)[M. Ettehad and S. Foucart.][Instances of computational optimal recovery. Dealing with observation errors][arXiv 2004.00192, 2020.]
]
