#import "style.typ": *
#show: paper.with(
  id:"WP 02",
  title:"How many pressure readings must be kept? A degree-six threshold for shock heating",
  short:"Conditional recovery from translated moments",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
Suppose $N$ unresolved pressure ratios are observed through their first $N-1$ exact moments and a list of noisy translated power sums. After seeing the readings, how many of the original additional measurements suffice to preserve all consistent pressures? Uniformly over $N>=2$, none are needed up to degree one and two suffice through degree five. At degree six there is no finite bound. The same threshold holds for a weaker requirement. Even when all six energy contributions are determined exactly, keeping their worst error below $1/20000$ may require every reading. The obstruction uses three pressures, one fixed history, a common positive noise width, one time and distinct rational origins in a short interval. We also give a terminating rational procedure to compare the optimal conditional error with a prescribed threshold, including equality. The proofs and a runnable implementation are supplied in Lean.
]
#mini[Keywords #h(5pt) Bounded errors · Power sums · Real-rooted polynomials · Optimal recovery · Shock heating]

= 1#h(.65em)The question after measurement

Consider local effective pressure ratios $p_i in [a,b]$, with $1<a<=b$. The number $N>=2$ is known. We distinguish the *history*, retained in all cases, from the *record*, which may be thinned. The history determines the power sums $P_j=sum_i p_i^j$ through $j=N-1$. A record is a finite list of constraints
$ abs(sum_(i=1)^N (p_i-o)^k-y) <= e, quad k in NN, quad e>=0. $
The origin $o$, reading $y$ and error bound $e$ are rational. The unknown pressures are real. A record is consistent when at least one pressure vector meets all the constraints and the history. Each retained entry keeps its original origin, degree, reading, time and error.

#lead([Theorem 1.])[
For a consistent record with degrees at most $K$, the least uniform upper bound on the number of additional entries needed to preserve the full set of pressure vectors is
#v(3pt)
#align(center,table(columns:(119pt,93pt,132pt),align:(center,center,center),
[Maximum degree],[Entries needed],[Witness],
[$0$ or $1$],[0],[Known from history],
[$2$ through $5$],[2],[Two pressures],
[$6$ or more],[Unbounded],[Three pressures],
))
]

The bound is on the number of unchanged entries selected *after* their values have been observed. There is no bound here on acquisition cost, no choice of two instruments in advance and no lower bound on memory if one may encode new numbers.

The first surprise is that one real parameter describes all remaining pressure ambiguity. The second is that a single parameter can still require arbitrarily many original readings. Sections 2–5 explain this distinction and prove Theorem 1 alongside the quantitative version for heat. Sections 6–9 give algorithms and tests of the reconstruction. Appendices A–C treat the extra cost of requiring the reported six entries to come from a single compatible flow, and give an exact comparison method.

#linebreak-section(2, [One scalar controls the heating uncertainty])

== 2.1#h(.45em)Observation model

We use the opposed planar shocks in KASUMI WP 01, Section 5. Each of $N$ tiles carries one effective pressure ratio, with three continua of adiabatic exponent two, slip, transverse shear and pressure shifts. The solid phase is an isotropic fluidized continuum. The observation and evaluation times belong to $[0,T]$, where
$ T = 1/(32(1+(a+3)/(2(a-1)))), quad ell(s)=T+s/2. $
At a known time $s$, the history of integrated pressure observables satisfies
$ M_0=4N, quad M_j-M_(j-1)=2ell(s)(P_j+3P_(j-1)), quad 1<=j<=N-1. $
The input includes $M_0,...,M_(N-1)$ exactly. Starting from $P_0=N$, the triangular equations determine every required power sum. An additional translated reading at time $tau$ is calibrated by dividing the physical observable by $2ell(tau)$. Its error bound is given *after* this calibration. All data except the hidden pressures are rational. We impose no probability law on the errors.

== 2.2#h(.45em)Remaining degree of freedom

Write $lambda_i=-(p_i+3)$ and $C=product_i (p_i+3)$. Newton's identities fix every coefficient of the monic polynomial
$ F_C (z)=product_i (z-lambda_i)=z^N+e_1 z^(N-1)+dots+e_(N-1) z+C $
except $C$. Conversely, if $F_C$ has all its roots, counted with multiplicity, in $[-b-3,-a-3]$, the corresponding pressure vector satisfies the given power history. As $C$ varies, the set of possible constants is a closed interval, possibly empty or a point. Indeed the fixed derivative must have $N-1$ real roots in the band. At these ordered critical points and at the two endpoints the required alternating weak signs of $F_C$ are linear inequalities in $C$. They are sufficient by monotonicity between critical points. A repeated critical point forces a zero there and contributes its multiplicity plus one to the count. This argument explains the geometry. Section 6 describes the exact implementation.

== 2.3#h(.45em)Which six terms?

For an evaluation time $t in [0,T]$, let $H$ be the irreversible shock heat and $G$ the total exact internal energy increment. With $f(p)=(p-1)^2/(p+3)=p-5+16/(p+3)$,
$ H(C)=4t sum_i f(p_i)=4t(P_1-5N)+(64t e_(N-1))/C, quad G=4t(P_1+3N). $
Let $E,B,V$ be the per-tile numerical increments from continuous semidiscrete evolution, backward Euler and the stopped predictor, respectively. The six entries are
$ (G-16N t-H(C), H(C), 16N t, N E-G, N(B-E), N(V-B)). $
They are compression work, shock heat, interphase friction heat and signed spatial, temporal and iteration errors. They sum to $N V$. For the prescribed row $E,B,V$ depend only on the design and step schedule. Thus the same unknown scalar occurs with opposite signs in two entries. Measurements that do not identify a pressure vector may still determine the whole energy report.

#linebreak-section(3, [Upper bounds and the cost of losing a reading])

== 3.1#h(.45em)Risk for a realized record

For a consistent record let $l$ and $u$ be the smallest and largest compatible products $C$. Both occur because the constraints are closed in a compact box. The loss is the maximum absolute error across the six entries. A report is any real six-vector, with no obligation to reconstruct a pressure vector. Write $R_*$ for the smallest worst loss over the consistent pressures.

#lead([Proposition 2.])[
$ R_* = (H(l)-H(u))/2 . $
One optimal report uses the midpoint of the two extreme shock heats in the identity of Section 2.3. It preserves the balance even when the set of possible products has gaps.
]

#proof[The function $H$ is nonincreasing since $t>=0$, $e_(N-1)>0$ and $C>0$. Every estimate of shock heat is wrong by at least half its range at one of the two extreme points. The proposed midpoint attains this bound for both varying entries. All other entries are known.]

If a common physical state were required for the report, the midpoint might be forbidden. This distinction matters at degree six. With disconnected observations, the interval between $l$ and $u$ is only the hull of the feasible set.

== 3.2#h(.45em)Why two readings suffice through degree five

For $k<N$, a translated power sum of degree $k$ follows from the known history by the binomial formula. Consistency makes its constraint redundant. For general $k$ the response is a polynomial in $C$ of degree at most $floor(k/N)$. To see this, the root equation gives a recurrence for power sums of the $lambda_i$. For index $j>=N$ the only coefficient not fixed by the prefix is $C$, multiplying the power sum at index $j-N$. Induction gives the degree bound, unchanged by translation.

For $N>=3$ and $k<=5$ the response is therefore affine in $C$. Every constraint cuts out an interval. For $N=2$ write $p_1,p_2=mu plus.minus d$ for fixed mean $mu$. Then $C=(mu+3)^2-d^2$ and
$ sum_i (p_i-o)^k=2sum_(0<=2i<=k) binom(k,2i)(mu-o)^(k-2i)(d^2)^i . $
The nonconstant coefficients all have the same weak sign, for *any* degree. The response is monotone in $C$ and again the allowed set is an interval.

The largest lower endpoint and smallest upper endpoint among a finite list determine its intersection. Retain an original reading attaining each endpoint, using the common history throughout. This proves the upper bounds of Theorem 1. If both endpoints come from the same reading, keeping it once suffices.

== 3.3#h(.45em)Additional cases at higher degrees

When $k>=N$, a fixed sign of the $N$th derivative of $(p-o)^k$ on $[a,b]$ also yields monotonicity by the divided-difference argument for a varying constant coefficient. This holds for even $k-N$ or for an origin outside the open pressure band. Such readings may be mixed with lower degrees. The obstruction below needs origins inside the band.

#linebreak-section(4, [Two fixed experiments give the lower bounds])

Both examples use $[a,b]=[2,8]$, history time zero, and one time step $t=T=1/112$. Each additional reading is taken at time zero. We give all of them the same positive half-width
$ W = 94061547675/34359738368, quad 2<W<3. $

#lead([Theorem 3.])[
The table in Theorem 1 is unchanged under the following weaker task. Consider only the two histories below and only records for which $R_*=0$. Within each record, the degrees are identical, the origins distinct and in $[5,5+3/32]$, and every half-width equals $W$. Retain enough original readings to allow worst error at most $1/20000$ on the six entries.
]

The upper bounds follow immediately from Theorem 1. The lower bounds are by explicit construction. They continue to hold if exact identification of the six entries is required after thinning.

== 4.1#h(.45em)Two readings can be necessary at degree two

Take $N=2$ with $(M_0,M_1)=(8,58/7)$. Then $P_1=10$, so $p_1,p_2=5 plus.minus d$ with $z=d^2 in [0,9]$. We have $C=64-z$ and $H(C)=64/(7C)$. At origin $5+r$ a quadratic reading is $2z+2r^2$. Use the following record.

#align(center,table(columns:(85pt,144pt,154pt),align:center,
  [Origin],[Reported value],[Allowed $z$],
  [$5$],[$8-W$],[$[4-W,4]$],
  [$5+3/32$],[$8+2(3/32)^2+W$],[$[4,4+W]$]))
Together the readings imply $C=60$. Either alone allows two products separated by $W$ with both at most $63$. Its conditional radius is at least $32 W/(7 dot 63^2)>1/20000$. This also proves the lower bound for $K=3,4,5$, since $K$ is a maximum permitted degree.

== 4.2#h(.45em)At degree six the shape changes

Take $N=3$ with $(M_0,M_1,M_2)=(12,87/7,411/28)$. Then $P_1=15$, $P_2=81$. The deviations $u_i=p_i-5$ have zero sum and sum of squares six. Their product $c=C-488$ determines the cubic $z^3-3z-c$. All $c in [-2,2]$ occur, because its roots are real and belong to $[-2,2]$. Conversely, outside this range the cubic has only one real root. The heat is $108/(488+c)$.

Write $v(r)=15r+10r^3$ and $beta(r)=54+270r^2+90r^4+3r^6-3v(r)^2$. Expanding the sixth power gives
$ sum_i (u_i-r)^6=beta(r)+3(c-v(r))^2 . $
Indeed the power sums of orders three through six of the $u_i$ are $3c,18,15c,54+3c^2$, by the cubic equation. We can therefore move the vertex of a quadratic response simply by changing the origin. The next section uses this freedom to make each reading necessary.

#let reading-diagram = {
  let v(x) = 15*x+10*x*x*x
  let w = v(1/320)
  let lo = v(1/64)
  let hi = v(1/32)
  let xx(a) = 105pt+281pt*(a - lo)/(hi - lo)
  set text(size:8.7pt)
  box(width:100%,height:131pt)[
    #place(top+left,dx:0pt,dy:0pt,head[Excluded intervals on the positive branch])
    #for i in range(0,6) {
      let z = v((5+i)/320)
      let xp = xx(z)
      let y = 27pt+i*14pt
      place(top+left,line(start:(xp,20pt),end:(xp,106pt),stroke:.42pt+rule))
      place(top+left,dx:3pt,dy:y - 3.3pt,mini[Row #i])
      place(top+left,line(start:(xx(z - w),y),end:(xx(z+w),y),stroke:1.7pt+teal))
      for p in (xx(z - w),xx(z+w)) {
        place(top+left,dx:p - 2.5pt,dy:y - 2.5pt,circle(radius:2.5pt,fill:white,stroke:1pt+teal))
      }
      place(top+left,dx:xp - 2.4pt,dy:y - 2.4pt,circle(radius:2.4pt,fill:rust))
      place(top+left,dx:xp - 8pt,dy:110pt,[$v_#i$])
    }
    #place(top+left,line(start:(xx(lo),106pt),end:(xx(hi),106pt),stroke:.8pt+ink))
  ]
}
#reading-diagram
#caption([Figure 1.])[For $m=4$ each open interval removes the marked center of its own row. Neighboring exclusions overlap but no other row removes that center. The axis shows $c$ from $v_0$ to $v_5$. The endpoints of an exclusion are drawn as open circles.]

#linebreak-section(5, [A record with no redundant entry])

Use the cubic history from Section 4.2. Put $s_0=v(1/64)$, $q=v(1/32)$ and $w=v(3/32)$. The half-width $W$ was chosen so that
$ B_0=(w+s_0)^2-(w-q)^2=2W/3. $
One reading with origin $5+r$ and reported value $beta(r)+3delta^2+W$ imposes exactly
$ delta^2 <= (c-v(r))^2 <= delta^2+B_0 . $
In particular it excludes an open interval while keeping its endpoints. For any integer $m>=0$ take $h=1/(64(m+1))$ and the following $m+4$ readings.

#align(center,table(columns:(169pt,94pt,105pt),align:(left,center,center),
  [Reading],[$r$],[$delta$],
  [Outer],[$3/32$],[$w-q$],
  [Central],[$0$],[$s_0$],
  [Indexed by $i=0,...,m+1$],[$(m+i+1)h$],[$v(h)$]))
The indexed origins range from $5+1/64$ through $5+1/32$. All origins are distinct. All data are rational, including the readings and the parameters of the history.

== 5.1#h(.45em)What survives the full record?

The central constraint requires $s_0<=abs(c)<=sqrt(s_0^2+B_0)<2$. Within this range the outer constraint requires $-s_0<=c<=q$, because $2w-q>2$. Their intersection is exactly $brace.l -s_0 brace.r union [s_0,q]$.
For clarity, the constants satisfy
$ 0.234<s_0<0.235, quad 0.469<q<0.470, quad 1.414<w<1.415, quad 1.82<B_0<1.84. $

The indexed exclusion centers are $v_i=v((m+i+1)h)$. Their first and last values are $s_0,q$. Adjacent centers are separated by at least $v(h)$, since $v(x+h)-v(x)>=v(h)$ for $x>=0$. The spacing is less than $2v(h)$ since $v'(x)=15+30x^2<16$ on $[0,1/32]$ and $v(h)>=15h$. The open exclusions therefore cover $[s_0,q]$, yet each misses every other center. All indexed readings allow $-s_0$, as $v(h)<=s_0$ and $s_0+q<sqrt(B_0)$. The single remaining product is $488-s_0$. Proposition 2 gives $R_*=0$.

== 5.2#h(.45em)What if just one reading is deleted?

Delete the outer reading and $c=-2s_0$ becomes possible. Delete the central reading and $c=0$ becomes possible. Delete indexed reading $i$ and $c=v_i$ becomes possible. For each witness, the surviving indexed upper bounds hold since the distances are at most $2s_0+q<sqrt(B_0)$. The lower bounds follow from the spacing or from $v_i>=s_0$. The cubic realizes every witness.

In each case $abs(c+s_0)>=s_0$, and both products are positive and at most $489$. Hence every proper subrecord has radius at least
$ 1/2 abs(108/(488+c)-108/(488-s_0)) >= (54s_0)/489^2 > 1/20000. $
More deletions cannot reduce the feasible set. Since $m$ is arbitrary, this proves the lower bounds in Theorems 1 and 3. #box[$square.stroked.small$]

#linebreak-section(6, [Computing the feasible set without a pressure fit])

The implementation accepts rational data. The history may optionally include a noisy $M_N$. Newton's last equation is affine in $C$ with nonzero slope. Thus this extra datum adds an interval bound on $C$, with half-width equal to the error on $M_N$ divided by $2N ell(s)$. Intersect it with $[(a+3)^N,(b+3)^N]$ to obtain the initial interval $I$. With only the prefix use that whole interval.

== 6.1#h(.45em)A real-root test including repeated roots

Let $Q_j$ be the sum of the $j$th powers of the roots of $F_C$, counted with multiplicities. For $0<=i,j<N$ form the three symmetric matrices
$ (Q_(i+j)), quad ((b+3)Q_(i+j)+Q_(i+j+1)), quad (-(a+3)Q_(i+j)-Q_(i+j+1)). $
Each is affine in $C$ by the degree bound of Section 3.2. All three are positive semidefinite exactly when the roots belong to the required real interval. Indeed, evaluating a quadratic form on the coefficient vector of a real polynomial $f$ of degree below $N$ gives the sum of $f(lambda_i)^2$ times the respective weights $1$, $b+3+lambda_i$, $-a-3-lambda_i$.

For a nonreal conjugate pair, interpolate values $plus.minus upright(i)$ on that pair and zero on the remaining distinct roots. Conjugation fixes the interpolating polynomial, so it has real coefficients. The first quadratic form is negative. For a real root outside the interval, interpolate one there and zero on the other distinct roots. A weighted form is negative. This is the Hermite test with two linear weights. The interpolation only uses distinct nodes, so a multiple root causes no difficulty.

== 6.2#h(.45em)Deciding closed constraints

Build the $Q_j$ recursively and re-expand translated readings in this basis. Each band contributes two polynomial inequalities. The solver can also accept an expression in readings at different times formed by addition and multiplication. In this case a bound is assumed on the expression itself.

On a subinterval, tests for impossibility use upper bounds on the scalar polynomials and a diagonal upper bound on the variation of each matrix. To certify feasibility, perform symmetric elimination. A pivot $p$ certified positive leaves the polynomial block $p D-r r^top$ for off-diagonal column $r$ and trailing block $D$. Otherwise require a zero pivot and a zero row, recording the corresponding equalities. Bounds on a polynomial's derivative control the variation used in the sign tests.

Equalities are checked at a common point by a polynomial greatest common divisor and derivative tests, allowing repeated zeros. If the interval remains undecided, bisect it. An infinite undecided path would shrink to one point. At an infeasible point a strict violation is eventually certified. At a feasible point every positive pivot and strict inequality is eventually recognized, while all active equalities hold there together. Either case contradicts such a path. Testing the two halves in preferred order locates the least or greatest feasible product.

== 6.3#h(.45em)How disconnected can the feasible set be?

For the two-tile history from Section 4.1 write $z=(P_2-50)/2 in [0,9]$. It determines $C=64-z$. Given any $m$ mutually disjoint closed rational subintervals $[a_j,b_j]$ of $[0,9]$, a single polynomial constraint
$ -81^m <= product_j (z-a_j)(z-b_j) <= 0 $
realizes exactly their union. At most one factor pair can be negative and the magnitude of each pair is at most 81. A point interval contributes just its one zero. For an empty list the empty product is one and the test is impossible. Here the observation concerns the transformed quantity. An exact observation of $P_2$ itself would have removed the ambiguity. This freedom of design explains why we use a search that permits isolated points and arbitrarily many gaps.

#linebreak-section(7, [An exact test of a prescribed error])

Let $A=64t e_(N-1)$. It is convenient to separate two questions. One asks whether a real report of the desired accuracy exists. The other asks whether the rational computation has already returned such a report. An enclosure split across the target cannot decide the first question on its own.

#lead([Proposition 4.])[
Given consistent rational data and any rational $R$, the algorithm distinguishes $R_*<R$, $R_*=R$ and $R_*>R$ in finite time. Under a strict inequality $R_*<R$ it can return a rational, balanced six-vector with a certified radius strictly smaller than $R$.
]

== 7.1#h(.45em)Comparing two algebraic endpoints

Negative targets and $A=0$ are immediate. Otherwise put $phi_s (x)=x/(1+s x)$. By Proposition 2,
$ R_* = A/2 (1/l-1/u), quad "sgn"(R_*-R)="sgn"(phi_(2R/A)(u)-l). $
All denominators are positive. Disjoint enclosures settle either strict comparison after finitely many bisections.

Equality requires a separate test. Collect the two initial interval ends as linear polynomials, the nonzero band boundaries and a finite set of polynomial constraints from matrix elimination. For a pivot that vanishes identically include its row constraints. At a point missing all their zeros, every sign needed for a feasible branch persists on a neighborhood. Consequently each extreme point is a root of some nonzero polynomial on the list.

For $s=2R/A$ pull a candidate $f$ for the lower end back to the upper coordinate by
$ tilde(f)(z)=(1+s z)^(deg f) f(phi_s (z)). $
Near the upper end, rule out candidates missing the box, check uniqueness of a distinct root for each remaining candidate, and test common roots by greatest common divisors. For a genuine equality, sufficiently small neighborhoods exclude the other finitely many roots. Repeated roots are allowed. The derivative tests use Rolle's theorem to pass to lower degree. The rational upper bracket is recovered from its right end and the width of the lower bracket. This allows a second target to reuse the first pair of searches.

== 7.2#h(.45em)What the rational report certifies

#proof[Take outer brackets for $H$ and $N E$ of half-widths $r_H,r_E$. The balance in Section 2.3, applied to their midpoints, yields componentwise bounds $(r_H,r_H,0,r_E,r_E,0)$. In particular the sum of the space and time errors is recovered exactly. Refinement controls the extra widths so that for any positive rational tolerance $eta$ the reported joint bound $J$ satisfies
$ R_* <= J=max(r_H,r_E)<R_*+eta. $
If the comparison above is strict in the favorable direction, decreasing $eta$ to zero must yield $J<R$. The other two outcomes preclude such a strict report. The endpoint arguments above prove termination even at equality.]

The guarantee concerns the named model and compatible data. No uniform bound on the number of bisections, arithmetic bit costs or wall time is used.

#linebreak-section(8, [Selecting original readings and checking the result])

== 8.1#h(.45em)One comparison per challenger

Orient each monotone response so that it decreases weakly with $C$. Each upper bound cuts out a final segment, and each lower bound an initial segment, of the common matrix interval. In a scan over final segments keep the most restrictive one. Do the same for initial segments. Keeping both corresponding *whole* readings preserves every constraint. This remains valid if the selected segments are disjoint. An empty list stays empty, and one reading may be selected twice.

To compare two final segments for responses $f,g$ with upper bounds $a_f,a_g$, ask whether a point in the common domain satisfies
$ f(C)<=a_f, quad g(C)>=a_g . $
A strict second inequality witnesses a point admitted only by the first. At equality every point strictly to its left must violate the second constraint, provided $g$ is nonconstant. Otherwise monotonicity would force a nonconstant polynomial to be constant on a nontrivial interval. The identically equal case is checked separately. If the test fails, every point admitted by the first is admitted by the second. Reversing the roles of left and right handles initial segments. This procedure uses at most $2(m-1)$ comparisons for $m>=1$ entries. A comparison may require repeated rational refinement. The count is for the two scans alone.

== 8.2#h(.45em)Paired execution times

#align(center,table(columns:(102pt,27pt,27pt,34pt,74pt,67pt,45pt),align:(left,center,center,center,right,right,right),
  [Record],[$N$],[$m$],[$k_max$],[Rank (ms)],[Test (ms)],[Ratio],
  [Repeated], [2],[4],[3],[386.43],[41.05],[9.41],
  [Irrational tie],[2],[3],[4],[439.29],[42.25],[10.40],
  [Inconsistent],[2],[2],[3],[137.08],[14.47],[9.47],
  [Three tiles],[3],[4],[9],[4415.76],[191.07],[23.11],
  [Four tiles],[4],[4],[11],[8584.81],[512.25],[16.76],
  [Long list],[3],[26],[25],[25691.78],[3412.87],[7.53],
))
#caption([Table 1.])[Median of six runs on an Apple M4 Max under shared load. Rank compares algebraic endpoints. Test uses the opposing one-sided inequalities. Ratio is rank time divided by test time before rounding. The order of evaluation is balanced. Time includes selection and formatting, with parsing, startup and external I/O excluded. The timings apply only to these records and this selector.]

Both procedures ran in one Lean process. The seven distinct selected records were reinserted into the solver. We checked the resulting endpoints and risk decisions independently of the matrix test.

== 8.3#h(.45em)Functional checks

The main suite has 208 initial inputs. Of these, 153 were consistent, 23 inconsistent, 18 out of domain and 14 malformed. Eight consistent instances had irrational endpoints. Tests include 536 threshold comparisons, 30 requests for strict synthesis, 34 selections and 30 reinsertions with 92 further comparisons. The independent program uses integer or rational witnesses, including algebraic sign tests, for these constructed families. Ten strict requests returned a new certificate. These checks exercise the parser and report format as well as the formulas.

#linebreak-section(9, [Scope and related work])

== 9.1#h(.45em)Where the degree threshold comes from

The basic coefficient geometry is classical. Hyperbolic polynomial slices arise when coefficients are fixed or obey linear constraints. Lien #link("https://arxiv.org/abs/2307.03239")[\[1\]] studies their strata, while Riener and Schabert #link("https://arxiv.org/abs/2203.08727")[\[2\]] treat linear slices and applications to symmetric polynomials. Our prefix leaves exactly the constant coefficient free. The first test of Section 6.1 is the Hermite–Sylvester criterion #link("https://arxiv.org/abs/1911.01745")[\[3\]]. The degree threshold concerns *additional constraints on that slice*. It follows from the first possible quadratic dependence on the free coefficient at three roots and from the exceptional monotonicity at two roots.

For intervals on a line the choice of two extremal constraints is elementary. Quantitative Helly theory studies how diameters of intersections can be controlled by smaller subfamilies, including convex families in higher dimensions #link("https://arxiv.org/abs/2008.13737")[\[4\]]. Bounds on components of *all* subfamily intersections enter results for nonconvex families #link("https://arxiv.org/abs/1101.6006")[\[5\]]. In our lower example each additional constraint alone allows at most two intervals, but a subfamily can leave a growing number of components. Our full family has a nonempty intersection. The loss condition concerns the diameter of its image under the reciprocal heat map.

== 9.2#h(.45em)Recovery and formal computation

Optimal recovery from bounded, inaccurate data is a well-developed subject. Ettehad and Foucart #link("https://arxiv.org/abs/2004.00192")[\[6\]] study computational methods for such problems. Once the two extreme heats are attained, the midpoint and radius in Proposition 2 are elementary instances of this principle. The work here is in reducing the observation model to that scalar problem and in realizing its sharp record-size obstruction with the prescribed physical operators.

Certified polynomial reasoning also has prior implementations. In particular, the Lean library HexRealRoots #link("https://github.com/leanprover/hex-real-roots")[\[7\]] supplies real-root isolation with Sturm witnesses. Our calculation uses a separate decision procedure specialized to closed affine matrix and polynomial conditions. We make no priority or performance claim for univariate decision procedures generally.

== 9.3#h(.45em)What the result leaves open

The time window ends before front collisions. The velocity fields have a prescribed structure. The optional pressure history is exact through degree $N-1$, and the number of tiles is known. If some lower moments are noisy, the unmeasured coefficients generally form a set of dimension greater than one. The selection rule and the threshold at degree six need not survive this change. Noise bounds are on calibrated observations, with no stochastic independence needed. Correlated errors described by another uncertainty set require a separate argument.

The result is about keeping original entries. A procedure allowed to compute arbitrary summaries could store the two heat endpoints for the sole purpose of minimizing error in this report. That would lose information about gaps and about other observables. The lower bound here does not preclude that use of summaries.

#linebreak-section(10, [Evidence and reproducibility])

== 10.1#h(.45em)Where to check the proofs

The accompanying directory `records/condition` gives the precise mapping from claims to source declarations. The working namespace is `Kasumi.Condition`. In the following table the file stem omits the common prefix `Condition`.

#tight[
#table(columns:(118pt,115pt,1fr),
 [Statement],[File],[Selected declaration],
 [Theorem 1],[Transition], [`sharp_support`],
 [Proposition 2],[GeneralRisk],[`nonlinear_optimal`],
 [Theorem 3],[FixedBudget],[`uniform_threshold`],
 [Common calibration],[Common],[`strip_common`, `pair_common`],
 [Loss after deletion],[Unbounded],[`uniform_loss`],
 [Feasible products],[General],[`conforms_iff`],
 [Arbitrary components],[Universality],[`arbitrary_islands`],
 [Finite subdivision],[Tree],[`child_wf`],
 [Proposition 4],[PolyTargets],[`polynomial_prefix`, `polynomial_strict`],
 [Two-record selection],[Stream],[`selected_prefix`, `selected_data`],
 [Irrational obstruction],[Surd],[`rational_obstruction`],
)
]

A real answer at equality can be impossible to print as rational numbers. For example, in the two-tile case, an exact fourth power sum of 1664 at origin zero forces $C=139-54sqrt(2)$ and $H=64/(7C)$. Thus $R_*=0$ while the shock heat is irrational. The exact decision and the positive-tolerance enclosure are separate outputs.

== 10.2#h(.45em)Replication

Run `python3 verify.py condition --keep` in `research` after installing the pinned dependencies. The clean audit in `records/condition-original` checked 2,532 named results in 510 modules using Lean 4.19.0. The revision adds 73 in 20 modules. The combined audit reused the checked objects and repeated the full dependency check and kernel replay, counting 5,137 theorems including generated ones. The parser, compiler, wall-clock measurements and Python comparisons lie outside these mathematical claims. The scripts `examples/check_condition.py` and `examples/compare_condition.py` reproduce the test inputs and the selection experiment. Environment details and exact output fields are given in the Japanese notes.

== References
#tight[
#ref(1)[A. Lien. Hyperbolic polynomials and starved polytopes. #link("https://arxiv.org/abs/2307.03239")[arXiv:2307.03239].]
#ref(2)[C. Riener and R. Schabert. Linear slices of hyperbolic polynomials and positivity of symmetric polynomial functions. #link("https://arxiv.org/abs/2203.08727")[arXiv:2203.08727].]
#ref(3)[M. B. Nathanson. The Hermite–Sylvester criterion for real-rooted polynomials. #link("https://arxiv.org/abs/1911.01745")[arXiv:1911.01745].]
#ref(4)[T. Dillon and P. Soberón. A mélange of diameter Helly-type theorems. #link("https://arxiv.org/abs/2008.13737")[arXiv:2008.13737].]
#ref(5)[É. Colin de Verdière, G. Ginot and X. Goaoc. Helly numbers of acyclic families. #link("https://arxiv.org/abs/1101.6006")[arXiv:1101.6006].]
#ref(6)[M. Ettehad and S. Foucart. Instances of computational optimal recovery. Dealing with observation errors. #link("https://arxiv.org/abs/2004.00192")[arXiv:2004.00192].]
#ref(7)[Lean community. #link("https://github.com/leanprover/hex-real-roots")[HexRealRoots], source and specification, consulted 27 December 2026.]
]

#linebreak-section("A", [What if the report must describe a compatible flow?])

The estimate in Proposition 2 balances the computed energy exactly. Its shock component can nevertheless fall in a gap of the allowed heats. A modeller who wants to continue the simulation from a compatible state may require a report drawn from one consistent pressure vector.

Let $cal(C)$ be the nonempty compact set of feasible products. Use the six components and time grid in Section 2.3, with $A=64t e_(N-1)$ and $0<l=min cal(C)<=u=max cal(C)$. Let $R_"fit"$ be the least achievable worst error under this extra constraint. It concerns the existence of a compatible source for the six entries. It imposes no accuracy requirement on the recovered pressure field.

#lead([Theorem A.1.])[
The minimum is attained, and
$ R_"fit" = R_* + min_(x in cal(C)) abs(H(x)-(H(l)+H(u))/2), quad R_*<=R_"fit"<=2R_*. $
For $A>0$, equality on the left is equivalent to $(2l u)/(l+u) in cal(C)$. Equality on the right is equivalent to $cal(C)={l,u}$. Both tests allow $l=u$.
]

#proof[
Choosing a compatible report fixes a product $x in cal(C)$, and conversely each such choice is realized by a pressure vector. Only compression and shock heat depend on it. Their differences have opposite signs. The largest distance to any consistent report is thus
$ L(x)=max{H(l)-H(x), H(x)-H(u)} . $
Taking the maximum of two numbers of fixed sum gives the first formula. Continuity and compactness imply attainment. Either endpoint has cost $2R_*$. For $A>0$ the function $H$ decreases strictly. Its heat midpoint occurs precisely at the harmonic mean of the products, and every strictly interior product costs less than the diameter. If $A=0$ all choices have cost zero.
]

== A.2#h(.45em)Two candidates in the presence of gaps

Suppose the harmonic mean $h$ lies outside $cal(C)$ and $l<u$. Define $a_-$ and $a_+$ as the largest feasible product below $h$ and the smallest above it. Both exist by compactness. For $A>0$, $L$ decreases up to $h$ and increases thereafter. Hence
$ R_"fit"=R_* + A min{1/a_- - 1/h,1/h - 1/a_+}. $
A nearest product in the ordinary distance on the product axis can select the wrong side. In fact $a_-$ wins precisely when $h<=(2a_- a_+)/(a_-+a_+)$. This follows by comparing reciprocals. One must measure proximity in heat, since $H$ is affine in $1/C$.

== A.3#h(.45em)Relation to constrained recovery

Worst-case estimation with restrictions on the space of answers was studied by Kacewicz, Milanese and Vicino #link("https://doi.org/10.1016/0885-064X(88)90009-X")[\[8\]]. The factor two follows already from the diameter bound for any method that returns a feasible element. Here the restriction depends on the received data. The construction in Appendix B realizes every rational ratio *after optimizing* over all feasible answers, using one fixed instrument.

The tests allow any finite family of closed rational polynomial bands in the product, including records with gaps. Under the hypotheses giving connected feasible products, the harmonic mean is always feasible. In particular there is no extra cost for consistent records of degree at most five.

#tight[
#ref(8)[B. Kacewicz, M. Milanese and A. Vicino (1988). Conditionally optimal algorithms and estimation of reduced order models. _Journal of Complexity_ 4(1), 73–85. #link("https://usiena-air.unisi.it/handle/11365/30260")[Bibliographic record].]
]

#linebreak-section("B", [A single display realizes the entire range])

Fix the three-tile history of Section 4, $[a,b]=[2,8]$, $s=0$, $t=1/112$, and one backward Euler step of length $t$. The additional instrument measures the sixth power sum about origin $5$ at time zero. Its absolute error limit is fixed at $6$. Only the displayed value changes.

#lead([Theorem B.1.])[
For each rational $k in [1,2]$ there is a rational display for which the smallest worst error of a compatible report is exactly $k$ times the unconstrained optimum. The latter remains $2/2205$ for all these displays.
]

#proof[
The deviations $p_i-5$ have product $c=C-488 in [-2,2]$ and power sum of degree six $54+3c^2$. Set $y=60+3v^2$ with $0<=v<=2$. The upper edge $y+6$ always admits the whole range. The lower edge imposes $abs(c)>=v$, leaving
$ cal(C)=[486,488-v] union [488+v,490]. $
The endpoints never move. Thus $H(C)=108/C$ gives
$ R_* = 54(1/486-1/490)=2/2205, quad h=(2 dot 486 dot 490)/(486+490)=488-1/122 . $

For $v<=1/122$ the product $h$ is legal. Otherwise the left endpoint of the gap is a best choice. Indeed the harmonic mean of $488-v$ and $488+v$ is $488-v^2/488>=h$. The two-candidate argument of Appendix A gives, in both regimes,
$ R_"fit"=max{2/2205,108/(488-v)-108/490}. $
Choose $v=(488k-486)/(243+k)$. This increasing function takes the values $1/122$ and $2$ at the two extremes. Substitution gives the assertion.
]

== B.2#h(.45em)A record that changes the decision

#align(center,table(columns:(83pt,80pt,106pt,115pt),align:center,
 [Gap half-width],[Display],[$R_"fit"/R_*$],[Best product],
 [$0$],[$60$],[$1$],[$h$],
 [$1/122$],[$60+3/122^2$],[$1$],[$h$],
 [$1$],[$63$],[$729/487$],[$487$],
 [$2$],[$72$],[$2$],[$486$ or $490$],
))
#caption([Table B.1.])[The exposure, history and instrument stay fixed. For $v=2$ a target of $1/735$ is strictly attainable by a balanced report but impossible for a report from any compatible train.]

The report values and their existence are separate issues. The center need not identify the pressure vector even when it is compatible. Reports arising from different permutations of the pressures agree. A second observation locating a particular tile would be a different recovery problem.

#linebreak-section("C", [An exact decision without reporting a root])

#lead([Theorem C.1.])[
For consistent data satisfying the assumptions of Proposition 4 and any rational $R$, there is a terminating test for $R_"fit"<R$, $R_"fit"=R$ and $R_"fit">R$. The test allows a disconnected feasible set, isolated points and irrational extrema.
]

#proof[
Handle $R<0$ and $A=0$ directly. Otherwise put $s=R/A$ and $phi_s (x)=x/(1+s x)$. By Theorem A.1, $L(x)<=R$ holds exactly when
$ phi_s (u)<=x, quad phi_s (x)<=l. $
The strict version replaces both weak inequalities by strict ones. The function $phi_s$ is increasing and $phi_s (phi_s (u))=phi_(2s) (u)$. The comparison from Section 7 now gives three cases.

#slot([1. Too small.])[If $phi_(2s) (u)>l$ no such $x$ exists, even without the restriction.]

#slot([2. Single candidate.])[If $phi_(2s) (u)=l$, the only possible product is $x=phi_s (u)$. It lies in $[l,u]$. The interval bounds and positive semidefinite constraints hold throughout this segment by convexity. Each remaining condition $p(x)>=0$ pulls back to a polynomial inequality at $u$ by clearing the positive denominator. Append all these conditions to the old system. The candidate is legal if and only if the augmented system is nonempty and has the same largest product $u$. Section 7 can test that equality without writing down $u$. Strict attainment is impossible.]

#slot([3. A genuine interval.])[If $phi_(2s) (u)<l$, refine rational enclosures until one obtains a rational $r$ with $phi_s (u)<r$ and $phi_s (r)<l$. Such cuts exist by continuity. For feasible products at most $r$ only the first inequality is in doubt. Compare the largest such product, if any, with $phi_s (u)$. For products at least $r$ compare the image of the smallest such product with $l$. These are comparisons of extrema for possibly different systems, covered by the same polynomial test. Take the better outcome. This settles both weak and strict feasibility.]
]

== C.2#h(.45em)A rational test with irrational solutions

In the two-tile history of Section 4 take $b=21sqrt(2)/200$ and impose one polynomial equality
$ product_(z in Z) ((64/7-z C)^2-2(21 C/200)^2)=0. $
With $Z={0,3/500}$ the only possible heats are $b$ and $b+3/500$. Indeed $55<=C<=64$ forces a positive heat and excludes the negative conjugates. Both positive choices are in the allowed range. Thus $R_*=3/1000$ and $R_"fit"=3/500$. Adding $3/1000$ to the *set of offsets* $Z$ leaves the first answer unchanged and halves the second. Comparisons at equality need not recover the underlying irrational values.

== C.3#h(.45em)Reproducing the decision

Append `@` followed by rational targets to a `wide`, `wideDirect`, `mix` or `mixDirect` query. Each pair of flags compares $R_*$ and $R_"fit"$ to the target in that order. In the last row of Table B.1, targets $2/2205$, $1/735$ and $4/2205$ return `EQ/GT`, `LT/GT` and `LT/EQ`. The answer concerns real-valued centers. The program does not synthesize a compatible pressure vector.

#tight[
See `records/centers` for replication. In `Kasumi.Condition.RealCenter`, `exact_range` gives the endpoint criteria and `every_factor` the one-instrument construction. The rational comparisons use `touch_exact`, `divide_at` and `correct`. The theorem `physical_decision` connects them to the six-component report. The extended checker compares 67 paired decisions, including ties between expressions with radicals.
]
