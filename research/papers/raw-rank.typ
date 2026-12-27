#import "style.typ": *
#show: paper.with(
  id:"WP 08",
  title:"Two ranked bounds preserve every compatible pressure train",
  short:"Unlabelled intervals and sharp heating estimates",
  date:"27 December 2026",
)

#label("Abstract") \
Suppose pressure readings have lost their spatial labels. Each gives a closed interval, and a known history fixes the first $N-1$ power sums of the $N$ pressures. We prove a sharp reduction when both endpoints of the intervals can be put in the same order. Among the $2N$ one-sided rank tests, two suffice to preserve every compatible train, including multiplicities and even inconsistency. One test can fail even with a newly chosen cutoff. The remaining uncertainty in shock heating is an interval. Its midpoint is attained by a real train, so a realizable report incurs no extra minimax error. When both rational endpoints pass a matrix test, we obtain a rational minimax report for all six energy entries whenever the optimal error is positive. No root finding or interval bisection is then required. A terminating fallback decides comparison with an arbitrary rational target, including equality. We provide Lean proofs and a rational implementation.

#mini[Keywords #h(5pt) Interval data · Unlabelled sensing · Root counts · Optimal recovery · Shock heating]

= 1#h(.65em)An example with missing labels

Two pressure ratios lie between $2$ and $8$ and sum to $10$. A pair of instruments reports $[2,4]$ and $[5,7]$. We cannot tell which tile each instrument measured. The sorted ratios have the form $5-d,5+d$ with $0<=d<=3$. The first interval forces $d>=1$, the second $d<=2$. Thus
$ 1<=d<=2, quad C=(8-d)(8+d) in [60,63]. $
The hidden product $C$ matters because the shock heat in this example is $64/(7C)$. If the intervals are lost, then $55<=C<=64$ and the best possible absolute error is $9/770$. Keeping both readings cuts the error to $8/2205$.

#lead([One optimal report.])[
At time $1/112$ the heat ranges from $64/441$ to $16/105$. Its midpoint $328/2205$ occurs at $C=2520/41$, hence in a compatible flow. The exact pressure ratios need not be rational. The algorithm returns a rational heat estimate and a sharp simultaneous error guarantee without recovering them.
]

Which part of this small calculation survives for a hundred overlapping intervals? We first give a reduction whose output size is independent of $N$. We then separate the information lost through measurement from the cost of evaluating the finite-volume terms.


#let mark(y, x, t, color) = {
  place(top+left,dx:x,dy:y, circle(radius:2.6pt,fill:color))
  place(top+left,dx:x - 9pt,dy:y + 6.5pt, box(width:24pt,align(center,mini(t))))
}
#block(width:100%, height:113pt, above:13pt, below:2pt)[
 #for (j, lab, a, b) in ((0,[History alone],55,64),(1,[Upper cap 7],60,64),
    (2,[Upper cap 4],55,63),(3,[Both caps],60,63)) {
     let y= j*28pt + 3pt
     let l = 114pt + (a - 55)*35pt
     let r = 114pt + (b - 55)*35pt
     let c = if j==3 {teal} else if j==0 {grey} else {rust}
     place(top+left, dy:y - 3pt, text(size:10pt, weight:if j==3 {"bold"} else {"regular"},lab))
     place(top+left,dx:116.6pt,dy:y + 2.6pt, line(length:315pt, stroke:1pt+rule))
     place(top+left,dx:l + 2.6pt,dy:y + 2.6pt, line(length:r - l, stroke:3pt+c))
     mark(y,l,str(a),c)
     mark(y,r,str(b),c)
 }
]
#caption([Figure 1.])[
Feasible $C$ after each rank test. Cap $7$ requires that no pressure exceed $7$. Cap $4$ allows at most one pressure above $4$. Retaining two upper bounds suffices even though each describes a different side of the final interval.
]

#linebreak-section(2,[Two kinds of measurements])

== 2.1#h(.45em)A history that is always retained

Fix $N>=2$ and $1<a<=b$. The vector $p$ of effective pressure ratios belongs to $[a,b]^N$ and may have repeated entries. Write $P_j=sum_i p_i^j$ with $P_0=N$. In the opposed shock trains of KASUMI WP 01, Section 5, a common sampling time $s$ and a common evaluation time $t$ belong to $[0,T]$, where
$ T=1/(32(1+(a+3)/(2(a-1)))). $
The measured history is $M_0,...,M_(N-1)$ with
$ M_0=4N, quad M_j-M_(j-1)=(2T+s)(P_j+3P_(j-1)), quad 1<=j<N. $
In particular, this is an exact triangular observation of $P_1,...,P_(N-1)$. We do not observe $P_N$ or the next history entry. For the example in Section 1, $a=2$, $b=8$, $s=0$ and $(M_0,M_1)=(8,58/7)$. Any vector summing to ten in the given band fits this history.

Our results are conditional on this information. They do not allow errors in these $N-1$ moments. A consistent history can come from more than one *multiset* of pressures. A history can also be impossible, even when $M_0$ is correct.

== 2.2#h(.45em)An additional list with uncertain labels

There is exactly one closed interval per tile, supplied as pairs $(L_i,U_i)$ for $i=0,...,N-1$. The assignment to tiles is unknown. A vector is compatible if it fits the history and there is a permutation $pi$ such that
$ L_i <= p_(pi(i)) <= U_i quad "for every" i. $
Intervals may overlap, coincide, be singletons, or protrude beyond the pressure band. There is no error distribution. Endpoints are rational, as are the design inputs, times and history. The unknown pressure ratios are real.

#lead([Order assumption.])[
The list can be indexed so that $L_0<=dots<=L_(N-1)$ and $U_0<=dots<=U_(N-1)$ hold simultaneously. In the implementation supply it in this order. Sort by lower endpoint, breaking ties by upper endpoint, then check the upper sequence.
]

Unequal widths are allowed. Intervals of equal width satisfy the condition. Strict nesting with both endpoint orders reversed prevents such an indexing. Sorting the two columns separately can change the observations. For example $[2,8],[4,6]$ reject the pressures $3,7$ while $[2,6],[4,8]$ accept them. The program rejects the original order as outside its domain. An impossible observation within the domain receives a separate answer.

== 2.3#h(.45em)The physical restriction

A tile represents two opposed fronts in a prescribed weak solution with slip and transverse shear. The three phases have shifted pressures and adiabatic exponent two. The solid is treated as an isotropic fluidized continuum. We use the particular pressure integral and projected row in WP 01. A translation of the flow and a change in the shear profile are allowed by the recovery identities. Neither is an extra input to the estimator.

The unknown permutation models a correspondence lost in the data stream. It does not move shock fronts in an already computed solution. The target is an integrated energy balance. Two spatial arrangements can give the same balance and different local fields.

#linebreak-section(3,[From an unknown assignment to two tests])

For a rational threshold $w$, a *rank test* is either
$ \#{i:p_i<w} <= k quad "or" quad \#{i:p_i>w} <= k, quad k in NN. $
Here and below we count indices. A pressure exactly at the threshold contributes to neither strict count. If $p_((i))$ denotes the $i$th smallest entry with indexing starting at zero, then
$ p_((i))>=L_i quad <==> quad \#{j:p_j<L_i}<=i, $
$ p_((i))<=U_i quad <==> quad \#{j:p_j>U_i}<=N-i-1. $

#lead([Theorem 1 · Sharp retention.])[
Under the order assumption one can select at most two of these $2N$ tests so that the history and the selected tests admit exactly the compatible vectors. This holds for inconsistent data as well. There are consistent data for which even one arbitrarily designed rank test cannot suffice.
]

== 3.1#h(.45em)The assignment disappears

#proof[Suppose a permutation fits. At most $i$ intervals have lower bound strictly smaller than $L_i$. A pressure strictly below $L_i$ must be assigned to one of them. Similarly, a pressure strictly above $U_i$ must be assigned among the last $N-i-1$ positions. Hence all $2N$ rank tests hold. Conversely, these tests place every order statistic in its interval. Sorting the pressures provides the required permutation.]

No pressure index occurs in the retained data. Each retained test records a side, a threshold and an integer cap. The cap still refers to the original list. Forgetting this integer and sorting the selected endpoints afresh would change their meaning.

== 3.2#h(.45em)What must still be proved

The rank argument alone leaves $2N$ inequalities. Sections 4–6 show that each cuts out a closed interval in a common scalar parameter once the history is fixed. Two extremal cuts then suffice. We prove necessity with the pressures in Section 1. This is a statement about retaining particular *inequalities*, with the history fixed.

#tight[#table(columns:(102pt,1fr),
[Quantity],[Scope of the bound],
[Retained tests],[Two in the worst case, with the original rank labels.],
[History],[All $N$ numbers including $M_0$ remain available.],
[Storage in bits],[No uniform bound on the length of the rational data is assumed.],
[Measurement design],[The selection depends on the received intervals and the history.],
[Flow reconstruction],[All compatible vectors are preserved. A unique one need not exist.],
)]

== 3.3#h(.45em)Why the rank label is essential

In Figure 1 the test at $4$ says that the *smaller* ratio is at most $4$. Reading it as a cap on both pressures would contradict their known sum. The selected test at $7$ says that the *larger* ratio is at most $7$. Keeping only the former still allows $(2,8)$, keeping only the latter still allows $(5,5)$. This does not yet prove necessity against every possible single test. Section 6 gives that stronger argument.

#linebreak-section(4,[One coefficient and three matrix tests])

== 4.1#h(.45em)The polynomial fixed by the history

Let $lambda_i=-(p_i+3)$ and let $e_k$ denote the elementary symmetric polynomial of degree $k$ in $p_i+3$. Write
$ F_C (z)=product_i (z-lambda_i)=z^N+e_1 z^(N-1)+dots+e_(N-1) z+C, $
$ C=e_N=product_i (p_i+3), quad I=[(a+3)^N,(b+3)^N]. $
The binomial formula gives root sums $Q_j=sum_i lambda_i^j$ through degree $N-1$ from the history. Newton's identities give $e_1,...,e_(N-1)$, independently of $C$. Conversely, if $F_C$ has all its roots in $[-b-3,-a-3]$, negating them and subtracting three gives a pressure multiset with the required history. This is the reduction in WP 02, Section 2. In that solver the optional last noisy reading is here set to an uninformative interval.

The argument leaves a question of existence, since an arbitrary $C in I$ need not describe a pressure vector. For example the history of Section 1 gives $F_C (z)=z^2+16 z+C$. The crude product interval is $[25,121]$. The roots are $-8 plus.minus sqrt(64-C)$, and the pressure band cuts this down to $[55,64]$.

== 4.2#h(.45em)Testing a proposed product

Compute $Q_j$ up to $j=2N-1$ by Newton's identities, now retaining $C$ as a variable. Each is affine in $C$. Indeed $Q_N$ is affine, and every recurrence up to degree $2N-1$ multiplies $C$ only by an already known sum of degree below $N$. For $0<=i,j<N$ form
$ A=(Q_(i+j)), quad B=((b+3)Q_(i+j)+Q_(i+j+1)), $
$ D=(-(a+3)Q_(i+j)-Q_(i+j+1)). $

#lead([Lemma 2 · Closed product interval.])[
The products possible before the interval readings are precisely those in $I$ for which $A,B,D$ are positive semidefinite. The set is either empty or a closed interval, possibly a singleton.
]

#proof[For a polynomial $g$ of degree below $N$, the quadratic forms on its coefficient vector sum $g(lambda_i)^2$ with weights $1$, $b+3+lambda_i$, $-a-3-lambda_i$. These are nonnegative on the required roots. For a nonreal conjugate pair, interpolate $plus.minus upright(i)$ there and zero on the other distinct roots. The resulting real polynomial makes the first form negative. To detect an outlying real root, interpolate one on it and zero at the others. A weighted form is then negative. This works with repetitions. Each test is closed and convex in the single affine parameter $C$.]

#tight[The test uses the classical Hermite criterion with two additional weights [3]. The formal proof reuses the `Buried.Hermite` and `PressureScan` developments. It does not assume distinct eigenvalues or invertibility.]

== 4.3#h(.45em)What counts as a successful endpoint check?

With an exact rational proposal, examine each matrix by symmetric elimination. A negative first diagonal entry immediately violates the quadratic-form test. A zero there forces the rest of its row to vanish, as can be seen by testing vectors supported on two coordinates. In that case discard the row and column. For a positive pivot $d$ with remaining column $r$ and trailing block $M$, continue on $d M-r r^top$. Completing a square proves equivalence to the original test.

This reduces the dimension by one each time. It also accepts a singular endpoint without perturbation. Along the parameter interval a failed test at one point need not exclude every other point.

#linebreak-section(5,[Count strict inequalities without isolating roots])

== 5.1#h(.45em)The shifted coefficient list

For a finite list of real coefficients let $V$ be the number of changes of sign after deleting zeros. Use *ascending* powers in this section. For $w in QQ$ form
$ F_C (y-w-3)=product_i (y+p_i-w)=C+c_w+sum_(j=1)^N b_(w,j)y^j. $
All $b_(w,j)$ and $c_w=F_0 (-w-3)$ are rational and independent of $C$. A translation in Horner form computes them without the hidden pressures. Let $b_w$ denote the tail $b_(w,1),...,b_(w,N)$ and let $bar(b)_w$ multiply its $j$th entry by $(-1)^j$.

#lead([Lemma 3 · Both strict counts.])[
Whenever the history and $C$ are realized,
$ \#{i:p_i<w}=V(C+c_w,b_w), quad \#{i:p_i>w}=V(C+c_w,bar(b)_w). $
Equality at $w$ is allowed with any multiplicity.
]

#proof[The positive roots of the displayed polynomial are exactly the positive differences $w-p_i$. Reflecting the argument counts the negative ones. Both polynomials have all roots real. The exact sign rule of Section 5.2 therefore applies.]

== 5.2#h(.45em)Why the sign count is exact

This is the all-real case of Descartes' rule [4, 5]. We recall the list proof to specify how zeros and ties are treated. Remove any factors $y$ first. A leading zero in ascending order contributes no sign change. For a nonzero coefficient list $a_0,...,a_m$ and $q>0$, multiplication by $y-q$ gives
$ -q a_0, a_0-q a_1, ..., a_(m-1)-q a_m, a_m. $
Replacing adjacent entries $v,w$ by $v-q w,w$ cannot lower the variation. If their signs disagree the first sign is preserved. For equal nonzero signs, the second entry still supplies the original sign, and inserting any entry cannot lower variation. A zero first entry reduces to insertion. Applying these changes from the left, after prepending $-q a_0$ to a list with $a_0!=0$, shows that multiplying by a positive-root factor adds at least one change.

Thus variation bounds the number of positive roots from above. Apply the same argument to the reflected polynomial. The two variations sum to at most the degree after stripping zeros at the origin. In fact consecutive nonzero coefficients $j$ indices apart contribute exactly one change together if $j$ is odd, and at most two if $j$ is even. When all the roots are real, the positive and negative counts already sum to this degree. Both upper bounds must be exact.

#tight[It would be unsound to use this identity on an arbitrary polynomial before checking realizability. Our algorithm computes formal cuts first, but interprets them as pressure counts only on the matrix-feasible set.]

== 5.3#h(.45em)Zeros in the running example

At $w=4$, the shifted polynomial is $y^2+2y+C-63$. The test for at most one pressure above $4$ reads $V(C-63,-2,1)<=1$. It passes for $C<=63$, including the boundary. At $w=7$, the corresponding test is $V(C-60,4,1)<=0$, which passes for $C>=60$.

At $w=5$ the linear coefficient vanishes. The list is $C-64,0,1$ for either direction. At $C=64$ the count is zero on both sides. For $C<64$ in the feasible range each count is one. No rule for breaking ties between equal roots is required.

#linebreak-section(6,[Compressing the whole record])

== 6.1#h(.45em)A cut from three rational tests

Let $b$ be either tail from Lemma 3. To impose $V(C+c_w,b)<=k$, evaluate $v_-=V(-1,b)$, $v_0=V(0,b)$ and $v_+=V(1,b)$. Begin with the product box $I$. The following table specifies which closed interval to retain for this test.

#align(center,table(columns:(165pt,1fr),
[Condition],[Rule],
[$v_0>k$],[Use an empty interval.],
[$v_0<=k$ and $v_->k$],[Require $C>=-c_w$.],
[$v_0<=k$ and $v_+>k$],[Require $C<=-c_w$.],
[$max(v_-,v_0,v_+)<=k$],[Use all of $I$.],
))
#caption([Table 1.])[Intersect each requirement with $I$. The empty interval may be represented by a pair of endpoints in reverse order.]

#proof[Read the first nonzero sign in $b$. A new coefficient of the opposite sign adds one change. A like sign or a zero adds none. If the tail vanishes, no sign is added. Thus $v_0$ is minimal, at most one strict side costs extra, and the three probes are sufficient. This proves the table and shows that a single accepted set is a ray, the whole line, or empty before clipping.]

== 6.2#h(.45em)Proof of Theorem 1

#proof[Apply Table 1 to the original $2N$ tests independently. Select a test giving the largest lower endpoint and a test giving the smallest upper endpoint. Both selections are among the original inequalities. The intersection of the selected intervals equals the intersection of all intervals, even if it is empty. This equality still holds after imposing the three matrix tests. Lemmas 2 and 3 and Section 3.1 turn it into equality of the sets of pressure vectors. A single test winning both comparisons may appear twice.

For necessity, return to Section 1. The middle product $63$ is accepted and products $55$ and $64$ are rejected. All three satisfy the same history. A ray containing $63$ must contain at least one of $55,64$. A trivial test cannot do better. The impossibility holds even if a single new threshold and rank cap can be chosen after seeing the data.]

The lower bound counts one-sided tests. If arbitrary new statistics were permitted, a single two-sided interval on $C$ would suffice. Conversely, the $2N$ tests require the joint order of the original intervals only to justify the unknown assignment. A list of rank constraints supplied directly can have any length and any rational thresholds. The same compression works.

== 6.3#h(.45em)Making the selection

Use the same box $I$ for each row. In the example of Section 1, before the matrix checks, the four clipped intervals are
#align(center,table(columns:(139pt,97pt,104pt),align:(left,center,center),
[Test],[Clipped interval],[Retained],
[Below $2$, cap $0$],[$[55,121]$],[ ],
[Below $5$, cap $1$],[$[25,121]$],[ ],
[Above $4$, cap $1$],[$[25,63]$],[Upper end],
[Above $7$, cap $0$],[$[60,121]$],[Lower end],
))
#caption([Table 2.])[The upper thresholds determine opposite ends of the product interval. The intervals in Figure 1 already include the matrix restrictions. This table precedes those restrictions.]

#linebreak-section(7,[Which heat is being estimated?])

== 7.1#h(.45em)The six entries of the balance

In the prescribed three-phase family the irreversible shock term measures internal energy above isentropic compression to the same density, transported by mass flux. The gross increment $G$ and shock heat $H$ are
$ G=4t(P_1+3N), quad H(C)=4t sum_i (p_i-1)^2/(p_i+3)
= 4t(P_1-5N)+(64t e_(N-1))/C. $
The last formula follows by dividing the numerator and using $sum_i 1/(p_i+3)=e_(N-1)/C$. The friction heat is $16N t$. These identities are specific to the chosen constitutive laws and time window.

Use nonnegative rational steps $h_j$ summing to $t$. In the projected finite-volume row put
$ rho=(3b+4)/2, quad z_0=1/(2rho), quad x_j=(128h_j)/(17rho), quad
U(z)=4rho(z_0^2-z^2). $
The per-tile increments for continuous semidiscrete evolution, backward Euler and the stopped predictor are respectively
$ E=U(z_0 exp(-sum_j x_j)), quad B=U(z_0 product_j (1+x_j)^(-1)), quad F=U(z_0 product_j (1-x_j)). $
The history identifies $G$ and the prescribed discretization fixes $E,B,F$. To avoid confusion between estimates and their targets, the next table gives the exact entries.

#table(columns:(137pt,108pt,1fr),
[Entry],[Value],[Depends on],
[Compression work],[$G-16N t-H(C)$],[Unknown product],
[Shock heat],[$H(C)$],[Unknown product],
[Interphase friction heat],[$16N t$],[Design and time],
[Spatial error],[$N E-G$],[Known exponential],
[Temporal error],[$N(B-E)$],[Same exponential],
[Iteration error],[$N(F-B)$],[Rational factors],
table.hline(stroke:.5pt+rule),
[*Total*],[$N F$],[Computed increment],
)
#caption([Table 3.])[The last three terms have signs. Their sum is the difference between the computed increment and the physical increment.]

== 7.2#h(.45em)What is observed at prediction time?

The inputs in Section 2 and the step list suffice. No reference pressure field, continuous temperature field or solver trajectory is needed. The same projected initial row is used for every hidden train. Generic discretizations need not have this property. The theorem bounds recovery errors for the six integrated terms. It does not give a norm bound for an unknown three-dimensional solution field.

For instance, with the data of Section 1 and a single step, $G=4/7$, friction heat is $2/7$ and $x_1=4/833$. With the shock midpoint $328/2205$ the compression work estimate is $302/2205$. Their sum with friction is exactly $4/7$. A separate approximation of $E$ only redistributes the signed error between the fourth and fifth entries.

#linebreak-section(8,[An optimal report can describe a single flow])

Write $J$ for the product interval from Table 1 and $cal(C)$ for its intersection with the matrix conditions. For consistent data write $l=min cal(C)$ and $u=max cal(C)$. The loss of a report is the maximum of the six absolute coordinate errors, maximized over all compatible trains. The estimate can use all observed data and be arbitrarily nonlinear.

#lead([Theorem 4 · No cost for realizability.])[
Among all real reports the least loss is
$ R_* = (H(l)-H(u))/2. $
The same minimum is attained if a report must equal the exact six entries of one compatible train. A product realizing it is
$ h=(2l u)/(l+u). $
For $t>0$ every such optimal compatible report has this product.
]

#proof[The endpoints are attained by Lemma 2 and Theorem 1. As $H$ is nonincreasing, the single shock coordinate gives a lower bound of half the range, even if the report need not close the energy balance. The midpoint attains this bound for both variable entries. The other four entries are known. Since $0<l<=u$, the harmonic mean lies between them. By convexity $h in cal(C)$ and
$ 1/h=1/2 (1/l+1/u), quad H(h)=(H(l)+H(u))/2. $
Lemma 2 gives an actual pressure multiset with this product. Its compatible ordering follows from Theorem 1. For $t>0$ the shock heat decreases strictly and the midpoint is forced by the two extremal data. For $t=0$ every product works.]

== 8.1#h(.45em)Why the observation model matters

The one-dimensional reduction by itself does not prove Theorem 4. A polynomial measurement can remove a neighborhood of the required harmonic mean. WP 02, Appendices A–C, gives a three-pressure family where requiring a compatible state multiplies the best error by any prescribed rational in $[1,2]$. Here every rank test leaves a convex product set. The difference is in the geometry of the constraints.

== 8.2#h(.45em)Real and rational outputs

A realizable optimal report may contain the nonrational entry $E$ even at rational data. Our rational code need not output the exact six entries of a single train. It returns a balanced report with a bound against *every* train, as well as an exact comparison of the two real optimization problems with any requested rational threshold. Section 9 specifies when the rational report itself has minimum loss.

== 8.3#h(.45em)A triple with a nonlinear response

For $[a,b]=[2,8]$, $s=0$, $t=1/112$ and history $(12,87/7,411/28)$, the translated roots $z_i=p_i-5$ solve $z^3-3z=C-488$. Their ordered pressure branches cover $[3,4]$, $[4,6]$ and $[6,7]$ as $C$ ranges from $486$ to $490$. Constrain the middle pressure to $[9/2,11/2]$, leaving the outer intervals unchanged. The cubic is decreasing on the middle branch. This gives
$ cal(C)=[3893/8,3915/8], quad H(C)=108/C, quad R_*=352/564485. $
The calculation provides a separate way to check the exact result at three pressures.

#linebreak-section(9,[A stopping rule that attains the optimum])

Let $eta>0$ be the requested additive accuracy. From the rank tests alone obtain $J=[L,U] subset.eq I$, allowing inverted endpoints to signal emptiness. Test the two rational endpoints against the three matrices. Require $L<=U$ and both endpoints in $I$ before accepting.

#lead([Theorem 5 · Direct evaluation.])[
If both endpoints pass, $cal(C)=J$. The algorithm returns the exact rational heat interval $[H(U),H(L)]$, the exact optimum $R_*$ and a rational six-vector whose entries sum to $N F$. Its simultaneous error bound $J_6$ satisfies
$ R_*>0 quad ==> quad J_6=R_*, quad quad R_*=0 quad ==> quad 0<=J_6<eta/2. $
]

#proof[Convexity in Lemma 2 proves the first assertion. Theorem 4 gives the price. Set $delta=min(eta,2R_*)$ for $R_*>0$ and $delta=eta$ otherwise. Evaluate the midpoint $hat(H)$ exactly. Compute a rational interval for $N E$ of half-width $r_E<delta/2$ with midpoint $hat(W)$. The returned vector is
$ (G-16N t-hat(H), hat(H),16N t,hat(W)-G,N B-hat(W),N(F-B)). $
It sums to $N F$ exactly. Coordinate errors are at most
$ (R_*,R_*,0,r_E,r_E,0). $
Take $J_6=max(R_*,r_E)$. The chosen $delta$ makes $r_E<R_*$ when $R_*>0$. If the pressure uncertainty vanishes the remaining bound is strictly less than $eta/2$.]

== 9.1#h(.45em)How the rational enclosure is computed

For $x=x_j$ let $P_n$ truncate the power series for $exp(-2x)(1+x)/(1-x)$ through degree $n$. The two factors
$ ((1-x)P_n (x))/(1+x), quad ((1-x)P_n (x)+x^(n+1))/(1+x) $
bound $exp(-2x)$ on the permitted step range. Multiply lower and upper factors separately. Then multiply their complements by $2N/(3b+4)$, reversing endpoints. We use the verified bounds from WP 01 and the order
$ n=floor(log_14 ceil((2(N+1))/((3b+4)delta))). $
This suffices for the strict half-width test, including empty schedules. It is a sufficient order. A smaller order can sometimes meet the same requirement.

#tight[One can use a narrower exponential enclosure if its strict half-width bound has been checked. The figures reported here use the original one, so that both paths can be compared with the same underlying solver.]

== 9.2#h(.45em)Small ambiguity can call for more work

Taking $delta=eta$ would compute the same heat endpoints. It could nevertheless leave $r_E>R_*$. In the three-pressure example, set $eta=1/256$. The formula gives order one if the only requirement is additive accuracy. With $R_*=352/564485$ the direct procedure chooses order two. In the four-pressure test of Section 11 it chooses order three at the same tolerance.

The distinction matters for a measurement campaign. Tighter pressure observations may shrink the uncertainty in the two physical entries by many orders of magnitude. The effort needed to attain this smaller radius in the signed terms can increase. At zero radius we retain the requested positive tolerance.

#linebreak-section(10,[When an endpoint fails])

== 10.1#h(.45em)The total procedure

A rejected corner need not imply inconsistency. In Section 1, replacing the observations by two copies of $[2,8]$ leaves $J=[55,121]$. The value $121$ fails the real-root test but the products $[55,64]$ are all feasible. This is a reason to preserve an existence test.

#lead([Theorem 6 · Rational comparison and enclosure.])[
For every input satisfying Section 2 and the schedule restrictions, the solver terminates. It either certifies inconsistency or returns a balanced rational six-vector and a simultaneous bound with
$ R_*<=J_6<R_*+eta. $
For any rational $R$, both the unrestricted and the realizable minimum can be compared with $R$ exactly, including equality. The comparison is with the optimum, even if the returned bound is larger.
]

#proof[Check Theorem 5 first. If this fails, pass the affine band $-U<=-C<=-L$ to the solver of WP 02, Sections 6 and 7. By Theorem 1 the solver sees exactly the compatible trains. Its existence test covers equalities, including singular matrix contacts. If feasible, it encloses the two extreme products from outside until the excess of either heat endpoint is below $eta$. Their midpoint has worst error at most their half-width $r_H<R_*+eta$. Using $delta=eta$ in Section 9.1 gives $J_6=max(r_H,r_E)$. The lower bound is Theorem 4. The same theorem transfers the exact comparison to the realizable minimum.]

== 10.2#h(.45em)Why a comparison at equality can stop

A test using only increasingly accurate enclosures can run forever at a tie. For $A=64t e_(N-1)>0$, equality with a nonnegative target means
$ l = u/(1+(2R/A)u). $
The comparison routine uses the active boundary polynomials for one endpoint and the rational transformation of the other. It checks common roots by a greatest common divisor and shrinking brackets, excluding other roots by separation. The feasibility test uses symmetric elimination and polynomial inequalities on both halves of a shrinking box. The proof of termination and the cases $A=0$, $R<0$ are inherited from WP 02.

For the example of Section 1 at $eta=1/100$, the full solver encloses the product in $[479/8,253/4]$. Its bound $3456/848309$ exceeds $8/2205$. Both procedures answer equality at $8/2205$. Only direct evaluation certifies this particular returned vector at the exact target.

== 10.3#h(.45em)A diagnostic for repeated roots

With two copies of each pressure in $2,5,8$ and six corresponding singleton intervals, the unknown product is fixed. The direct check nevertheless fails. Near a double root the sign variation can change on just one side of the contact. The rank tests alone need not pin both ends of the product interval before the matrix conditions are used. The general method correctly returns zero for the optimal loss.

This is a limitation of the chosen shortcut. A known exact pressure $w$ also implies $F_C (-w-3)=0$, which would give $C=-c_w$ immediately. Section 11 reports the tested procedure without this further shortcut.

#linebreak-section(11,[Reproducible comparisons])

== 11.1#h(.45em)Independent rational checks

Run `python3 verify.py raw-rank --keep`, then `python3 -B examples/check_raw_rank.py` from the research directory. Of 232 replies, 64 used the direct procedure, 23 the full procedure, 52 returned rank tests and 52 returned clipped intervals. The remainder comprised 23 inconsistent observations, 7 domain rejections and 11 syntax rejections. Of the direct replies, 42 had strictly positive risk. All matched the exact optimum. The 162 threshold comparisons used ties and offsets of $2^(-71)$.

For two and three pressures the independent calculations use Sections 1 and 8.3. For separated windows with one root each, alternating weak signs at their endpoints give necessary bounds. They suffice because the disjoint intervals already account for all $N$ roots. In a fourth family the exact readings themselves fix the pressures. The cases reach $N=16$. For the finite-volume terms the checker builds coefficients by multiplying truncated series and checks the exponential against independent alternating bounds.

== 11.2#h(.45em)Paired timings

For each case, `examples/compare_raw_rank.py` invokes both paths in a single Lean 4.19.0 interpreter on an Apple M4 Max. After one unmeasured pair per input, it alternates invocation order for six pairs. The table gives median wall times in milliseconds, including text I/O, with the solver running alongside other builds. Python verification and interpreter startup are excluded. A comparison request asks about three targets bracketing the exact risk. The tolerance is $2^(-j)$.

#tight[
#align(center,table(columns:(33pt,33pt,59pt,61pt,65pt,66pt,59pt),align:right,
[$N$],[$j$],[Direct],[Full],[Direct + 3],[Full + 3],[Depth],
[2],[8],[3.04],[28.86],[3.23],[1076.62],[9],
[2],[16],[2.55],[50.61],[3.53],[1069.54],[17],
[3],[8],[9.48],[167.98],[5.91],[3316.45],[12],
[3],[16],[8.53],[239.10],[9.02],[3382.59],[20],
[4],[8],[12.80],[739.70],[14.24],[8268.38],[14],
[4],[16],[14.03],[987.52],[11.45],[7807.55],[22],
))
]
#caption([Table 4.])[First two timing columns request an enclosure. The next two add the three comparisons. The last column gives the product bisection depth on the full path. The direct path uses zero bisections.]

We selected these inputs because direct evaluation succeeds on them. Both paths derive the same rank cuts and use the same requested accuracy. The general path also supports nonconvex records and can return a larger enclosure. Its equality procedure dominates some timings. We did not benchmark a specialized interval-only bisection. The results do not estimate a speedup for a fluid solver, for arbitrary inputs or for compiled native code.

== 11.3#h(.45em)Inputs behind Table 4

The two-pressure and three-pressure data are those of Sections 1 and 8.3, with a single step. For four pressures take $s=0$, $[a,b]=[2,8]$, steps $(1/448,0,3/448)$ and
$ M=(16,116/7,9917/504,19367/504). $
The eight endpoints in alternating lower and upper order, scaled by $36$, are
$ (85,91,146,151,205,214,266,275). $
The direct report has a strictly smaller certified bound than the full report on all six enclosure inputs. The individual durations and exact fractions are in `records/raw-rank`.

#linebreak-section(12,[Prior work and verification])

== 12.1#h(.45em)Which steps have precedents?

Fixing coefficients of a real-rooted polynomial leads to a hyperbolic slice [1, 2]. The Hermite test [3] is classical. The all-real sign count is already formalized in Isabelle/HOL [4], and mathlib includes the positive-root bound [5]. Our list proof makes the dependence on the single variable coefficient executable. Interval uncertainty and restrictions on nesting have long been studied in computing statistical quantities [6, 7]. Conditional minimax recovery and its radius are established tools [8].

The claim for review concerns the combination of unknown label matching, two *original ranked inequalities* preserving the full history-constrained set, and the consequences for attainable six-entry reports. The argument for retaining interval endpoints is elementary once the scalar geometry is known. We have not established historical priority.

== 12.2#h(.45em)Evidence in Lean

The namespace is `Kasumi.RawRank`. The file names in Table 5 carry prefix `RawRank`. The accompanying `claims.tsv` maps the statements and their dependencies to declarations.

#tight[
#table(columns:(90pt,129pt,1fr),
[Statement],[Modules],[Selected declarations],
[Theorem 1],[`Matching`, `Record`, `Sharp`],[`matching`, `recovery_record`, `two_sufficient`, `two_required`],
[Lemmas 2 and 3],[`Corners`, `Positive`, `Ranks`],[`test_real`, `count`, `sign_count`],
[Sections 5–6],[`Horner`, `Cuts`, `Fold`],[`at_edge`, `exact_cut`, `pack_exact`],
[Theorem 4],[`Realizable`],[`harmonic_heat`, `no_penalty`],
[Theorem 5],[`Optimal`, `Bound`],[`sharp_selected`, `entire_bound`],
[Theorem 6],[`Digital`, `Verified`],[`termination`, `absent`, `verified`],
)
]
#caption([Table 5.])[Lemma 2 uses the earlier `PressureScan` and `Condition` results. The existential assertion in Theorem 4 uses `RealCenter`. The uniqueness remark there follows from strict decrease on paper.]

For example, the sign-count equality is proved for a factored list of real roots. The product code needs no numerical estimates of those roots. Its cast lemmas transport rational Horner coefficients to that real identity. In the decision theorem the inputs are checked by a Boolean predicate, and a rejected measurement is distinguished from an empty compatible set.

#tight[
The 31 new modules contain 119 named results. The recorded verification reused 471 checked local modules, inspected all 2,456 named results and replayed 4,928 theorems including generated ones. It used trust level zero and Lean 4.19.0, allowing only propositional extensionality, classical choice and quotient soundness. Parsing, external data, timings and the independent tests are outside the Lean statements.
]

== References

#tight[
#ref(1)[A. Lien. Hyperbolic polynomials and starved polytopes. #link("https://arxiv.org/abs/2307.03239")[arXiv:2307.03239].]
#ref(2)[C. Riener and R. Schabert. Linear slices of hyperbolic polynomials and positivity of symmetric polynomial functions. #link("https://arxiv.org/abs/2203.08727")[arXiv:2203.08727].]
#ref(3)[M. B. Nathanson. The Hermite–Sylvester criterion for real-rooted polynomials. #link("https://arxiv.org/abs/1911.01745")[arXiv:1911.01745].]
#ref(4)[W. Li and L. C. Paulson (2019). Counting polynomial roots in Isabelle/HOL. #link("https://doi.org/10.1145/3293880.3294092")[CPP 2019].]
#ref(5)[Lean community. #link("https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/RuleOfSigns.html")[Polynomial rule of signs], mathlib documentation.]
#ref(6)[S. Ferson et al. (2005). #link("https://scholarworks.utep.edu/cs_techrep/342/")[Exact bounds on finite populations of interval data]. _Reliable Computing_ 11.]
#ref(7)[V. Kreinovich and G. Xiang. #link("https://scholarworks.utep.edu/cs_techrep/197/")[Fast algorithms for computing statistics under interval uncertainty]. UTEP-CS-07-49a.]
#ref(8)[M. Ettehad and S. Foucart. Instances of computational optimal recovery. #link("https://arxiv.org/abs/2004.00192")[arXiv:2004.00192].]
]
