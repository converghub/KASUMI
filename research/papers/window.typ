#import "style.typ": *
#show: paper.with(
  id:"WP 12",
  title:"How many gaps can unlabelled pressure intervals create?",
  short:"Exact matching and the cost of a realizable heat estimate",
  date:"27 December 2026",
)

#label("Abstract") \
An exact history fixes the first $N-1$ power sums of $N$ pressure ratios. Each of $N$ sensors gives a closed interval, but the correspondence is lost. We show that the possible shifted products have at most $floor((N-1)/2)$ internal gaps and construct rational data attaining that bound. This sharp count is a mathematical proof on paper. Separately, we verify in Lean a solver for arbitrary nesting, repeated roots and isolated feasible products. It converts the matching problem to one closed interval with at most $N$ open exclusions before testing physical feasibility. In a prescribed three-phase shock train it returns six energy estimates, a simultaneous error bound and exact decisions for two minimax risks. Three nested intervals can double the cost of requiring a realizable estimate. In one family we decide exact rational calibration and approximate every requested rational factor in $[1,2]$.

#mini[Keywords #h(5pt) Interval matching · Real-rooted polynomials · Conditional recovery · Shock heating]

= 1#h(.65em)The same extremes can hide different costs

Three pressure ratios in $[2,8]$ sum to $15$ and their squares sum to $81$. Three sensors return
$ [4,6], quad [5-w,5+w], quad [2,8], quad 1<=w<=2. $
The matching is unknown. Write $C=product_i (p_i+3)$. At time $1/112$, shock heat is $H=108/C$. Every row below reaches the same two extremes of $H$.

#let dot(x,y,c) = place(top+left, dx:x - 2.6pt, dy:y - 2.6pt, circle(radius:2.6pt,fill:c))
#block(width:100%, height:121pt, above:11pt, below:0pt)[
  #for (i,w,v,k) in ((0,[$1$],2,[$2$]),(1,[$3/2$],1.125,[$1215/779$]),(2,[$2$],0,[$1$])) {
    let y=28pt+i*30pt
    place(top+left,dx:5pt,dy:y - 4pt, [$w = #w$])
    place(top+left,dx:82pt,dy:y,line(length:268pt,stroke:0.8pt+rule))
    let intervals=if v==0 {((0,4),)} else {((0,2 - v),(2+v,4))}
    for (l,r) in intervals {
      if l < r {place(top+left,dx:82pt+l*67pt,dy:y,line(length:(r - l)*67pt,stroke:3pt+teal))}
      dot(82pt+l*67pt,y,teal)
      dot(82pt+r*67pt,y,teal)
    }
    place(top+left,dx:366pt,dy:y - 4pt,box(width:76pt,align(center,k)))
  }
  #for j in range(5) {
    place(top+left,dx:65pt+j*67pt,dy:1pt,box(width:34pt,align(center,mini(str(486+j)))))
  }
  #place(top+left,dx:366pt,dy:1pt,box(width:76pt,align(center,mini[Risk ratio])))
  #place(top+left,dx:215.45pt,dy:16pt,line(end:(0pt,82pt),stroke:(paint:rust,thickness:.9pt,dash:"dashed")))
  #place(top+left,dx:107pt,dy:103pt,box(width:217pt,align(center,mini[Product giving the heat midpoint])))
]
#caption([Figure 1.])[Green marks all feasible products. The dashed line is the harmonic mean of $486$ and $490$. The risk ratio compares the best estimate from a compatible train with the best unrestricted estimate.]

With $w=1$ only $(3,6,6)$ and $(4,4,7)$ survive up to permutation. Reporting the midpoint of their two heats halves the worst error relative to committing to either train. With $w=2$ a compatible train attains that midpoint. Section 8 explains why a single assignment constraint changes the cost so much.

#lead([The problem in one dimension.])[
The history alone permits one closed product interval. A missing label can split it, and a rational datum can survive as an isolated point. For $N=5$ the largest possible number of pieces is three. For $N=15$ it is eight. The construction in Section 6 gives every size with rational endpoints.
]

Sections 3 and 4 derive the data reduction used in the program. Sections 5 and 6 count the genuine gaps by a separate argument. Sections 7–9 connect the geometry to recovery, including a calibration target that is approachable yet impossible to realize exactly. The final sections describe the checks and the limits of the evidence.

#linebreak-section(2,[What the history identifies])

== 2.1#h(.45em)The observation model

Take $N>=2$ effective pressure ratios $p_i in [a,b]$ with $1<a<=b$. These are real numbers indexed from zero, with repetitions allowed. Let $P_j=sum_i p_i^j$ and $P_0=N$. In the opposed shock trains of KASUMI WP 01, the sampling time $s$ and prediction time $t$ belong to $[0,T]$, where
$ T=1/(32(1+(a+3)/(2(a-1)))). $
The data include an exact history $M_0,...,M_(N-1)$ with
$ M_0=4N, quad M_j-M_(j-1)=(2T+s)(P_j+3P_(j-1)), quad 1<=j<N. $
Read this recurrence in increasing order to recover $P_1,...,P_(N-1)$. Each of the $N$ further readings is a pair $B_i=[L_i,U_i]$, $L_i<=U_i$. An assignment uses every reading and every pressure occurrence exactly once. Thus some permutation $pi$ must satisfy $p_(pi(i)) in B_i$ for every $i$. Only the correspondence is unknown. The input numbers are rational and intervals can extend beyond the pressure band.

When both endpoint lists can be put in the same order, WP 08 retains two ranked inequalities. Here the two endpoints stay together even if the intervals nest. For example $[2,8]$ and $[4,6]$ cannot cover $3,7$. Sorting the endpoints independently would replace them with $[2,6]$ and $[4,8]$, which can.

== 2.2#h(.45em)A single unknown coefficient

Put $lambda_i=-p_i-3$ and let $e_j$ be the elementary symmetric functions of $p_i+3$. The history determines all coefficients except the last by Newton's identities.
$ F_C (z)=product_i (z-lambda_i)=z^N+e_1 z^(N-1)+dots+e_(N-1) z+C. $
Write $I=[(a+3)^N,(b+3)^N]$. For $C in I$ let $Q_j$ be the power sums of the roots of $F_C$. Through degree $2N-1$ these are affine in $C$. In the recurrence, any term multiplying $C$ uses a power sum of degree less than $N$. With $0<=i,j<N$ form
$ A=(Q_(i+j)), quad B^+=(Q_(i+j+1)+(b+3)Q_(i+j)), $
$ B^-=(-Q_(i+j+1)-(a+3)Q_(i+j)). $

#lead([Physical test.])[
The products possible before the interval readings constitute the closed interval $D subset.eq I$ where $A,B^+,B^-$ are positive semidefinite. It may be empty or a singleton.
]

The Hermite criterion [1] detects real roots. On a real-rooted polynomial the other two forms sum squared polynomial evaluations weighted by distances from the band edges. Interpolation isolates a distinct root even with multiplicities. Positivity forces both weights to be nonnegative. Conversely those roots give the prescribed history. Affine dependence proves convexity. This argument and its rational matrix test are inherited from WP 01–02.

== 2.3#h(.45em)Scope of the model

The physical statements refer to the prescribed opposed fronts, slip and transverse shear of WP 01. The phases have shifted pressures and exponent two, and the solid acts as an isotropic fluidized continuum. A train may be translated and the transverse shear profile varied within the family. The estimator receives neither the profile nor a reference flow field.

The projected finite-volume row in Section 7 is common to all compatible trains. The result concerns integrated increments on this row. Extending it to arbitrary moving rigid bodies, to general vortex–shock interactions, or to errors in the initial power sums requires further analysis.

#linebreak-section(3,[From missing labels to two moving counts])

For any lower endpoint $l$ and any upper endpoint $u$ with $l<=u$, define
$ S(l,u) = {i : l<=L_i <= U_i <= u}, quad d(l,u)=abs(S(l,u)). $
At a product $C in D$, its multiset of pressures is unique. Let $s_l (C)$ count pressures strictly below $l$, and $t_u (C)$ those strictly above $u$. Repeated entries contribute once per occurrence. Their sum is the number outside $[l,u]$.

#lead([Lemma 1 · Interval quotas · Lean.])[
An assignment exists exactly when every such pair satisfies
$ d(l,u)+s_l (C)+t_u (C)<=N. $
]

#proof[The $d$ windows wholly inside $[l,u]$ need $d$ distinct occurrences there. For sufficiency take any subset of windows. Split their union into connected components. Each component is a closed interval between a lower and an upper endpoint of the selected windows. The quota supplies at least as many pressure occurrences in that component as selected windows in it. Summing over disjoint components verifies Hall's condition [2]. Since both sides have size $N$, the matching is a bijection.]

The Lean proof splits at an uncovered point between extreme endpoints. This gives the same reduction to intervals by induction. No argument requires a choice of ordering among equal pressures.

== 3.1#h(.45em)A single change at a fixed threshold

For a rational cutoff $v$, translate $F_C$ and keep the coefficients in ascending powers,
$ F_C (y-v-3)=product_i (y+p_i-v)=C+c_v + sum_(j=1)^N b_(v,j) y^j. $
Only the constant varies. For a list $q$ let $V(q)$ count sign changes after deleting zeros. With $b_v=(b_(v,j))_(j=1)^N$ and $tilde(b)_v=((-1)^j b_(v,j))_(j=1)^N$ we have
$ s_v (C)=V(C+c_v,b_v), quad t_v (C)=V(C+c_v,tilde(b)_v). $
These identities use the all-real case of Descartes' rule [3]. Positive roots of the translated polynomial correspond to pressures below $v$. Reflection counts those above. Zero roots are excluded. In WP 08 the identities are proved from factored lists and rational translations.

For either tail let $z$ be its first nonzero entry. The count is the variation of the tail plus one precisely when $(C+c_v)z<0$. Thus each count has an integer base and at most one extra unit on a strict ray. The equality case matters. At $C=-c_v$ the extra unit vanishes regardless of the number of zero coefficients.

#tight[#slot([Implementation.])[The two tails for each window endpoint are independent of $C$. The table stores the needed orientation, the constant variation and one rational threshold. It evaluates counts as pressure statements only after imposing the physical test.]]

== 3.2#h(.45em)Two steps in the three-pressure example

For the two identical windows $[4,6]$ at $w=1$, take the quota on that very interval. It has $d=2$. The polynomial in the pressure cutoff $q$ has value $F_C (-q-3)=C-488-(q-5)^3+3(q-5)$. The strict counts are
$ s_4 (C)=bold(1)_{C<490}, quad t_6 (C)=bold(1)_{C>486}. $
Inside $(486,490)$ both extra units are active and the quota fails by one. At $486$ the two equal pressures are $6$, and at $490$ they are $4$. At each end the strict count on one side falls to zero. Replacing either strict comparison by a weak one would remove an entire compatible train.

#linebreak-section(4,[A finite record for arbitrary nesting])

#lead([Theorem 2 · Compact record · Lean.])[
The $N$ paired readings give one closed rational box $J_C$ and a list of at most $N$ open intervals $(a_j,b_j)$. The compatible products are exactly
$ cal(C)= (D inter J_C) without union_j (a_j,b_j). $
An inverted box encodes impossibility. Each exclusion is one polynomial condition of degree at most two. The construction preserves all compatible trains, including repeated roots and isolated solutions.
]

== 4.1#h(.45em)Local rules

Write $s_l=s_0+epsilon$ and $t_u=t_0+delta$ with $epsilon,delta in {0,1}$ as in Section 3. The integer $h=N-d-s_0-t_0$ is the remaining capacity. A missing step contributes zero.

#table(columns:(64pt,142pt,1fr),align:(center,left,left),
[Capacity],[Required condition],[Effect on products],
[$h<0$],[Impossible],[Set the box to $[1,0]$.],
[$h=0$],[Both extras vanish],[Apply two weak half-line tests.],
[$h=1$],[At least one vanishes],[Take the union of two weak half-lines.],
[$h>=2$],[Always passes],[Keep the current box and exclusions.],
)
#caption([Table 1.])[An absent step counts as zero. Rays with the same orientation combine into one. Opposite rays leave at most one forbidden open interval.]

#proof[There are at most $N^2$ endpoint pairs. Table 1 gives at most $2N^2$ rules. Intersect the half-lines with $I$ and delete empty exclusions. Keep the inclusion-maximal open intervals, one copy each. Two retained intervals cannot share a left endpoint or share a right endpoint, since that would give containment. Every left endpoint consumes a tag for a test $C<=a_j$. Every right endpoint consumes a tag for a test $C>=b_j$. The $2N$ endpoint occurrences supply all tags, with orientation distinguishing coincident values. Each retained interval needs two distinct tags. This proves the bound.

For an open exclusion use $(C-a_j)(C-b_j)>=0$. On $I$ an absolute coefficient majorant supplies a redundant rational upper bound. A single affine band expresses $J_C$. Applying Lemma 1 on $D$ proves exactness.]

== 4.2#h(.45em)The record precedes the physical test

In Section 1 at $w=1$ the program returns $J_C=[470,506]$ and the exclusion $(486,490)$. Intersecting with $D=[486,490]$ leaves exactly two points. For $w=3/2$ the exclusion becomes $(3895/8,3913/8)$. The compact list can contain overlapping intervals. It never fills a shared endpoint of two touching open exclusions. A separate rational product query tests the record and all three matrix inequalities.

#tight[The size bound counts retained inequalities. It does not bound coefficient bit lengths or running time. The simple implementation scans the input to count contained windows for each pair.]

== 4.3#h(.45em)An exact product query

Given rational $q$, first require $q in J_C$ and, for every exclusion, either $q<=a_j$ or $q>=b_j$. Next apply the three matrix tests at $q$, with the original product box. A positive answer certifies the existence of real pressures realizing all the observations and $C=q$. This is the equivalence proved by `point_decision`.

For the repeated windows of Section 3, the record alone accepts $485$ as well as $486$. The matrix test rejects $485$. The full solver tests existence over the entire real product range, without assuming a rational witness.

#linebreak-section(5,[A sharp bound on genuine gaps])

#lead([Theorem 3 · Mathematical proof, outside the Lean audit.])[
For any nonempty set $cal(C)$ in Theorem 2, the number of connected components of $[min cal(C),max cal(C)] without cal(C)$ is at most $floor((N-1)/2)$. This is attained for each $N>=2$ with rational input data. Singleton components of $cal(C)$ separate gaps just as intervals of positive length do.
]

This counts missing products between feasible extremes. Theorem 2 counts syntactically retained exclusions before clipping or taking their union. We prove the upper bound here and sharpness in Section 6.

== 5.1#h(.45em)A saturated block must move by one rank

Suppose there are $m>0$ gaps. Choose feasible $C_0<dots<C_m$, one per component in increasing order. In gap $j$, between $C_(j-1)$ and $C_j$, choose $x_j$ outside the finite set of endpoint thresholds. It lies in $D$ by convexity. Pick a violated quota of Lemma 1 at $x_j$ and let $S_j$ be its set of $d$ contained windows. Necessarily $d>=1$.

For this quota put $s=s_l (x_j)$ and $r=N-t_u (x_j)$. Exactly $r-s$ ranks lie in the interval. The count outside is larger at $x_j$ than at any feasible sample on either side. Each strict count is constant or has one extra unit on a ray. Hence both extras are active at $x_j$, one on a right ray and one on a left ray. At every earlier sample only the left-ray extra is active. At every later sample only the right-ray extra is active. Consequently $d=r-s+1$ and the quota is tight at every sample.

#table(columns:(124pt,80pt,80pt,1fr),align:(left,center,center,left),
[Right-ray extra],[Earlier ranks],[Later ranks],[Parity at $x_j$],
[Below $l$],[$[s-1,r)$],[$[s,r+1)$],[$s$ even, $r$ odd],
[Above $u$],[$[s,r+1)$],[$[s-1,r)$],[$s$ odd, $r$ even],
)
#caption([Table 2.])[Use half-open blocks of integer ranks starting from zero. At each sample every valid assignment sends precisely $S_j$ onto the displayed block.]

For the first row $F_(x_j) (-l-3)>0$ and $F_(x_j) (-u-3)<0$, by the orientations of the two active rays. The signs are $(-1)^s$ and $(-1)^r$ since $x_j$ avoids contacts. The second row reverses both signs. Thus every earlier rank block starts and ends at odd integers, with the upper endpoint excluded. There is no parity assumption at the sample products themselves.

== 5.2#h(.45em)Independent switches

Let $Pi_i$ be any permutation matrix from window labels to sorted ranks at $C_i$, breaking ties by occurrence. Put $v_j=bold(1)_(S_j)$. Table 2 implies $(Pi_i-Pi_(i-1))v_j=0$ for $i!=j$, whereas the image for $i=j$ is nonzero. Applying these differences to a linear relation proves the $v_j$ independent. But $Pi_0 v_j$ are sums of pair indicators for ranks $(1,2),(3,4),...$ wholly inside $0,...,N-1$. There are only $floor((N-1)/2)$ such pairs. Invertibility of $Pi_0$ gives the bound.

== 5.3#h(.45em)Why the blocks may overlap

The independence argument does not require different sets $S_j$ to be disjoint. More explicitly, any relation $sum_j c_j v_j=0$ gives
$ 0=(Pi_i-Pi_(i-1)) sum_j c_j v_j
=c_i (Pi_i-Pi_(i-1))v_i. $
The final vector factor is the difference of two distinct unit vectors at the entering and leaving ranks. This forces $c_i=0$ one index at a time. The reasoning allows arbitrary changes of matching within each saturated block, even when the feasible component is a single repeated-root product.

#linebreak-section(6,[Attainment with rational windows])

Full windows suffice for $N=2$. For $N>=3$ set $a=2$, $b=N+3$, $s=0$. Let $m=floor((N-1)/2)$ and use the history of the equally spaced pressures $x_i=3+i$ with $0<=i<N$. Define
$ C_0=product_i (x_i+3), quad G(q)=product_i (x_i-q), quad C=C_0-delta. $
A pressure $q$ for this history and product solves $G(q)=delta$. Consider $0<=delta<=1/8$. At $x_i$ the value is zero. At $x_i+(-1)^(i+1)/4$ it is positive and at least $(1/4)(3/4)^2=9/64$, since at most two other factors have magnitude below one. The $N$ disjoint segments therefore each contain a root. Degree forces exactly one in each segment. All roots are in the pressure band and realize the history by Section 2.

The even ranks decrease from their initial values and the odd ranks increase. Indeed, along each directed segment any two heights in $[0,1/8]$ are met in order, by continuity and uniqueness. This argument needs no derivative estimate.

== 6.1#h(.45em)Two readings per switch

For $j=0,...,m-1$ choose two rational thresholds $l_j$ and $u_j$ inside the directed segments of *even* ranks $2j$ and $2j+2$, respectively. Prescribe
$ 0<alpha_(m-1)<beta_(m-1)<dots<alpha_0<beta_0<1/8, quad
 alpha_j=G(l_j), quad beta_j=G(u_j). $
To do this, prescribe successive disjoint open bands of heights in the displayed order. Each has a nonempty relatively open preimage on its segment and so contains the image of a rational point. Bisection until the image enters the desired band suffices.

Use two copies of $[l_j,u_j]$ for each $j$, and add $N-2m$ full windows. Only ranks $2j,2j+1,2j+2$ can meet this pair. The middle one always does. The first qualifies for $delta<=alpha_j$ and the last for $delta>=beta_j$. Thus $(alpha_j,beta_j)$ is impossible. Outside all these open intervals use the middle rank and whichever even rank qualifies.

#let rankmark(x,y,t) = {
  dot(x,y,teal)
  place(top+left,dx:x - 10pt,dy:y - 19pt,box(width:20pt,align(center,mini(t))))
}
#block(width:100%,height:90pt,above:10pt,below:1pt)[
  #for (i,t) in ((0,[0]),(1,[1]),(2,[2]),(3,[3]),(4,[4])) {
    rankmark(150pt+i*63pt,18pt,t)
  }
  #for (j,t,a,b,e) in ((0,[Before both gaps],0,2,4),(1,[Between gaps],0,3,2),(2,[After both gaps],1,3,0)) {
    let y=34pt+20pt*j
    place(top+left,dy:y - 4pt,mini(t))
    place(top+left,dx:150pt+a*63pt,dy:y,line(length:63pt,stroke:3pt+teal))
    place(top+left,dx:150pt+b*63pt,dy:y,line(length:63pt,stroke:3pt+rust))
    dot(150pt+e*63pt,y,grey)
  }
]
#caption([Figure 2.])[$N=5$. Green and rust segments join the two ranks assigned to a duplicated window. The grey point goes to the full window. Rows follow increasing $delta$.]

#proof[At each allowed height the groups choosing their left rank form a prefix, and those choosing their right rank form a suffix. Thus no even rank is used twice. Fill the remaining ranks with the full windows. All $m$ excluded intervals are separated by feasible products and bounded by feasible products. This proves attainment and completes Theorem 3.]

== 6.2#h(.45em)A reproducible instance of Figure 2

At $N=5$ the initial pressures are $3,4,5,6,7$, $C_0=30240$ and the history is $(20,145/7,685/28,1275/28,681/4)$. Use two copies of each pair below plus $[2,8]$.
$ [6137/2048,1273/256], quad [1279/256,3583/512]. $
Their forbidden $delta$ intervals are approximately $(0.08262,0.10927)$ and $(0.01562,0.04668)$. The exact endpoints come from $G$ at the four fractions. In `sharp5_check`, the program probes all four contacts and the midpoints of the intervening intervals.

#linebreak-section("6.3",[Retaining exactly the genuine gaps])

#lead([Corollary · Mathematical proof, outside the Lean audit.])[
After a feasibility check and at most two rational point queries per retained exclusion in Theorem 2, one can produce a rational box with the *fewest* open exclusions relative to the fixed physical interval $D$. For consistent observations this number equals the number of gaps in Theorem 3.
]

Sort the exclusions and merge pairs that overlap on an open interval. Two intervals that only share an endpoint remain separate. Write $X=D inter J_C$ and $Y$ for the feasible set after deleting the merged intervals. If $Y$ is empty, report inconsistency. Otherwise consider a merged open interval $(l,u)$.

#table(columns:(66pt,66pt,1fr),align:(center,center,left),
[$l in Y$],[$u in Y$],[Action using the original record],
[Yes],[Yes],[Keep the open interval.],
[Yes],[No],[Replace the upper box endpoint by its minimum with $l$.],
[No],[Yes],[Replace the lower box endpoint by its maximum with $u$.],
[No],[No],[Discard this interval.],
)

#proof[No merged endpoint lies inside another exclusion. Thus endpoint membership in $Y$ agrees with membership in $X$. If both endpoints pass, the whole interval between them belongs to $X$ before deletion and constitutes one genuine gap. If only $l$ passes, convexity of $X$ rules out products in $X$ at or above $u$, so the box can end at $l$. The other one-sided case is symmetric. If neither passes, any intersection with $X$ would force $X subset.eq (l,u)$, contradicting $Y!=emptyset$. Finally any representation by a box and open intervals must exclude at least one interval per gap. A single open interval meeting two gaps would also remove a feasible product between them.]

== 6.4#h(.45em)A contact that must survive

In the five-rank example, keep the history and use two copies of $[3+epsilon,319/64]$, two of $[321/64,7-epsilon]$ and the full window. At $epsilon=0$ two open exclusions touch at $C=30240$. That product is feasible and is isolated on both sides. The local argument in Section 6 applies down to $delta=-1/8$ as well. At the opposite ends of the quarter-unit neighborhoods the signs reverse and the same lower bound on absolute values holds.

#block(width:100%,height:100pt,above:14pt,below:0pt)[
  #let a=4/64 - 5/calc.pow(64,3) + 1/calc.pow(64,5)
  #let d=1/1024
  #let z=d*(1+d)*(2+d)*(3+d)*(4+d)
  #for (i,t,r) in ((0,[$-1/1024$],z),(1,[$0$],0),(2,[$1/1024$],-1)) {
    let y=25pt+i*28pt
    place(top+left,dx:4pt,dy:y - 4pt,[$epsilon = #t$])
    place(top+left,dx:104pt,dy:y,line(length:324pt,stroke:1pt+rule))
    for (l,u) in ((-0.125,-a),(-r,r),(a,0.125)) {
      if l <= u {
        let x=266pt+l*1296pt
        if l < u {place(top+left,dx:x,dy:y,line(length:(u - l)*1296pt,stroke:3pt+teal))}
        dot(x,y,teal)
        dot(266pt+u*1296pt,y,teal)
      }
    }
  }
  #for (x,t) in ((104pt,[$-1/8$]),(266pt,[$0$]),(428pt,[$1/8$])) {
    place(top+left,dx:x - 20pt,dy:0pt,box(width:40pt,align(center,mini(t))))
  }
]
#caption([Figure 3.])[Feasible $C-30240$ in the local interval, with the middle component shrinking to a point and then disappearing. The program's optional `reduce` mode implements the corollary. This postprocessing does not enter the certified recovery procedure.]

#tight[For a concrete test set $q=1/64$. The outer edges of the gaps lie $q(1-q^2)(4-q^2)$ from $30240$. With $epsilon=-d$ and $d=1/1024$, the central interval reaches $d(1+d)(2+d)(3+d)(4+d)$ on each side. At zero its endpoints meet. Strictly positive overlap of the open intervals then removes the point. Both the original record and the reduced record were checked against independent interval images in all three cases.]

#linebreak-section(7,[Reports and strict error targets])

The energy increase is $G=4t(P_1+3N)$. Interphase friction produces $W=16N t$. Shock heat above isentropic compression to the same density is
$ H(C)=4t sum_i (p_i-1)^2/(p_i+3)=4t(P_1-5N)+(64t e_(N-1))/C. $
Only the first two entries of the following balance vary with $C$. Take rational time steps $h_j>=0$ summing to $t$. With $rho=(3b+4)/2$, $x_j=(128 h_j)/(17rho)$ and $U(v)=N(1-v^2)/rho$, define the three total increments of the projected row,
$ E=U(exp(-sum_j x_j)), quad B=U(product_j (1+x_j)^(-1)), quad F=U(product_j (1-x_j)). $
They correspond to the semidiscrete evolution, backward Euler and the stopped predictor. The six entries in order are
$ (G-W-H, H, W, E-G, B-E, F-B). $
The first entry is reversible compression work. The last three entries are signed spatial, temporal and iteration errors. Their sum is $F-G$.

== 7.1#h(.45em)Two radii for one set of observations

Suppose $cal(C)$ is nonempty, with extrema $l,u$. The loss is the largest absolute coordinate error over the six entries and all compatible trains. Write $h=(H(l)+H(u))/2$. For an unrestricted real report and a report equal to the six exact values of some compatible train, respectively, the optimal losses are
$ R=(H(l)-H(u))/2, quad R_"fit"=R+min_(C in cal(C)) abs(H(C)-h). $
The two extremes force at least $R$ in the shock coordinate. Using $h$ in both affected entries achieves it. Committing to a train shifts that midpoint by the absolute deviation displayed above. Compactness gives attainment. Thus $R<=R_"fit"<=2R$, with equality of both risks when $R=0$ or the heat midpoint is feasible.

#lead([Theorem 4 · Rational output · Lean.])[
For each accepted input and rational $eta>0$, the algorithm certifies inconsistency or supplies a rational six-entry report summing to $F$ with a simultaneous bound $R<=J<R+eta$. For each rational target $K$, it decides both comparisons with $R,R_"fit"$ including equality. If $R<K$, refinement gives a bound strictly below $K$.
]

#proof[By Theorem 2 the quadratic bands are equivalent to the raw observation on every pressure train. The unrestricted and constrained decision theorems of WP 02 therefore apply to exactly this set. The solver bounds the midpoint errors for $H,E$ by $r_H,r_E$, respectively. Substitution gives componentwise bounds $(r_H,r_H,0,r_E,r_E,0)$ and $J=max(r_H,r_E)$. The enclosure theorem gives the strict excess bound. For $R<K$ progressively smaller tolerances must eventually succeed.]

#tight[The rational report estimates the unrestricted optimum. Its two comparison labels concern actual real minima. An equality label neither rounds the displayed bound nor asserts that an exact compatible train has rational energy entries.]

== 7.2#h(.45em)How equality is distinguished

When $t>0$, comparison of $R$ with $K$ reduces to comparing $1/l-1/u$ with $(2K)/(64t e_(N-1))$. The general procedure reuses the computed product brackets. It uses algebraic common-root tests to decide contacts that bisection alone cannot resolve. The realizable comparison tests whether an allowed heat lies within $K$ of both extremes and repeats the distinction for strict inequalities. At $t=0$ both losses are zero.

#linebreak-section(8,[Three nested readings emulate a sixth moment])

Use $a=2,b=8,N=3,s=0,t=1/112$ with a single step $t$. The history $(12,87/7,411/28)$ gives the two sums of Section 1. Write $z_i=p_i-5$ and $d=C-488$. Then
$ sum_i z_i=0, quad sum_i z_i^2=6, quad product_i z_i=d, quad z_i^3-3z_i=d. $
The range of $d$ is $[-2,2]$. On it, the cubic has three ordered roots in $[-2,-1]$, $[-1,1]$, $[1,2]$, counting shared endpoints twice. Outside it, two roots are nonreal.

#lead([Theorem 5 · An equivalent instrument · Lean.])[
With rational $1<=w<=2$ put $v=max(0,3w-w^3)$. Observing $[4,6]$, $[5-w,5+w]$, $[2,8]$ in unknown correspondence is equivalent to $v<=abs(d)$, and also to
$ abs(sum_i z_i^6-(60+3v^2))<=6. $
For all widths the unrestricted price is $R=2/2205$. The ratio of the optimal risks is
$ f(w)=R_"fit"/R=max(1,(243(2+v))/(488-v)). $
]

#proof[The first two windows together need two occurrences within $[5-w,5+w]$. At least one must be an outer root. Conversely, if such an outer root exists, use it for the wider window, the middle root for $[4,6]$ and the remaining occurrence for $[2,8]$. Since $z^3-3z$ increases on each outer branch, the alternatives are
$ d>=3w-w^3 quad "or" quad d<=w^3-3w. $
Squaring the cubic relation and summing gives $sum_i z_i^6=54+3d^2$. The upper side of the sixth-moment band holds automatically for $abs(d)<=2$. Its lower side gives precisely $v<=abs(d)$.

Here $H(C)=108/C$ with unchanged extremes at $486,490$. The heat midpoint occurs at their harmonic mean $488-1/122$. For $v<=1/122$ this product is feasible. Otherwise the closest heat occurs at $488-v$. Indeed the sum $H(488-v)+H(488+v)$ increases with $v$ and reaches twice the heat midpoint at $v=2$. Thus the higher of the two contact heats deviates less, or the deviations tie. Section 7 yields
$ R_"fit"=max(2/2205,108/(488-v)-108/490). $
Dividing by $R$ gives the result.]

== 8.1#h(.45em)A specialized report

The dedicated procedure uses the *known* extrema $486,490$ and chooses internal tolerance $min(eta,2R)$. The semidiscrete contribution then has radius below $R$. The rational report therefore attains $J=R$ at every width. The two decisions compare the input target directly with $R$ and $f(w)R$. This shortcut requires the history, windows, time and step just specified. The general solver still checks a supplied list of arbitrary paired windows.

#table(columns:(70pt,1fr,1fr,1fr),align:center,
[Width],[Free risk],[Realizable risk],[At $K=1/735$],
[$1$],[$2/2205$],[$4/2205$],[`LT/GT`],
[$3/2$],[$2/2205$],[$54/38171$],[`LT/GT`],
[$2$],[$2/2205$],[$2/2205$],[`LT/LT`],
)
#caption([Table 3.])[The first label compares the free risk with the target. The second compares the realizable risk. Even a positive-length interval of feasible products on each side of the gap can give different answers.]

#linebreak-section(9,[Which factors have rational settings?])

The real curve $w mapsto max(0,3w-w^3)$ on $[1,2]$ covers $[0,2]$ by continuity. A rational instrument setting raises a separate question. Can a prescribed rational risk ratio be produced *exactly* in this family?

#lead([Theorem 6 · Calibration and obstruction · Lean.])[
For rational $k in [1,2]$ and $n in NN$ the algorithm returns rational $l<=u$ in $[1,2]$ with
$ f(u)<=k<=f(l), quad f(l)-f(u)<=2^(-n). $
It also decides whether $f(w)=k$ has a rational solution there, and returns one if it exists. The target $3/2$ is impossible even though it can be approximated arbitrarily well.
]

== 9.1#h(.45em)Two one-sided approximations

#proof[For $1<=l<=u<=2$, factor the cubic difference to obtain
$ 0<=v(l)-v(u)<=9(u-l), $
where $v$ denotes the clipped cubic. In fact $l^2+l u+u^2-3 in [0,9]$, and clipping can only reduce a difference. For $0<=x<=y<=2$ the difference between the two unclipped rational prices at $y$ and $x$ is
$ (119070(y-x))/((488-x)(488-y)) <= 5/9 (y-x). $
The maximum with one preserves the bound, so $0<=f(l)-f(u)<=5(u-l)$. Starting with $[1,2]$, move the lower end to the midpoint if its price exceeds $k$ and otherwise move the upper end. After $n+3$ steps the width is $2^(-n-3)$, giving the two stated inequalities.]

== 9.2#h(.45em)Exact reconstruction from a single grid

For $k=1$ return $w=2$. For $k>1$ the active equation is
$ 3w-w^3=g(k)=(488k-486)/(243+k). $
It has at most one solution on $[1,2]$ by strict decrease. Let $D$ be the positive reduced denominator of $g(k)$. Any rational solution $w=a/b$ in lowest terms obeys
$ D=b^3, quad 3w-w^3=(3a b^2-a^3)/b^3, $
since no prime dividing $b$ divides $a^3$. The Lean proof uses denominator divisibility in the identity and its rearrangement.

#proof[Bisect for the bit length of $D$, so that $D(u-l)<1$. Any exact solution remains inside this bracket and has $D w$ integral. Hence the only candidate is $floor(D u)/D$. Test its membership and price exactly. At $k=3/2$ we have $g(k)=164/163$ and $5^3<163<6^3$. This rules out a rational width. The sixth-order device of WP 02 at that same $g(k)$ does attain the target. Consequently its observation set differs from every rational member of this nested family.]

== 9.3#h(.45em)Two numerical requests

For $k=1215/779$ the grid reconstruction returns $w=3/2$. In the reverse direction, for $k=3/2$ and $n=8$ the returned widths are $1567/1024$ and $3135/2048$. Their prices straddle $3/2$ with a spread below $1/256$. An impossible exact request still produces a useful pair of settings.

A cube denominator is only necessary. At $k=729/487$ we have $g(k)=1$, yet neither integer in $[1,2]$ solves the equation. The final price check is essential. The impossibility results refer exclusively to the one-parameter windows of Section 8.

#linebreak-section(10,[Independent checks and a counterexample search])

== 10.1#h(.45em)Exact interval oracles

The checker computes closed product intervals directly for each possible assignment. It intersects the images from the individual pressure ranks, then takes the union over permutations. The small families use the following substitutions with $y=p-5$, $z=y^3-3y$ and $a=2$, $b=8$. A table row specifies a complete pressure multiset for generating the exact history. Each branch is intersected with its assigned window before mapping.

#tight[#table(columns:(28pt,106pt,144pt,1fr),
[$N$],[Initial pressures],[Product as a function of $p$],[Product range],
[2],[$2,8$],[$64-y^2$],[$[55,64]$],
[3],[$3,6,6$],[$488+z$],[$[486,490]$],
[4],[$4,4,6,6$],[$3969-(y^2-1)^2$],[$[3968,3969]$],
[6],[$3,4,4,6,6,7$],[$238144-z^2$],[$[238140,238144]$],
)]
#caption([Table 4.])[For six roots the checker splits each cubic branch at $z=0$ before squaring. The resulting exact interval images require no numerical values of the irrational splitting points.]

For four roots, split at pressures $4,5,6$ and clip images to the displayed range. For six roots the endpoint $z=0$ gives three repeated roots. Counting both branches keeps each occurrence. The test for $N=5$ below uses the local exact inverse construction of Section 6, restricted to $0<=delta<=1/8$.

== 10.2#h(.45em)All window multisets on five finite grids

For each endpoint grid form all closed intervals, including points, and enumerate multisets of size $N$ with replacement. Partition the product range into all contact points and the open cells between them. Bit masks record the cells and contacts on which a given window can take a given rank. A dynamic program assigns windows to unused ranks. Intersection updates one assignment, and union combines states with the same occupied ranks. This enumeration avoids the quota reduction of Section 3.

#table(columns:(31pt,76pt,69pt,69pt,69pt,1fr),align:right,
[$N$],[Multisets],[Empty],[1 piece],[2 pieces],[3 pieces],
[2],[406],[132],[274],[0],[0],
[3],[4,060],[2,098],[1,958],[4],[0],
[4],[194,580],[127,001],[66,709],[870],[0],
[5],[201,376],[159,614],[41,090],[669],[3],
[6],[230,230],[188,575],[40,742],[904],[9],
)
#caption([Table 5.])[All 630,652 multisets obey Theorem 3. Each row includes at least one instance attaining the bound. Exact grids and counts are in `grids.json`.]

The grids contain 7, 7, 9, 7 and 6 endpoints. Counting includes sets eliminated as soon as a partial assignment becomes impossible. The search concerns these specific histories and endpoint grids. The all-size statement rests on the proof in Sections 5 and 6.

== 10.3#h(.45em)Checking the larger constructions

For the examples of Section 6 the checker intersects each window with a quarter-unit neighborhood of each initial pressure. The product image follows from the polynomial values at the ends, clipped to the chosen local product range. Uniqueness of the simple root at every permitted height justifies this clipping. A second assignment calculation propagates rational unions through the unused ranks. It verifies the construction to $N=16$ without using the program's endpoint table.

#linebreak-section(11,[Solver checks and execution cost])

== 11.1#h(.45em)What was tested

The Lean driver processed 401 requests. The Python checker matched 107 compact records and 619 point decisions, including contacts and cells on both sides of exclusions. Of 80 `reduce` requests, 62 returned the expected gap list and 18 found inconsistent data. The constructive examples use $3<=N<=16$. For them the checker compares the record on the local interval used in Section 6. The other records use the entire physical ranges in Table 4. All six permutations of the distinct windows at $w=3/2$ were tested in the general procedure.

Of 111 pairs of risk comparisons, 46 returned different labels for the two risks. Among the 222 individual comparisons, 43 were exact equalities. The cases include offsets of $2^(-71)$, empty observations, a zero horizon, a multistep schedule with a zero step, and strict refinement. The independent energy check bounds the semidiscrete exponential by alternating series and verifies the sum of all six entries exactly.

There were 48 calibration requests. Independently enumerating rational roots using numerator and denominator divisors found 10 successes and 38 impossible exact settings. All 48 requested enclosures passed. These are deterministic test cases, including repetitions of the same target, with no assumed distribution over settings.

== 11.2#h(.45em)The cost of accepting an arbitrary list

The `solve` path processes the full list and `nested` receives only its width and tolerance. Both use $eta=1/100$ and the same history and time step from Section 8. In the three-target case, the requests compare with $2/2205$, $1/735$ and $4/2205$. Each comparison returns both risk decisions.

#table(columns:(50pt,59pt,92pt,92pt,1fr),align:right,
[Width],[Targets],[General (ms)],[Nested (ms)],[Ratio],
[$1$],[0],[328.8693],[0.5730],[573.94],
[$3/2$],[0],[304.8236],[0.6678],[456.45],
[$2$],[0],[234.8087],[0.6604],[355.54],
[$1$],[3],[16762.8185],[0.6939],[24158.25],
[$3/2$],[3],[15316.6035],[1.0560],[14504.37],
[$2$],[3],[11445.0834],[0.6753],[16947.32],
)
#caption([Table 6.])[Median wall time over four measured pairs per row, alternating order after one warm-up pair. Ratios divide the unrounded medians. All 24 pairs are recorded in `timings.csv`.]

One Lean 4.19.0 process ran on an Apple M4 Max with other development work in progress. Each duration includes text I/O and excludes process startup and Python checks. On these inputs the general path finds its own product brackets and handles algebraic ties. The specialized path uses the proved extrema and rational price. The differences quantify the value of that precomputation on this fixed family. They give no performance guarantee for new histories, compiled code or the underlying flow calculation.

== 11.3#h(.45em)How the two answers differ

For the repeated windows $w=1$, the general procedure returns product brackets with outer bounds $124259/256$ and $125465/256$, giving $J=16671744/15590155435$. The specialized report reaches $J=2/2205$ and closes the same energy balance. Both return equality of the unrestricted optimum with $2/2205$. A bound above a target can coexist with a proof of equality for the true optimum.

#linebreak-section(12,[What is verified and what remains open])

== 12.1#h(.45em)Relation to earlier results

Real-rooted polynomials with prescribed coefficients are studied as hyperbolic slices [4, 5]. Convex bipartite matching [6] and Hall intervals in constraint propagation [7] address assignment for fixed admissible sets. Ferson et al. [8] study bounds for finite populations with interval data. In unlabelled sensing, Liang et al. [9] use symmetric polynomials under generic linear measurements. Conditional optimal algorithms [10] and computational optimal recovery [11] give precedents for the distinction between admissible reports and unrestricted ones.

Here the rank neighborhoods change together as a single polynomial coefficient varies. The sharp gap count exploits their alternating changes and a linear independence argument. Within KASUMI, WP 08 assumes simultaneous order of both interval endpoints. WP 02 handles polynomial readings and provides the sixth-order example with prescribed risk ratio. The contribution proposed for review is the geometry of arbitrary unlabelled windows, its exact reduction and the consequences for rational design. Historical priority remains unestablished.

== 12.2#h(.45em)Lean scope and reproducibility

The evidence map in `records/window/claims.tsv` lists 141 declarations, including 102 in 24 modules with prefix `Window`. The complete audit covers 540 local modules with 2,608 named source theorems and lemmas. Kernel replay checked 5,350 distinct theorem declarations including generated ones. Table 7 uses the namespace `Kasumi.Window`. Theorem 3 and its minimum-record corollary have conventional proofs. The verified recovery procedure uses the separate size bound in Theorem 2.

#tight[#table(columns:(100pt,1fr),
[Claim],[Selected declarations or other evidence],
[Lemma 1],[`interval_hall`, `matching`, `quota`],
[Theorem 2],[`table_pass`, `stock_size`, `bands_size`, `quadratic`, `compatible`],
[Theorem 3],[Paper proof, Sections 5–6. Finite search, Section 10.],
[Theorem 4],[`no_report`, `answers`, `refine_report`, `point_decision`],
[Theorem 5],[`gauge_same`, `nested_price`, `direct_report`, `direct_decision`],
[Theorem 6],[`approximate_widths`, `exact_synthesis`, `missing_observation`],
)]
#caption([Table 7.])[The Lean results for Sections 7–9 combine new statements with the existing analytical model and the earlier polynomial observation solver.]

Run the following in the prepared `research` directory. The last command performs a fresh timing experiment. The audit uses trust level zero with warnings treated as errors. Only propositional extensionality, classical choice and quotient soundness are allowed. Text parsing, the optional `reduce` composition, timings, grids and the conventional arguments are outside the Lean statements.

```sh
python3 verify.py window --keep
python3 -B examples/check_window.py build/window-cases
python3 -B examples/check_window.py build/window-time --timing
```

The narrowest assumption is the exact power-sum history. Errors in that history vary several coefficients simultaneously and can move the translated tails as well as the constant terms. A test of the same form would require new control of these variations. Likewise the calibration obstruction is specific to one symmetric family. Its extension to other sensor layouts is a separate mathematical question.

#lead([Disclosure.])[This is an AI-assisted working paper. AI assistance was used for mathematical development, Lean code, testing and writing. The paper is intended for independent mathematical and computational review.]

#linebreak-section(13,[References and reproducible inputs])

#block[
#set par(justify:false)
#let ref(no, body) = block(above: 5pt, below: 5pt, width: 100%,
  grid(columns:(23pt,1fr), [#head("[" + str(no) + "]")], [#body]))
#ref(1)[M. B. Nathanson. The Hermite–Sylvester criterion for real-rooted polynomials. #link("https://arxiv.org/abs/1911.01745")[arXiv:1911.01745].]
#ref(2)[P. Hall (1935). On representatives of subsets. _Journal of the London Mathematical Society_ 10, 26–30. #link("https://doi.org/10.1112/jlms/s1-10.37.26")[DOI 10.1112/jlms/s1-10.37.26].]
#ref(3)[W. Li and L. C. Paulson. Counting polynomial roots in Isabelle/HOL. A formal proof of the Budan–Fourier theorem. #link("https://arxiv.org/abs/1811.11093")[arXiv:1811.11093].]
#ref(4)[C. Riener and R. Schabert. Linear slices of hyperbolic polynomials and positivity of symmetric polynomial functions. #link("https://arxiv.org/abs/2203.08727")[arXiv:2203.08727].]
#ref(5)[A. Lien. Hyperbolic polynomials and starved polytopes. #link("https://arxiv.org/abs/2307.03239")[arXiv:2307.03239].]
#ref(6)[F. Glover (1967). Maximum matching in a convex bipartite graph. _Naval Research Logistics Quarterly_ 14. #link("https://doi.org/10.1002/nav.3800140304")[DOI 10.1002/nav.3800140304].]
#ref(7)[A. López-Ortiz, C.-G. Quimper, J. Tromp and P. van Beek (2003). A fast and simple algorithm for bounds consistency of the AllDifferent constraint. #link("https://ijcai.org/proceedings/2003/36")[IJCAI 2003].]
#ref(8)[S. Ferson, L. Ginzburg, V. Kreinovich, L. Longpre and M. Aviles (2005). Exact bounds on finite populations of interval data. _Reliable Computing_ 11, 207–233. #link("https://scholarworks.utep.edu/cs_techrep/342/")[Author repository].]
#ref(9)[H. Liang, J. Lu, M. C. Tsakiris and L. Zhi. A field-theoretic view of unlabeled sensing. #link("https://arxiv.org/abs/2303.01175")[arXiv:2303.01175].]
#ref(10)[B. Z. Kacewicz, M. Milanese and A. Vicino (1988). Conditionally optimal algorithms and estimation of reduced order models. _Journal of Complexity_ 4, 73–85. #link("https://doi.org/10.1016/0885-064X(88)90009-X")[DOI 10.1016/0885-064X(88)90009-X].]
#ref(11)[M. Ettehad and S. Foucart. Instances of computational optimal recovery. Dealing with observation errors. #link("https://arxiv.org/abs/2004.00192")[arXiv:2004.00192].]
]

== A compact replication

After the verification command in Section 12, supply these four lines to `python3 -B run.py window`. All values are integers or fractions with positive denominator. The first line supplies three unlabelled readings. The other three use the specialized family.

#mono[row solve 3 2 8 0 1/112 1/100 1 1/112 12 87/7 411/28 4 6 4 6 2 8 ? 1/735] \
#mono[one nested 1 1/100 ? 2/2205 1/735 4/2205] \
#mono[two design 3/2 8] \
#mono[three design 1215/779 6]

The general reply ends in `LT/GT`. The specialized reply ends in `EQ/GT LT/GT LT/EQ`. The first calibration returns `none` and a pair of approximations. The second returns the exact width $3/2$ along with the requested bracket. The accompanying Japanese note explains the complete input format.

== Reading a report

After the identifier, method and two integer refinement parameters, the first seven fractions describe the product enclosure, the heat enclosure, the two radii and the joint bound $J$. The next six fractions are the balanced report in the order of Section 7. The final fields compare the unrestricted and realizable risks with each requested target. A free report need not describe a single compatible train.

For a direct test of the physical check, replace `solve` by `test` in the first request and replace its final target by `485 486 487 488 489 490 491`. The resulting sequence is `NO YES NO NO NO YES NO`. At the two accepted products the cubic has a double root.
