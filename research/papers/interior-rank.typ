#import "style.typ": *
#show: paper.with(
  id:"WP 13",
  title:"Which noisy ranks must be kept when the first N − 1 power sums are exact?",
  short:"Sharp endpoint bounds and minimal rank information",
  date:"27 December 2026",
)

#set par(leading:7.25pt)
#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
For $N>=3$ entries in the unit interval, suppose the first $N-1$ power sums are known and each measurement has absolute error at most $d$. We show that the $N-2$ interior ranks of the readings preserve feasibility for every permutation-invariant decision problem. They form the unique smallest fixed subset of ranks with this property over all tolerances, and separately at each sufficiently small positive tolerance. The key estimate compares each endpoint displacement strictly with that of its neighbor. Its constant one is optimal even for simple roots and arbitrarily small perturbations. We also characterize interval-valued decisions, show why pairwise tests can fail for other goals, and give the exact minimax value as a compact maximization for six energy terms in a prescribed shock train. The main results are proved in Lean.
]
#mini[Keywords #h(5pt) Optimal recovery · Equal power sums · Order statistics · Shock heating]
#v(3pt)
= 1#h(.65em)A question before the readings arrive

A pressure logger must keep enough data to support decisions that may be specified later. If it can sort the readings, which positions in that sorted list can it safely discard? We compare rules by the guarantees they can meet for every admissible truth and every allowable error. A decision could estimate a heat term, return a set of parameters, or classify a flow configuration.

#let diagram = {
  set text(size:9.6pt)
  box(width:100%,height:116pt)[
    #for (j,t) in ((0,[First]),(1,[Second]),(2,[Third]),(3,[Last])) {
      let x=43pt+j*101pt
      let col=if j==0 or j==3 {grey} else {teal}
      place(top+left,dx:x,dy:4pt,box(width:70pt)[#align(center,text(fill:col,t))])
      place(top+left,dx:x,dy:23pt,rect(width:70pt,height:26pt,stroke:.75pt+col,inset:5pt)[
        #align(center,text(fill:col,([$1/8$],[$1/4$],[$3/8$],[$7/8$]).at(j)))
      ])
      place(top+left,dx:x+35pt,dy:49pt,line(length:16pt,angle:90deg,stroke:.8pt+col))
      if j==0 or j==3 {
        place(top+left,dx:x+28pt,dy:65pt,line(length:14pt,stroke:1.3pt+grey))
      } else {
        place(top+left,dx:x,dy:65pt,rect(width:70pt,height:26pt,fill:tint,inset:5pt)[
          #align(center,head(([$1/4$],[$3/8$]).at(j - 1)))
        ])
      }
    }
    #place(top+left,dx:64pt,dy:98pt,box(width:330pt)[#align(center,head[Two retained ranks and three exact sums])])
  ]
}
#diagram
#caption([Figure 1.])[For $N=4$, sorting the readings $(7/8,1/8,3/8,1/4)$ leaves the two interior positions shown. The rule concerns stored order statistics. Obtaining them may still require all four measurements.]

The issue is uniform feasibility. The discarded values may refine a specific observation. Our result allows a new rule to be chosen when the observation scheme changes.

Working Paper 10 [2] used the median for three pressures and an explicit shock-heat objective. Here the number of entries and the decision can both vary. For the heat application we characterize the exact error by a maximum over pairs and give a rational certificate for lower bounds without evaluating algebraic roots.
#linebreak-section(2, [What it means to retain a decision])
#set par(leading:7.55pt)

Let $X=(x_1,...,x_N) in [0,1]^N$ and let $X^arrow.t$ denote the same entries in nondecreasing order, with multiplicities. Index ranks from one. In both observation schemes the following vector is known exactly,
$ M(X)= (sum_(j=1)^N x_j^k)_(1<=k<N). $
In the #emph[full scheme] one also receives $V in [0,1]^N$ with $abs(v_i-x_i)<=d$ at every index. In the #emph[rank scheme] one receives real numbers $u_i$, $i in S subset.eq {1,...,N}$, with $abs(u_i-(X^arrow.t)_i)<=d$. The latter numbers need not be sorted or clipped. This allows errors even beyond those obtained by sorting one actual report.

Let $A(X,z)$ say that answer $z$ is acceptable for $X$. The answer space is arbitrary. Assume $A$ is invariant under permutations of $X$. Feasibility means that a single deterministic function of the available data succeeds for every admissible input. No regularity or computational bound is imposed on that function.

Write $R(S,d)$ when every such decision problem is feasible in one scheme exactly when it is feasible in the other. In particular, taking $A$ to mean that a symmetric loss is at most $r$ compares all achievable uniform bounds, including equality.

#lead([Theorem 1.])[
Fix $N>=3$ and write $I={2,...,N-1}$.
+ $R(I,d)$ holds for every $d>=0$.
+ There exists $delta_N>0$ such that for every $0<d<=delta_N$ and every $S$, $R(S,d)$ holds exactly when $I subset.eq S$.
+ Consequently, $I$ is the unique smallest fixed subset valid for all $d>=0$. Its cardinality is $N-2$. The same minimum and uniqueness hold at each width in the preceding positive range.
+ $R(S,0)$ holds exactly when $S$ is nonempty. For $d>=1/2$ all $S$ work. If $N=3$ and $d>0$, the exact criterion is $2 in S$ or $d>=1/4$.
]

The quantifiers in the second part are uniform over the choice of retained positions. The proof supplies an existence threshold. For $N>=4$ we do not classify all subsets at every intermediate tolerance.

== Proof strategy

First compare two ordered tuples with equal power sums. Section 3 shows why the two outer differences cannot dominate the others. Section 4 turns that pairwise observation into a common full report for an entire family of tuples. Sections 5–7 construct examples where the loss of even one interior rank changes a decision.
#linebreak-section(3, [Strict control of the two endpoints])
#set par(leading:7.35pt)
For this section the tuples may have arbitrary real coordinates. Put
$ P_X (z)=product_(j=1)^N (z-x_j), quad B_X (z)=product_(j=1)^N (x_j-z). $
Newton’s identities give $M(X)=M(Y)$ exactly when $P_X-P_Y$ is constant. Indeed, for $k<N$ the elementary symmetric coefficient of order $k$ is determined by the first $k$ sums, and conversely. This is the usual algebra of ideal Prouhet–Tarry–Escott pairs [1, Section 2.1]. If two such tuples share even one value, the constant vanishes. Ordered tuples then coincide.

#lead([Theorem 2.])[
Suppose $N>=3$ and $X,Y$ are distinct ordered tuples with $M(X)=M(Y)$. Write $D_i=abs(x_i-y_i)$. Then
$ D_1 < D_2 , quad D_N < D_(N-1) . $
Both inequalities allow repeated roots within either tuple. Neither coefficient one can be decreased, even for strictly increasing tuples in $(0,1)$ with arbitrarily small maximum displacement.
]

#proof[
For a polynomial $H$ write $[H]_(u,v)=(H(u)-H(v))/(v-u)$ if $u!=v$ and $[H]_(u,u)=-H'(u)$. Removing one linear factor gives
$ [(a-z)H]_(u,v)=(a-u)[H]_(u,v)+H(v). $
For a nonempty product $H=product (h-z)$ with every $h>u$ and $h>=v$, the chord is positive. This follows by the displayed identity and induction, starting with a single factor.

Write $X=(a,b,...)$, $Y=(c,e,...)$, exchanging the tuples so $a<c$. Chords of $B_X$ and $B_Y$ agree. At $a,b$ both vanish, also when $a=b$ by multiplicity. If $b<=e$, remove $c-z$ from $B_Y$. Every remaining root is greater than $a$ and at least $b$. The chord at $a,b$ is then positive, a contradiction. Thus $a<c<=e<b$.

Write $B_X=(a-z)(b-z)H(z)$. The remaining root list is nonempty and all its entries exceed $e$. The zero chord at $c,e$ gives
$ (a+b-c-e)H(e)=(c-a)(b-c)[H]_(c,e)>0 . $
Hence $c-a<b-e$. Reversing the order and negating the entries proves the last-rank assertion. Section 6 establishes sharpness.
]

For $N=2$, equality of the first sum makes the two displacements equal. For $N>=3$ equality in either non-strict endpoint estimate occurs only for identical ordered tuples.

== Why the number of exact sums matters

Take $X=(0,1/2,1)$ and $Y=(1/4,1/2,3/4)$. Their first sums and medians agree, but the endpoints differ. If only the first sum is known, even an exact median cannot recover the endpoints. The distinct second sums $5/4$ and $7/8$ exclude this example under our hypotheses.
#linebreak-section(4, [Simulating the full observations])
#set par(leading:7.4pt)

For ordered $X,Y$ in the unit box, write $X ∼_(S,d) Y$ when $M(X)=M(Y)$ and $D_i<=2d$ on $S$. This denotes compatibility with a common rank report. It need not be transitive. The midpoints $(x_i+y_i)/2$ witness compatibility, and the triangle inequality proves the converse.

#lead([Theorem 3.])[
For $d>=0$, $R(S,d)$ is equivalent to
$ X ∼_(S,d) Y quad ==> quad D_i<=2d " for all " i . $
Here the implication must hold for every ordered pair in the unit box.
]

#proof[
A full report can always be sorted and restricted to $S$. Indeed, if $x_i<=v_i+d$ at all indices, at least $k$ entries of $X$ are below or equal to $(V^arrow.t)_k+d$. Exchanging $X$ and $V$ proves
$ abs((X^arrow.t)_k-(V^arrow.t)_k)<=d. $
Any rank rule therefore yields a full rule.

Now assume the implication. Fix the exact moments and reported ranks, and let $cal(C)$ be the set of ordered tuples consistent with both. For nonempty $cal(C)$ every pair in it satisfies the implication. Set
$ w_i=max(0,sup_(X in cal(C)) x_i-d) . $
For every $X in cal(C)$, $x_i<=sup_(Y in cal(C)) y_i<=x_i+2d$, so $w_i in [0,1]$ and $abs(w_i-x_i)<=d$. Thus the #emph[same] full report $W$ is valid for every ordered truth in the set. Apply the full rule to the moments and $W$. Symmetry transfers success to any original ordering. Empty cells impose no constraint, so the full rule can be queried at a dummy vector there.

Conversely, ask for an answer that reproduces every true rank to accuracy $d$. Sorting solves this problem with full reports. If the implication fails, the two tuples have a common rank report but at least one coordinate differs by more than $2d$. Its two acceptable answer intervals are disjoint. No rank rule works.
]

Theorem 2 now proves $R(S,d)$ whenever $I subset.eq S$. Notice where the common answer comes from. The coordinate intervals in this argument describe #emph[inputs] to a full rule. We did not assume any intersection property of the sets of acceptable outputs.

== The difference between uniform and conditional guarantees

Let $X=(0,3/4,3/4)$, $Y=(1/4,1/4,1)$ and $d=1/4$. Their first two sums agree. The full report $(0,1/2,1/2)$ fits $X$ and excludes $Y$. Its median $1/2$ fits both. A common full report such as $(1/8,1/2,7/8)$ can still be constructed. Thus equivalence in Theorem 3 does not identify the sets of possible truths at a particular full observation.
#linebreak-section(5, [Moving distinct roots with one scalar])
#set par(leading:7.7pt)

To show that every interior position is needed, we construct pairs that are separated at one prescribed rank and very close at all the others. All their lower moments agree exactly. We use two parameters. A spacing $h$ selects a fixed initial tuple. Only afterward does a scalar $t$ vary the size of the perturbation.

For a strictly increasing $X$ in $(0,1)^N$ define
$ B_i=product_(j!=i) abs(x_i-x_j)=abs(P'_X (x_i)), quad epsilon_i="sign"(P'_X (x_i)). $
Every $B_i$ is positive. The following direct proof controls all the roots of the perturbed polynomial at once.

#lead([Lemma 4.])[
Fix $A>0$. Suppose the numbers $L_i,H_i$ satisfy
$ 0<=L_i < A/B_i < H_i quad (1<=i<=N). $
Then for all sufficiently small $t>0$ there exists a strictly increasing $Y$ in $(0,1)^N$ with $P_X-P_Y=t A$ and
$ t L_i < abs(x_i-y_i) < t H_i quad (1<=i<=N). $
]

#proof[
At a trial point $x_i+epsilon_i t r$ with $t>0$ we have
$ frac(P_X (x_i+epsilon_i t r),t)
=epsilon_i r product_(j!=i) (x_i-x_j+epsilon_i t r) . $
The right side extends continuously to $t=0$ with value $r B_i$. For $r=L_i$ it is strictly below $A$ there, and for $r=H_i$ it is strictly above $A$. Both inequalities persist for all sufficiently small positive $t$. There are finitely many trials, so the same range of $t$ works for every index.

Reduce that range if needed so that the closed neighborhoods of radii $t H_i$ around $x_i$ are disjoint and lie in $(0,1)$. The intermediate value theorem gives a root $y_i$ of $P_X-t A$ strictly between the two trial points. These roots are distinct and in order. The monic degree-$N$ polynomial $P_X-t A$ is therefore $P_Y$. This proves the lemma, including the strict inequalities when $L_i=0$.
]

The construction avoids choosing a continuous inverse at a multiple root. The perturbed pair uses simple roots throughout. A multiple root appears only in a limiting calculation used to set the relative sizes of the $B_i$.

#slot([Choice of scale.])[One may fix $A$ after choosing $X$. For a single desired noise tolerance $d$ one can equivalently shift by $d A$. In the next section the same $X$ and $A$ work on a whole interval of positive tolerances.]
#linebreak-section(6, [Three nearby entries and the sharp constant])
#set par(leading:7.4pt)

Fix $2<=k<=N-1$, $0<s<1$, and $m>0$. Let $W$ vanish except at $k-1$, $k$ and $k+1$. Set
$ (W_(k-1),W_k,W_(k+1))=m(s,1,1-s). $

#lead([Theorem 5.])[
Choose $H_i>W_i$ and $L_i>=0$ with either $L_i=0$ or $L_i<W_i$. There exists a single strictly increasing $X$ in $(0,1)^N$ such that for every sufficiently small $t>0$ one can find a strictly increasing $Y$ in $(0,1)^N$ with
$ M(X)=M(Y), quad L_i<D_i/t<H_i quad "for every " i. $
]

#proof[
Start at grid points $j/(N+1)$. Keep the center $c=k/(N+1)$ and all entries outside the triple fixed. Move its neighbors to
$ c-h(1-s), quad c+h s . $
For small positive $h$ this row is strictly increasing. Put $B=product_(abs(j-k)>1) abs(c-j/(N+1))$, with empty product one. In each of the three products $B_i$ from Section 5, two factors come from the other members of the triple. Their products are $h^2(1-s)$, $h^2 s(1-s)$, and $h^2 s$, respectively. The remaining factors have product tending to $B>0$. Outside the triple every $B_i$ tends to a positive number.

Set $A=h^2 m s(1-s) B$. The ratios $A/B_i$ tend to $W_i$. They are positive for every small $h>0$, even at ranks with $W_i=0$. We can thus fix one $h$ at which $L_i<A/B_i<H_i$ holds everywhere. Lemma 4 completes the proof.
]

#let bars = {
  set text(size:9.3pt)
  box(width:100%,height:94pt)[
    #for (j,b) in ((0,0.95),(1,0.5)) {
      let x=32pt+218pt*j
      place(top+left,dx:x,dy:0pt,head(if j==0 {[$s=0.95$]} else {[$s=0.5$]}))
      for (i,t) in ([$k-1$],[$k$],[$k+1$]).enumerate() {
        let len=(b,1.0,1.0 - b).at(i)
        let y=21pt+23pt*i
        place(top+left,dx:x,dy:y,t)
        place(top+left,dx:x+32pt,dy:y+1pt,rect(width:122pt*len,height:9pt,fill:if i==1 {teal} else {grey}))
        place(top+left,dx:x+163pt,dy:y,text(fill:grey,str(calc.round(len,digits:2))))
      }
    }
  ]
}
#bars
#caption([Figure 2.])[The three nonzero target displacements divided by $m$. Taking $s$ near one makes the left neighbor nearly as mobile as the center. At $s=1/2$ the two neighboring movements are balanced.]

== 6.1#h(.45em)Sharpness in Theorem 2

Let $0<=a<1$. To make the first displacement almost maximal, take $k=2$ and choose $m<1$ and $0<s<1$ with $m s>a$. Set all $H_i=1$, $L_1=a$, and all other lower bounds to zero. Then
$ a t<D_1<=max_i D_i<t . $
Consequently $D_1>a max_i D_i$ and hence $D_1>a D_2$. For the last endpoint take $k=N-1$ and choose $m$ and $s$ with $m(1-s)>a$. Taking $t$ arbitrarily small proves optimality even at small scales. The strict inequality of Theorem 2 precludes attainment of ratio one by distinct tuples.
#linebreak-section(7, [Why each interior position is necessary])
#set par(leading:7.2pt)

Take $s=1/2$ in Theorem 5. The center can move almost four times a prescribed noise radius $d$ while the displacements at all other ranks stay below $2d$.

#lead([Corollary 6.])[
Given $k in I$ and $0<=a<4$, one can fix a strictly increasing $X$ in $(0,1)^N$ such that at every sufficiently small $d>0$ some strictly increasing $Y$ in $(0,1)^N$ satisfies
$ M(X)=M(Y), quad a d<D_k<4d, quad D_i<2d " for " i!=k. $
]

#proof[
Choose $a<m<4$, set $L_k=a$, $H_k=4$, and set $L_i=0$, $H_i=2$ for $i!=k$. The target values away from $k$ are at most $m/2<2$. Apply Theorem 5 with $t=d$.
]

For $a=2$, any subset omitting $k$ fails the implication of Theorem 3, even if both endpoints and all other interior ranks are retained. Intersect the finitely many positive tolerance ranges for the $N-2$ possible choices of $k$. A common interval $(0,delta_N]$ remains. This proves the two minimality statements of Theorem 1. The number four in Corollary 6 specifies achievable separations. We do not assert an upper bound of $4d$ for every tuple.

== 7.1#h(.45em)Zero and large tolerances

At $d=0$ a single retained position forces a shared root and hence identical ordered tuples. With no retained position, distinct matching tuples exist by Corollary 6. At $d>=1/2$ all displacements are at most $2d$ by the unit box alone.

== 7.2#h(.45em)The full transition for three entries

For ordered triples with common sum $p$, both medians lie in $[(p-1)/2,p/2]$. Thus their distance is at most $1/2$. Combined with Theorem 2, this proves that at $d>=1/4$ all ranks can be omitted.

For $0<d<1/4$ put $q=min(4d,1/2)$. The ordered triples
$ X=(0,(1+q)/2,1-q/2), quad Y=(q/2,(1-q)/2,1) $
have equal first and second sums by expansion. Their displacements are $(q/2,q,q/2)$ with $q/2<=2d<q$. Even both endpoints together fail. The value $q=1/2$ produces repeated coordinates and realizes the median cap. At $d=1/4$ the strict obstruction disappears. This finishes Theorem 1.

#tight[
#table(columns:(1fr,1.45fr,1.3fr),
  [Dimension],[Measurement radius],[Minimum retained ranks],
  [$N>=3$],[$d=0$],[One, any position],
  [$N>=3$],[$0<d<=delta_N$],[All $N-2$ interior ranks],
  [$N>=3$],[$d>=1/2$],[None],
  [$N=3$],[$0<d<1/4$],[The median],
  [$N=3$],[$d>=1/4$],[None],
)
]
#caption([Table 1.])[The minimum is over fixed subsets of ranks for all symmetric goals. We can choose $delta_N<1/4$ in the proof above.]
#linebreak-section(8, [When a pair determines the optimal error])
#set par(leading:7.6pt)

Theorem 3 compares observation schemes. It remains to solve specific decision problems given those observations. A useful class permits a separate interval of acceptable outputs in every coordinate.

#lead([Theorem 7.])[
Let $J$ be any index set. For each ordered truth $X$, accept a vector $z in RR^J$ precisely when
$ L_j (X)<=z_j<=H_j (X) quad (j in J) . $
The functions are real valued and need not be continuous. A rank rule is feasible exactly when
$ L_j (X)<=H_j (Y) quad "for all " j in J " and all " X ∼_(S,d) Y . $
Both orientations and the pair $X=Y$ are included. For any $S$ satisfying $R(S,d)$ the criterion also decides full feasibility.
]

#proof[
Two compatible tuples can issue the same report, so their requirements must allow a common answer. Conversely, fix a nonempty set $cal(C)$ of truths consistent with one report and put
$ z_j=sup_(X in cal(C)) L_j (X) . $
For each $Y in cal(C)$, $H_j (Y)$ is an upper bound for the entire set in this supremum. Thus $z_j$ is finite and acceptable for every $Y$. Empty sets need no check. Theorem 3 gives the assertion for full reports.
]

== 8.1#h(.45em)Continuous scalar targets

Let $F$ be continuous on the ordered unit box $cal(X)$. Define
$ cal(P)_(S,d)={(X,Y) in cal(X)^2 : X ∼_(S,d) Y},
quad r_F (S,d)=max_((X,Y) in cal(P)_(S,d)) frac(abs(F(X)-F(Y)),2) . $
The pair set is nonempty because it contains the diagonal. It is compact by the closed order constraints, continuity of the sums and the closed error inequalities. The maximum is attained.

For absolute error at most $r$, apply Theorem 7 to $L=F-r$, $H=F+r$. The criterion is exactly $r_F (S,d)<=r$. Thus an estimator attains the minimum $r_F (S,d)$ and an adverse pair attains the matching lower bound. The estimate from the proof is the supremum of $F(X)-r_F (S,d)$ on each nonempty cell. The midpoint of the range of $F$ there also works.

The continuity assumption yields attainment of the adverse maximum. Existence of a feasible rule from the interval inequalities does not need continuity.

#lead([A scope distinction.])[The conclusion applies unchanged to a product of independent intervals, including a maximum norm bound on a vector. Imposing additional relations among the reported coordinates can change the intersection problem. In Section 10 the desired relation among energy terms is enforced by assembling all entries from one scalar estimate.]
#linebreak-section(9, [Pairwise agreement need not give a rule])
#set par(leading:7.5pt)

For a general symmetric decision a common answer must work on a whole set of compatible inputs. A three-way obstruction already occurs with the same exact power sums as in Theorem 1.

#lead([Proposition 8.])[
For each $N>=3$ and $d>0$ there exists a permutation-invariant success predicate with three possible answers such that every two truths admit a common answer, yet no full rule succeeds. Consequently no rule based on a subset of noisy ranks succeeds either.
]

#proof[
Use Corollary 6 with $a=2$ and one fixed center. Choose $t>0$ so small that the construction with the same $X$ works at both $t$ and $t/2$, and $4t<=d$. Let the resulting tuples be $Y$ and $Z$. Both share $M(X)$ and can issue $X$ as their full report. At the center $Y$ moves by more than $2t$, whereas $Z$ moves by less than $2t$ and more than $t$. All three tuples are distinct and ordered.

Color a truth zero if its sorted tuple is $X$, one if it is $Y$, and two otherwise. The answer must be a color different from that of the truth. Any two truths leave at least one available color. The three above give the same data and jointly forbid all colors.
]

#tight[
#table(columns:(1.4fr,1fr,1fr,1fr),
  [Ordered truth],[Answer 0],[Answer 1],[Answer 2],
  [$X$],[Forbidden],[Allowed],[Allowed],
  [$Y$],[Allowed],[Forbidden],[Allowed],
  [$Z$],[Allowed],[Allowed],[Forbidden],
)
]
#caption([Table 2.])[Every pair of rows has a common allowed column. No column works for all three. The predicate is also a threshold test of a symmetric zero-one loss.]

== 9.1#h(.45em)A small integer instance

For $N=3$ take
$ X=(0,11,13)/16, quad Y=(1,8,15)/16, quad Z=(3,5,16)/16. $
The first sums are all $24/16$ and the second sums are $290/256$. Each tuple lies within $3/16$ in maximum norm of $(3,16,29)/32$. Assign the exclusions as in the table.

Theorem 3 remains valid for this loss. A common #emph[report] can be supplied to any existing full rule. In the present example there is no successful full rule to start with. The interval hypothesis in Theorem 7 is what allowed a common #emph[answer] to be constructed directly.

#slot([Why the lower bound on the number of ranks uses a different goal.])[The three-color example rules out both observation schemes at once. To distinguish two schemes one needs a goal solvable with full reports. Reproducing the ordered tuple within $d$ has this property, and for that goal one pair of separated values suffices. This is the witness used in Sections 4 and 7.]
#linebreak-section(10, [The simultaneous error in six energy terms])
#set par(leading:7.3pt)

Use the prescribed train of [2, Section 2] with $N>=3$ unresolved tiles, opposed shocks, interphase slip, a fluidized solid phase and shifted pressure laws with adiabatic exponent two. The projection and all other model parameters are fixed. Let
$ 1<ell<H, quad Delta=H-ell, quad p_i=ell+Delta x_i . $
The exact history contains integrated phase masses, momenta, total and internal energies, pressure powers through degree $N-1$, the tile count, and separate normal and shear velocity marginals. It determines $M(X)$ by decoding powers at time zero. Conversely, equal $M$ implies equality of the physical sums through degree $N-1$ by binomial expansion. The archived train identities then give the same entire history. The two directions are used separately.

Take nonnegative time steps totaling $0<=T<=(32(1+(ell+3)/(2(ell-1))))^(-1)$. Write $U,W,Z$ for the per-tile internal-energy changes in the continuous projected evolution, backward Euler, and its stopped predictor. Put
$ P=sum_i p_i, quad F(X)=4T sum_i frac((p_i-1)^2,p_i+3). $
The entries, in order, are compression work, shock heat, drag heat, spatial error, time error and iteration error. They equal
$ (4T(P-N)-F(X), F(X), 16N T, N U-4T(P+3N), N(W-U), N(Z-W)) . $

#lead([Theorem 9.])[
Allow all estimators of the full history and noisy ranks in $S$. The least simultaneous uniform absolute error in the six entries is exactly
$ r_F (S,d)=max_(X ∼_(S,d) Y) frac(abs(F(X)-F(Y)),2). $
An optimal rule and a maximizing pair both exist. For $S=I$ the value also equals the least error with the full history and all raw readings.
]

#proof[
Use the continuous scalar result of Section 8 for shock heat. The first sum fixes $P$. Substitute the shock estimate for $F(X)$ in both of its occurrences. The first two errors are opposite, the other four vanish, and the predicted sum is still $N Z$. This proves feasibility at the stated value.

For a maximizing pair, affine rescaling produces two valid trains with the same complete history. Rank midpoints give identical data. The shock entry alone forces error at least the half-difference. For $I$ the endpoint theorem supplies common full reports as well, and sorting gives the upper bound.
]

This exact variational formula precedes any reading. It does not require a reference flow solution. Evaluating the maximum in general dimensions is a separate problem.
#linebreak-section(11, [Certifying a lower bound with rational data])
#set par(leading:7.4pt)

One pair suffices to disprove a proposed accuracy. Its second tuple may contain irrational coordinates. The following certificate avoids rounding any such coordinate. Give an ordered rational $X in [0,1]^N$, a rational $lambda$, and rational brackets $0<=l_i<u_i<=1$ with $u_i<=l_(i+1)$. Require
$ (P_X (l_i)-lambda)(P_X (u_i)-lambda)<0 quad "at every rank." $
An open bracket is essential at each boundary in what follows.

#lead([Theorem 10.])[
There exists a strictly increasing tuple $Y$ with $l_i<y_i<u_i$ and $P_X-P_Y=lambda$. It has $M(Y)=M(X)$. Set
$ c=(ell+3)/Delta, quad J_X=sum_i 1/(c+x_i). $
The shock half-difference for this pair is exactly
$ b=frac(32T,Delta) abs(frac(lambda J_X,P_X (-c)-lambda)). $
If $D_i<=2d$ is certified for all $i in S$, then $r_F (S,d)>=b$. If all interior ranks are so certified, even a full rule must incur error at least $b$.
]

#proof[
The sign changes produce $N$ distinct real roots of $P_X-lambda$ in the brackets. They give the entire root list by degree and monicity. The sum identities follow from Section 3. The rate decomposes as
$ frac((p-1)^2,p+3)=p-5+16/(p+3). $
Only the reciprocal term survives subtraction. Since $-c<0$ is outside both root sets,
$ P_X (-c) J_X=-P'_X (-c)=-P'_Y (-c)=P_Y (-c) J_Y. $
Hence $J_X-J_Y=-lambda J_X/(P_X (-c)-lambda)$. The formula follows by substitution and the lower bounds follow from Theorem 9.
]

== 11.1#h(.45em)A test at each rank

Let $a_i=max(l_i-x_i,x_i-u_i)$ and $b_i=max(x_i-l_i,u_i-x_i)$. Then $a_i<D_i<b_i$. A negative lower endpoint is allowed. Mark a rank #mono[C] if $b_i<=2d$, #mono[S] if $a_i>=2d$, and #mono[?] otherwise. The first two marks certify strict inequalities even when a bracket boundary equals the threshold. If any #mono[S] occurs, no subset of the #mono[C] ranks preserves every symmetric decision. Also, $k b_i<=a_j$ with $k>=0$ proves $k D_i<D_j$.

#lead([How to interpret an unresolved comparison.])[An open bracket crossing the threshold may be sharpened by subdivision. At exact equality a test requiring strict separation may stay unresolved. The program returns #mono[?] in that case. The exact equality $D_i=2d$ remains compatible in the mathematical criterion of Theorem 3.]
#linebreak-section(12, [A four-pressure example])
#set par(leading:7.35pt)

Take $[ell,H]=[2,10]$, one step of length $T=1/128$, and
$ X=(1/8,1/4,3/8,7/8), quad lambda=1/6144. $
The physical pressure ratios are $(3,4,5,9)$. All brackets below have endpoints on the grid of spacing $1/64$. Multiplying the two polynomial values by $K=50331648$ leaves their signs unchanged.

#tight[
#table(columns:(.65fr,.85fr,1fr,1.4fr,1.4fr,1.4fr),
  [Rank],[$64x_i$],[$(64l_i,64u_i)$],[$K(P_X (l_i)-lambda)$],[$K(P_X (u_i)-lambda)$],[$(64a_i,64b_i)$],
  [1],[8],[(7, 8)],[14 299],[−8 192],[(0, 1)],
  [2],[16],[(17, 18)],[−821],[5 488],[(1, 2)],
  [3],[24],[(23, 24)],[2 203],[−8 192],[(0, 1)],
  [4],[56],[(56, 57)],[−8 192],[190 699],[(0, 1)],
)
]
#caption([Table 3.])[Strict sign changes certify a matching tuple. Only the second rank is guaranteed to move more than $1/64$. The other three move strictly less.]

Here $c=5/8$, $P_X (-c)=63/64$ and $J_X=29/7$. Thus
$ b=1/32 dot frac(29,7) dot 1/(6048-1)=29/1354528 . $

#tight[
#table(columns:(.8fr,.9fr,3fr),
  [Radius $d$],[Marks],[What this record proves],
  [$1/128$],[#mono[CSCC]],[Discarding rank two loses some symmetric decisions even if the other three are kept.],
  [$3/256$],[#mono[C?CC]],[The status at rank two is unresolved by these brackets.],
  [$1/64$],[#mono[CCCC]],[Even full data cannot yield a simultaneous bound strictly below $b$.],
)
]
#caption([Table 4.])[At every radius in the table, $b$ is a lower bound for rules using only ranks marked #mono[C]. A missing mark does not establish that heat recovery is strictly worse.]

== 12.1#h(.45em)Reproduction

After building the archived proofs, run #mono[python3 run.py interior-rank] and supply the following single line. The group after $lambda$ consists of the triples $x_i,l_i,u_i$.
#block(inset:7pt,fill:tint)[
#set text(size:8pt)
#mono[pair 2 10 1/128 1/64 1/6144 1/8 7/64 1/8 1/4 17/64 9/32 3/8 23/64 3/8 7/8 7/8 57/64]
]
The reply starts with #mono[ok 4 CCCC 29/1354528 raw]. The remaining eight numbers give the open displacement bounds from Table 3 in the original normalized units. The exact acceptance, marks, lower bound and loss of rank information are also instantiated in Lean.
#linebreak-section(13, [Using and checking the implementation])
#set par(leading:7.4pt)

From the research directory after setting up the pinned toolchain, run

```
python3 verify.py interior-rank --keep
python3 run.py interior-rank
```
Supply one query per line, using integers or fractions with positive denominators. Here are three examples and their replies in the same order.
```
read 1/128 7/8 1/8 3/8 1/4
read 0 7/8 1/8 3/8 1/4
triple 1/8
```
```
ok 4 2 2=1/4 3=3/8
ok 4 1 1=1/8
ok 1/2 0/1 3/4 3/4 1/4 1/4 1/1
```

#slot([`read`])[The first argument is $d$, followed by $N>=3$ raw readings in $[0,1]$. Return $N$, the count kept and the retained one-based ranks and values. Keep none when $d>=1/2$ or $N=3$ and $d>=1/4$. Otherwise keep only the first at zero and the interior ranks at positive tolerances. In all cases the exact sums must be available separately.]

#slot([`triple`])[Given $d$, return $q$ and the two triples of Section 7.2. These are an obstruction to omitting the middle rank precisely for $0<d<1/4$.]

#slot([`pair`])[Read $ell,H,T,d,lambda$ and $N>=3$ triples as in Section 12. The scope `raw` certifies the lower bound even for full readings. The scope `subset` certifies it for subsets of ranks marked `C`. The returned half-difference need not equal the maximum in Theorem 9.]

#slot([Rejected input.])[The reply `invalid` means that the proposed rational record fails the order, box or sign tests. A missing fraction numerator, zero denominator or incomplete triple is `malformed`. Negative noise radii and schedules outside the prescribed range give `domain`.]

== 13.1#h(.45em)Independent arithmetic checks

The Python check enumerated 168,832 ordered tuples on grids $j/m$, $0<=j<=m$, for $(N,m)=(3,36),(4,24),(5,20),(6,15),(7,11)$. Grouping equal sums gave 2,113 distinct unordered pairs, including 434 pairs with ties. These collisions occurred for $N=3,4,5$. The separate sorting test checked 411,648 combinations of ordered truths and arbitrary raw vectors on four levels.

The rational tests included 109 instances where only a prescribed interior rank was separated and 26 instances where an endpoint exceeded $499/500$ of the maximum displacement. These tests reached $N=24$. The check matched 6,890 exact Lean replies, including defensive cases.
#linebreak-section(14, [Reproducibility and proof boundaries])
#set par(leading:7.25pt)

#slot([Independent calculation.])[The verifier expands the polynomial of the physical pressures and changes its constant coefficient by $-Delta^N lambda$. For the resulting polynomial $Q$ of the second pressure tuple, the reciprocal sum in physical units is $-Q'(-3)/Q(-3)$. Combining this with its coefficient of degree $N-1$ gives the second shock value. The first is computed from the physical rate formula term by term. This checks the rational half-difference by a path separate from the normalized formula of Section 11.]

In 15 selected records the verifier also bisected each of 94 root brackets with rational arithmetic for up to 45 steps, stopping early at exact roots. Every moment through degree $N-1$ lay in the induced interval, as did the second shock value. The latter uses monotonicity of the physical rate for $p>1$, where its derivative is $1-16/(p+3)^2$. The verifier can be run with

```
python3 -B examples/check_interior_rank.py --lean python3 run.py interior-rank
```

== 14.1#h(.45em)Lean declarations

The new modules have prefix `InteriorRank`. The corresponding namespace is `Kasumi.InteriorRank`. Lean uses zero-based indices and includes degree zero, whose sum is $N$. The accompanying table of claims records each qualified declaration.

#tight[
#table(columns:(1fr,1.35fr,2.1fr),
[Statement],[Module endings],[Selected declarations],
[Theorem 1],[`Minimal`, `Count`, `Three`],[`uniform_decisions`, `small_minimum`, `zero_exact`, `three_exact`],
[Theorem 2],[`Endpoint`, `Sharp`],[`first_strict`, `last_strict`, `sharp_scale`],
[Theorem 3],[`Fiber`, `Decision`],[`decision`, `universal_iff`],
[Lemma 4],[`Slope`, `Perturb`],[`locate_shift`, `local_pair`],
[Theorem 5],[`Factors`, `Profile`],[`realize`],
[Corollary 6],[`Missing`],[`center_speed`, `isolated_rank`],
[Theorem 7],[`Rectangle`, `Value`],[`box_criterion`, `adverse`, `accuracy_iff`],
[Proposition 8],[`Counter`],[`common_three`, `pairwise_fails`],
[Theorem 9],[`Six`, `Minimax`],[`sum_closed`, `ranked_iff`, `six_minimax`],
[Theorem 10],[`Bands`, `Marks`, `Price`],[`accepted_pair`, `ratio_test`, `raw_price`],
[Examples],[`Example`, `Read`],[`trial_raw`, `trial_loses`, `read_six`],
)
]

The 36 new modules contain 226 explicitly named theorems. Verification uses Lean 4.19.0, pinned mathlib, trust level zero, warnings as errors, axiom inspection and kernel replay. The proof scope includes the pure rational tests. It excludes text handling, the Python checks, figures and expository examples without a mapped declaration.
#linebreak-section(15, [Related work and limits])
#set par(leading:7.25pt)

#slot([Root geometry.])[The constant shift of monic polynomials is classical [1]. Lien [3, Section 2] studies ordered real roots with prescribed leading coefficients via Vandermonde varieties. Shamis and Sodin [4, Theorem 1.2 and Section 4] bound individual spectral band lengths by cosine differences scaled by a leading-coefficient parameter. Their polynomial analysis is particularly close. A pair of levels $0,lambda$ becomes the two levels $-2,2$ after centering and scaling a polynomial by $4/abs(lambda)$ for $lambda!=0$. Our endpoint comparison is relative to the neighboring displacement of the same pair. Comparing two separate upper bounds does not establish it.]

For simple roots at one level the local comparison of inverse slopes already follows by cancelling the common distance in the first two derivative products. Theorem 2 gives a direct finite comparison with multiplicities. Theorem 5 constructs displacements concentrated at a prescribed triple and yields the fixed-subset lower bound.

#slot([Recovery.])[Centers of compatible sets are standard in optimal recovery [5]. Foucart [6, Section 2] treats the estimation of order statistics of linear functionals on convex models. Here noisy order statistics are inputs and the moment constraints can be nonconvex. Working Paper 08 [7] selects two one-sided bounds #emph[after] seeing interval data so as to keep the entire compatible set. We fix positions before any readings and preserve uniform decisions. The three-pressure equivalence in [2] is a special case.]

The proposed contributions for review are the sharp relative estimate and its constructive use in proving which ranks are necessary for every symmetric decision, with the simultaneous heat application. Searches on power sums, ordered roots, polynomial bands and recovery have not established historical priority.

The minimum counts fixed ranks. It does not count bits, arbitrary encodings, adaptive queries or physical sensors. For a single heat objective fewer positions may suffice. The model assumes exact sums and the specified shock train. General three-dimensional shock–vortex interactions, other solid laws and noisy lower sums remain open here. An AI coding assistant contributed to the research, proof development, code and writing. This preprint has not been peer reviewed.

== References

#tight[
#ref(1)[P. Borwein, P. Lišonek and C. Percival (2003). #link("https://www.daemonology.net/papers/pte.pdf")[Computational investigations of the Prouhet–Tarry–Escott problem]. #emph[Math. Comp.] 72, 2063–2070.]
#ref(2)[KASUMI Working Paper 10 (2026). #emph[How accurately must three pressures be measured to separate shock heat?] This collection.]
#ref(3)[A. Lien (2025). #link("https://doi.org/10.1515/advgeom-2025-0017")[Combinatorics of stratified hyperbolic slices]. #emph[Adv. Geom.] 25, 293–306.]
#ref(4)[M. Shamis and S. Sodin (2010). #link("https://arxiv.org/pdf/1007.5033")[On the measure of the absolutely continuous spectrum for Jacobi matrices]. arXiv:1007.5033, version 2.]
#ref(5)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/pdf/2004.00192")[Instances of computational optimal recovery. Dealing with observation errors]. arXiv:2004.00192, Section 1.]
#ref(6)[S. Foucart. #link("https://foucart.github.io/publi/OR_NonlinearQ_v3.pdf")[Optimal algorithms for nonlinear estimation with convex models]. Manuscript.]
#ref(7)[KASUMI Working Paper 08 (2026). #emph[Two ranked bounds preserve every compatible pressure train.] This collection.]
]
