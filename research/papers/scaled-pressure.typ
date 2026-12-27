#import "style.typ": *
#show: paper.with(
  id:"WP 14",
  title:"A vanishing pressure pivot and a common Krylov solve",
  short:"Pivoting a pressure correction",
  date:"27 December 2026",
)
#let tg(cols, ..cells) = tight(table(columns:cols, inset:(x:4pt,y:4.1pt), ..cells))
#let diag = math.op("diag")
#let ker = math.op("ker")
#let im = math.op("im")
#let rank = math.op("rank")
#let spanop = math.op("span")
#let grade = math.op("grade")
#let dimop = math.op("dim")
#let note = text.with(size:9.7pt, fill:grey)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
A pressure correction can fail at two positive reference Mach numbers for the same materials, even though every physical matrix is positive definite. We locate these failures in a three-layer model and give the least nonnegative change to an auxiliary response that enforces a prescribed pivot margin. Every regular choice admits the same projected interface solve. When the original pivot is nonpositive, a known direction removes one dimension from the physical Krylov bound. One step then suffices on the constant transverse mode of the model. Lean verifies these results in exact arithmetic. In separate three-dimensional tests, five alternative corrections each passed all 84 conditions near two poles. The original passed 45. Preparation became faster, with little change in total pressure time.
]
#mini[Keywords #h(4pt) Pressure correction · Schur complement · Deflation · Mach number · Lean]

= 1#h(.65em)Two failures on one material path

Take three active layers of equal density with storage $(a,16a,a)$, where $a=M^2$ and $M>0$. The fluid matrix has a unique solution. Yet a scalar division in the fixed strip algorithm of WP 11 [1] breaks down at $M=sqrt(3)/2$ and $M=3$.

#let pivotplot = {
  let x(m) = 29pt + 77pt*m
  let y(v) = 111pt - 100pt*v
  let d(m) = {
    let a = m*m
    1 - (15/18)*16*a*(6+a)/((3+a)*(6+16*a))
  }
  let c(m) = (x(m),y(d(m)))
  set text(size:9.2pt)
  box(width:100%,height:150pt)[
    #for v in (1,.5,0) {
      place(top+left,line(start:(x(0),y(v)),end:(x(4),y(v)),stroke:if v==0 {.75pt+grey} else {.4pt+rule}))
      place(top+left,dx:5pt,dy:y(v)-4pt,text(fill:grey,str(v)))
    }
    #for m in range(5) {
      place(top+left,line(start:(x(m),10pt),end:(x(m),129pt),stroke:.38pt+rule))
      place(top+left,dx:x(m)-2.5pt,dy:134pt,text(fill:grey,str(m)))
    }
    #place(top+left,curve(curve.move(c(0)),..range(1,241).map(i=>curve.line(c(i/60))),stroke:1.6pt+rust))
    #place(top+left,curve(curve.move(c(0)),..range(1,241).map(i=>curve.line((x(i/60),y(calc.max(.5,d(i/60)))))),stroke:1.8pt+teal))
    #place(top+left,dx:x(0)-2.4pt,dy:y(1)-2.4pt,circle(radius:2.4pt,fill:white,stroke:1pt+teal))
    #for m in (calc.sqrt(3)/2,3) {
      place(top+left,dx:x(m)-2.4pt,dy:y(0)-2.4pt,circle(radius:2.4pt,fill:rust))
    }
    #place(top+left,dx:116pt,dy:39pt,text(fill:teal,weight:"bold",[Half-margin pivot]))
    #place(top+left,dx:198pt,dy:91pt,text(fill:rust,weight:"bold",[Original pivot]))
    #place(top+left,dx:351pt,dy:10pt,box(width:97pt)[
      #set par(justify:false,leading:4pt)
      #head[Vertical axis] \
      Scalar denominator divided by total storage.
      #v(6pt)
      #head[Horizontal axis] \
      Reference Mach number $M$. The open point is a limit.
    ])
  ]
}
#pivotplot
#caption([Figure 1.])[The ratio for $M>0$ follows from §14. The shift clips it from below at $1/2$. At $M=0$ the compatible pressure problem uses a fixed gauge with no division by storage.]

The failure occurs while eliminating the constant component. Keeping that component explicit reveals a direction along which one can change the pressure representation, carry over an unfinished iteration and sharpen the dimension bound for a projected solve.

#lead([Which quantity must vanish?])[
Let $r$ be the residual of the smaller interface system and $F$ the map back to the physical pressure equations. Even at an exact pressure, $r$ can be nonzero. We give the first Krylov index at which $F r=0$ is attainable. In §15 a single projected step gives the exact pressure while leaving a nonzero interface residual.
]

Sections 3–10 treat a finite real linear system. Sections 11–15 locate the poles and derive a sharp threshold for keeping the original formula. Sections 16–18 test full grid recovery with restarted iterations and independent error checks. The one-step theorem applies only to the stated transverse mode and objective.

#linebreak-section(2,[The pressure stage and its precedents])

A collocated method must reconcile cell-centered variables with the mass flux crossing each face. The step considered here begins after a solver has supplied its predicted face field and material coefficients. We hold both fixed. A pressure solve produces a correction, an updated face field and a record of how accurately the discrete equations hold.

== What is being compared?

#tg((94pt,1fr,1fr),
  [Method], [Published role], [Scope here],
  [C-ISMAC #h(.2em) [2, 3]], [Implicit predictor on a collocated grid with a cell-boundary treatment of pressure.], [Input is already a predicted flux. We time no predictor.],
  [C-HSMAC [3]], [Pressure and velocity corrections within the collocated flow algorithm.], [We change the scalar elimination within one frozen solve.],
  [Multigrid with BiCGSTAB [4]], [Preconditioning of a three-dimensional pressure equation.], [Our baseline is the interface solver of [1] with its policy fixed.],
  [High and low Mach flow [5]], [Parallel simulation of compressible flows including discontinuities.], [Reference Mach controls storage in a linear pressure law.],
)
#caption([Table 1.])[Each method addresses a different portion of the algorithm. The pole in Fig. 1 is specific to [1]. We make no attribution of this failure to the methods in [2–5].]

Motonishi and Ushijima [4] report a pressure speedup of up to 15 on a $128^3$ grid with 16 threads. That comparison uses their own implementations and workload. No matched run of those codes is available here. Aoki et al. [5] treat phenomena that our frozen equations cannot reproduce, including shock propagation.

== What would establish a speed advantage?

A direct comparison would hold the predictor, grid, storage law, material fields and stopping tests fixed, then include every pressure update needed to recover the requested continuity tolerance. A shorter setup can coexist with a slower pressure stage, as §18 illustrates. Even a faster pressure stage need not reduce the cost per unit of simulated time if it changes the accepted step size or the number of outer corrections.

== Beyond changing the scalar division

Capacitance matrices [6] combine a fast reference inversion with a lower-dimensional correction. Dodd and Ferrante [7] split the variable-density pressure gradient to obtain a constant-coefficient solve. MacLachlan, Tang and Vuik [8] study deflated conjugate gradients and multigrid for bubbly-flow pressure equations. We retain the variable physical operator in the identity checked at every iterate.

Our argument uses full residual minimization [9], classical low-rank inverse algebra [10], projected residuals and restoration [11]. Paired products have a long history in matrix theory [12] and GMRES [13]. A bound for identity plus low rank alone does not identify the earliest zero of a chosen physical residual. Perturbations can also change convergence sharply [14].

#lead([Question addressed here.])[
For the particular strip split in [1], can a failed scalar elimination supply a direction that both repairs the solve and reduces the dimension seen by the pressure equations? Our result combines a closed pole calculation with such a direction. Priority for this combination remains open.
]

#linebreak-section(3,[Which pressure equation is solved?])

On a grid before elimination, write $N$ for the oriented cell-to-face difference, $W_f$ for the positive diagonal face mobility, $Sigma$ for storage and $u_f$ for the predicted face flux. For unit grid and time increments the equations are
$ f=u_f-W_f N p, quad N^T f=Sigma p, quad (N^T W_f N+Sigma)p=N^T u_f. $
A sign convention fixes the orientation of each face. The quadratic form of the last operator is the sum of weighted squared face differences and squared cell values times storage. It is positive definite on a connected grid with at least one positive storage. The zero-storage case needs a compatible load and a gauge.

Let $V$ be the real cell space of a retained band and $W$ a real space of interface coefficients. Both are finite-dimensional. After any exterior elimination let $S p=b$ be the physical equation on $V$. In the application, $S$ is the Schur complement of a face-weighted Laplacian plus nonnegative diagonal storage. Use a positive diagonal scaling $C$ and a reference operator $A$ with a known solve. Assume the exact split
$ S C=A+D T, quad D: W arrow.r V, quad T: V arrow.r W. $
Jump faces and changed storage products supply the rows of $T$. A row can vanish or duplicate another. The columns of $D$ need not be independent.

Write $e$ for the constant cell field, $m$ for total summation and $ell$ for the first-plane mean, so $ell e=1$. For a functional $n$ and vector $v$ with $n v!=0$, define
$ P_(n,v)=I-v n/(n v), quad Pi=P_(m,z), quad m z!=0. $
We use a pinned reference response $H$ obeying
$ Pi A H=Pi, quad Pi A e=0, quad ell H=0. $
Some results also require #emph[rigidity], $ker (Pi A)=spanop {e}$. In the invertible case set $z=A e$ and $H=(I-e ell)A^(-1)$. Injectivity of $A$ proves rigidity. For a singular base with $A e=0$, an inverse on compatible loads may first remove the incompatible part along the last-plane indicator $z$, then set the first-plane mean to zero. In this case we require $A H=Pi$.

#lead([Lemma 1. The projection belongs on the left.])[
For invertible $A$, $A H=Pi$ holds precisely if $ell=m A/(m A e)$. Under rigidity, the pinned inverse obeys $H A v=v-(ell v)e$ and $H z=0$.
]

#proof[For invertible $A$ we have $A H=I-(A e)ell A^(-1)$. Comparing both outer products, applying $m$ and multiplying by $A$ gives the condition. Conversely substitution gives equality. In either case $v-H A v$ lies in $ker (Pi A)$ and has pin $ell v$. Also $Pi A H z=Pi z=0$ and $ell H z=0$. Rigidity gives both conclusions.]

== A two-cell check

Take $e=(1,1)^T$, $m=(1,1)$ and $ell=(1,0)$. Then
$ A=mat(2,-1;-1,2), quad A H binom(1,0)=binom(1/3,-2/3), quad Pi binom(1,0)=binom(1/2,-1/2). $
Here $x^T A x=x_1^2+x_2^2+(x_1-x_2)^2>0$ for nonzero $x$. Positive definiteness cannot justify removing the left projection. The first-plane pin and the total detected by the physical operator play different roles.

#linebreak-section(4,[A residual identity and a scaled mean])

An interface iterate $y$ and a scalar $c$ give a candidate pressure $p=C q+c e$. Define
$ chi=S e, quad B=m chi, quad eta=m S C, quad alpha=eta e, quad F=Pi D. $
When $m S$ has weights $s_i>=0$, $C=diag(C_i)$ with $C_i>0$, and at least one $s_i>0$, we have $B=sum_i s_i>0$ and $alpha=sum_i s_i C_i>0$. These are two positive totals. Neither equals the original pivot in general.

#lead([Lemma 2. Three residuals.])[
For arbitrary $q,c,y$, set $b_c=b-c chi$ and $E=S p-b$. Then
$ E=Pi(A q-(b_c-D y))+F(T q-y)+(m E)/(m z) z, $
$ m E=eta q+c B-m b. $
]

#proof[The split in §3 gives $E=A q-(b_c-D y)+D(T q-y)$. Decompose $E$ into its projection and a multiple of $z$. Apply $m$ to the original expression for $E$ to obtain the second line.]

The first term measures the projected reference equation, the second the observable part of the interface defect and the last the total imbalance. The identity survives an inexact reference solve. Dropping a term requires checking why it vanishes.

== A formula with no auxiliary response

For $B,alpha>0$ choose the constant $c_0=(m b)/B$, and set
$ M_0=P_(eta,e) H, quad q_infinity (x)=M_0 (b_(c_0)-D x), quad p_infinity (x)=C q_infinity (x)+c_0 e. $
Then $Pi A M_0=Pi$ and $eta M_0=0$. The constant in $H$ is immaterial because the second projection removes it. The right-hand side $b_(c_0)$ has zero total, so Lemma 2 gives
$ S p_infinity (x)-b= F(s_infinity-R_infinity x), quad
s_infinity=T M_0 b_(c_0), quad R_infinity=I+T M_0 D. $
These identities hold at every $x$. The subscript $infinity$ labels the scaled prescription, without requiring an asymptotic argument.

== Zero storage

The same construction accepts $m S C=sigma n$ with $n e!=0$ and $m b_(c_0)=0$. Use $M_0=P_(n,e) H$ instead. If $sigma!=0$, rescaling $n$ leaves the projection unchanged. When storage vanishes, take $sigma=0$, $m b=0$, $c_0=0$ and $n=ell$. Then $M_0=H$. There is no division by $B$ or $alpha$. If $m b!=0$ and $m S e=0$, no scalar shift can balance the load.

== When is the scaled solve regular?

Assume $S C$ is injective on $ker n$. If $R_infinity x=0$, consider the homogeneous problem $b=0$ and $c_0=0$. The scaled residual formula gives $S C q_infinity (x)=0$, and $n q_infinity (x)=0$ by construction. Thus $q_infinity (x)=0$. The identity $T q_infinity (x)-x=-R_infinity x$ now gives $x=0$. Hence $R_infinity$ is invertible.

For positive storage, invertibility of $S$ and $C$ suffices. In a connected zero-storage problem with $ker S=spanop {e}$ and $w=C^(-1)e$, the required condition reduces to $ell w!=0$. With positive diagonal scaling and a first-plane average, $ell w>0$. The pressure then has a fixed gauge and the corrected face flux is unique.

#linebreak-section(5,[The minimum repair of the scalar pivot])

Assume $B,alpha>0$. The original prescription precomputes $h=H chi$ and forms $d=B-eta h$. Keep the ordinary pinned response $v=H(b-D y)$ unchanged. Replace only the auxiliary one, defining
$ h_beta=h-beta e, quad d_beta=B-eta h_beta=d+alpha beta, quad q=v-c h_beta. $
The total equation becomes
$ eta q+c B=m b quad arrow.l.r quad c d_beta=m b-eta v. $
At $d_beta=0$ this fixes no scalar if the right side vanishes and admits none otherwise. When $d_beta!=0$ use
$ c_beta (y)=(m b-eta v)/d_beta, quad q_beta (y)=v-c_beta (y) h_beta, quad p_beta (y)=C q_beta (y)+c_beta (y)e. $

#lead([Theorem 3. Pivot and residual.])[
For any $gamma>0$ the least shift $beta>=0$ enforcing #box[$d_beta>=gamma B$] is
$ beta_gamma=max(0,(gamma B-d)/alpha), quad d_(beta_gamma)=max(d,gamma B). $
For any defined pivot, $ell q_beta=beta c_beta$ and
$ S p_beta (y)-b=F(T q_beta (y)-y). $
]

#proof[The first claim is a scalar inequality since $alpha>0$. For the pin use $ell H=0$ and $ell e=1$. The first term of Lemma 2 vanishes because $Pi A v=Pi(b-D y)$ and $Pi A h_beta=Pi chi$. The pivot enforces the total equation, leaving precisely the displayed residual.]

For $0<gamma<=1$ compute $g_0=eta h-(1-gamma)B$. If $g_0>0$, subtract $(g_0/alpha)e$ from $h$ and use $gamma B$ directly as denominator. Otherwise keep $h$ and $d$. This identity avoids one nearly cancelling addition in the active branch. The preceding dot product and all other operations still carry rounding error.

== A second guard and an interval variant

With nonnegative weights in $eta$, $beta_"peak"=max(0,max_i h_i)$ gives $h_beta<=0$ componentwise and hence $d_beta>=B$. It can move farther than $beta_1$.

Suppose $B>=B_0$, $alpha>=alpha_0>0$, $eta h<=t_1$ and an additive error $r$ in the pivot satisfies $abs(r)<=E$. For #box[$0<=gamma<=1$], the least nonnegative displacement ensuring $d+alpha beta+r>=gamma B$ for *every* independent choice in this set is
$ max(0,(t_1+E-(1-gamma)B_0)/alpha_0). $
Indeed the smallest slack occurs simultaneously at $B_0,alpha_0,t_1,-E$. This is a conditional guard. The measured code uses the nominal rule above.

== Charging an inexact quotient to the residual

Write $hat(c)$ for any computed scalar, $q=v-hat(c)h_beta$ and $delta=hat(c)d_beta-(m b-eta v)$. When the reference response is exact, the residual is
$ S(C q+hat(c)e)-b=F(T q-y)+delta/(m z) z. $
If $abs(d_beta-d')<=E$ and $abs(hat(c)d'-(m b-eta v))<=L$, then $abs(delta)<=abs(hat(c))E+L$. For $d_beta>=gamma B>0$, this also bounds $abs(hat(c)-c_beta (y))$ by $(abs(hat(c))E+L)/(gamma B)$. Errors elsewhere still require Lemma 2 or a fresh check of the full equations.

#linebreak-section(6,[A rank-one change and two distinct failures])

Throughout §§6–10 take $B,alpha>0$, assume rigidity and choose $w$ with $C w=e$. Use the abbreviations
$ kappa=ell w, quad u=T w, quad g=eta H D, quad xi=T(h+(d/alpha)e). $
The linear part of the pivot response is
$ K_beta=H+h_beta (eta H)/d_beta, quad R_beta=I+T K_beta D, quad s_beta=T q_beta (0). $
Thus $c_beta (y)=c_beta (0)+(g y)/d_beta$, $q_beta (y)=q_beta (0)-K_beta D y$ and
$ r_beta (y):=T q_beta (y)-y=s_beta-R_beta y. $
The same notation $r_infinity (x)=s_infinity-R_infinity x$ applies to the scaled solve.

#lead([Theorem 4. Exact rank-one relation.])[
For $d_beta!=0$,
$ g u=alpha kappa-d, quad R_infinity u=xi, quad R_beta=R_infinity (I+(u g)/d_beta), $
$ R_beta u=theta_beta xi, quad theta_beta=(alpha(beta+kappa))/d_beta. $
If $S$ and $C$ are injective, $R_beta$ is invertible exactly when $beta+kappa!=0$.
]

#proof[Apply the split to $w$. Since $A w+D u=chi$ and $eta w=B$, Lemma 1 yields
$ H D u=h-w+kappa e, quad eta H D u=alpha kappa-d. $
Substitution into $R_infinity u=u+T P_(eta,e) H D u$ gives $xi$. The scalar identity $1/alpha=(beta+d/alpha)/d_beta$ gives
$ K_beta=M_0+(h+(d/alpha)e)(eta H)/d_beta. $
Consequently $R_beta=R_infinity+xi g/d_beta$. Evaluate on $u$ to obtain the second line. If $beta+kappa!=0$, direct multiplication shows
$ R_beta (I-(u g)/(alpha(beta+kappa)))=R_infinity. $
Now apply scaled regularity from §4. Conversely if $beta+kappa=0$, then $g u=-d_beta!=0$ so $u!=0$, but $R_beta u=0$.]

== An independent kernel check

Suppose $b=0$, $R_beta y=0$, $S,C$ are injective and $beta+kappa!=0$. Theorem 3 gives $p_beta=0$, hence $q_beta+c_beta w=0$. Applying $ell$ yields $(beta+kappa)c_beta=0$. Therefore $c_beta=0$, $q_beta=0$ and $y=T q_beta=0$. This direction needs neither rigidity nor the rank-one factorization.

The pivot $d_beta$ controls whether the scalar quotient exists. The second factor controls invertibility of the resulting interface equation. For positive scaling, $kappa>0$ makes every nonnegative repair safe on the second count. These statements are algebraic and supply no uniform condition-number estimate.

#linebreak-section(7,[How to move an unfinished iteration])

A solver may need a safer pivot after computing an iterate. Changing the scalar formula at the same interface vector generally changes the pressure. There is a simple adjustment that transports both the pressure and the complete interface residual. A prescribed scalar $c_0$ can be arbitrary in the following construction.

Set $b_0=b-c_0 chi$, $v_0=H(b_0-D x)$ and
$ q^* (x)=v_0+((m b_0-eta v_0)/alpha)e. $
If $c_0=(m b)/B$ then $m b_0=0$, giving the scaled prescription of §4. With $c_0=0$ the same formula accepts unbalanced loads.

#lead([Theorem 5. Exact transport.])[
Given $y$ and $d_beta!=0$, put $c=c_beta (y)$ and $x=y+(c-c_0)u$. Then
$ q^* (x)=q_beta (y)+(c-c_0)w, $
$ C q^* (x)+c_0 e=p_beta (y), quad T q^* (x)-x=r_beta (y). $
If $beta+kappa!=0$, the map from $y$ to $x$ is bijective.
]

#proof[Write $t=c-c_0$. The direction formula in Theorem 4 gives
$ v_0=H(b-D y)-c_0 h-t(h-w+kappa e)
      =q_beta (y)+t w-(beta c+t kappa)e. $
The first two terms on the right have $eta$-total $m b-c B+t B=m b_0$. The scalar correction in $q^*$ therefore cancels the last term. Apply $C$ and $T$ separately, using $C w=e$ and $T w=u$.

For the inverse, $ell q^* (x)=(beta+kappa)c-kappa c_0$, which recovers $c$. Alternatively the affine law in §6 gives
$ c_beta (y+t u)=c_beta (y)+t(theta_beta-1). $
Thus $t=(c_beta (x)-c_0)/theta_beta$ and subtracting $t u$ recovers $y$. Conversely substituting this expression at any $x$ returns $x$.]

== A switch that uses the current scalar

For a new pivot $beta'$ satisfying both regularity conditions, keep $c_0$ fixed and apply the inverse transport with $beta'$ to $x$. The resulting pressure and interface residual agree exactly with the old ones. In particular the stored pressure of a warm start need not be discarded. The pin identity also gives an immediate formula. For $c'=c_(beta') (y')$,
$ c'=((beta+kappa)c)/(beta'+kappa), quad y'=y+(c-c')u, quad
 q_(beta') (y')=q_beta (y)+(c-c')w. $
This form needs two vector updates if $w$ and $u$ are cached. It follows by equating the two representations of $q^* (x)$. Re-evaluating the physical residual after changing variables is prudent in finite precision.

The short recurrence or orthogonal basis of a running Krylov method need not survive the switch. Rebuilding that basis is a separate decision.

With $c_0=(m b)/B$, Theorem 5 at $y=0$ also gives the right-hand side relation
$ s_infinity=s_beta+(c_beta (0)-c_0)xi. $
Both the matrix difference and the load difference now lie along the same known vector.

#linebreak-section(8,[Which Krylov step first solves the pressure?])

Use either $R=R_infinity$ with $G=T M_0$ or a regular $R=R_beta$ with $G=T K_beta$. The same argument works for the zero-storage choice in §4 under its injectivity hypothesis. Since $H z=0$, each response kills $z$ and therefore ignores the part removed by $Pi$. Thus
$ R=I+G F, quad L=I+F G, quad F R=L F. $
Assume $R$ is invertible. If $L v=0$, then $R G v=0$, hence $G v=0$ and $v=0$. The reverse implication follows by swapping the factors.

Start at $y$ with $r=s-R y$. For $n>=0$ define $cal(K)_n (R,r)=spanop {r,R r,dots,R^(n-1)r}$, using the zero space for $n=0$. Let $cal(C)$ denote the span of all nonnegative powers on the starting vector and define the grade by $grade(R,r)=dimop cal(C)(R,r)$. Search over corrections $v in cal(K)_n (R,r)$ using the loss $phi(F(r-R v))$, where $phi(0)=0$ and $phi(x)>0$ for $x!=0$. This includes norms on cell space even when the induced interface loss is a seminorm.

#lead([Theorem 6. First exact physical step.])[
A minimizer exists and every minimizer gives $S p=b$ precisely when
$ n>=n_p=grade(L,F r), quad n_p<=rank F. $
The first attainable zero of the entire interface residual is $n_i=grade(R,r)$. Moreover
$ n_i-n_p=dimop (cal(C)(R,r) inter ker F) in {0,1}. $
]

#proof[By induction $F cal(K)_n (R,r)=cal(K)_n (L,F r)$. Thus attainable physical residuals are exactly $F r-L x$ over that image. An invertible map on its finite-dimensional invariant cyclic space reaches zero at the grade. Earlier success would make the starting vector dependent on its subsequent powers before the first dependence, which is impossible. Attaining zero proves existence and forces every minimizer to yield zero. The converse follows because a minimizer is required to exist. The image space lies in $im F$.

The same argument on $R$ gives $n_i$. Mapping the whole cyclic space and applying rank–nullity gives the difference. If $h=r-R v$ has $F h=0$, then $R h=h$, so $v+h$ solves the entire system. Since $h in cal(K)_(n+1)(R,r)$, one additional step always suffices.]

This is an exact-arithmetic statement for a full search space. The grade can be zero even when the interface residual is nonzero. A norm of the interface residual alone may therefore request work after the pressure has already been recovered.

== Why the loss matters on the same search line

For an illustration independent of the grid, set $W=RR^2$, $V=RR$, $F=(1,0)$, $G=(1,0)^T$ and $r=(1,1)^T$. Then $R=diag(2,1)$ and $L=2$. A correction $t r$ leaves interface residual $(1-2t,1-t)^T$.
#tg((100pt,54pt,1fr,1fr),
  [Objective], [Best $t$], [Interface residual], [Observed residual],
  [Physical absolute value], [$1/2$], [$(0,1/2)^T$], [$0$],
  [Interface Euclidean norm], [$3/5$], [$(-1/5,2/5)^T$], [$-1/5$],
)
#caption([Table 2.])[The same one-dimensional search can reach exact pressure or the smallest interface norm. The second search direction resolves both equations, so the grades differ by exactly one.]

#linebreak-section(9,[One projected system for every regular pivot])

Let $c_0=(m b)/B$ and use $G=T M_0$ from the scaled formulation. The vectors $u,xi$ of §6 obey $R_infinity u=xi$. Suppose the row $j$ sees both, meaning $j u!=0$ and $j xi!=0$. Define a projection and a square operator on the original interface space by
$ J=I-(xi j)/(j xi), quad cal(L)=I+J G F J, quad overline(s)=J s_infinity. $
This construction keeps the operator nonsingular on all of $W$. On $ker j$, $cal(L)$ is just $J R_infinity$. The extra identity on the complementary dimension avoids solving a singular projected system.

#lead([Theorem 7. Common solve and restoration.])[
If $R_infinity$ is invertible, then $cal(L)$ is invertible. For any common iterate $y$ use
$ x_beta=J y+(j(s_beta-R_beta J y))/(theta_beta j xi) u. $
Use the same formula with $theta_infinity=1$ for the scaled prescription. Every regular choice has the same restored residual
$ s_beta-R_beta x_beta=J(overline(s)-cal(L)y). $
Their pressures agree whenever $S$ is injective.
]

#proof[Since $j cal(L)=j$, any kernel vector $v$ has $j v=0$. Now $J R_infinity v=0$ implies $R_infinity v$ is a multiple of $xi$. By invertibility $v$ is a multiple of $u$. Since $j u!=0$, $v=0$.

Apply $R_beta u=theta_beta xi$ in the restoration. The resulting residual is $J(s_beta-R_beta J y)$. By §§6–7, $J s_beta=J s_infinity$ and $J R_beta=J R_infinity$, as the changes lie along $xi$. Finally $J cal(L)=J R_infinity J$ and $J^2=J$. Applying $F$ gives equality of physical residuals, and injectivity of $S$ gives equality of pressures.]

== What the projection costs

Computing $xi$ uses $h$, $d$ and one application of $T$. A matrix-free product applies $J$ twice, with one ordinary application of $G F$ between them. Restoring $x_beta$ requires the coefficient along $u$. The unprojected products used to form the residual can be retained for this purpose. No triangular factorization of the full physical matrix occurs in these identities.

For an initial $y in ker j$, the common residual lies in $ker j$ and that subspace is invariant. The grade for the full common residual is therefore bounded by $dimop W - 1$. The next section gives a sharper physical bound by choosing $j$ from cell space.

== Matrix-free prescription

#tg((90pt,1fr),
  [Stage], [Action in exact arithmetic],
  [Prepare], [Compute $w,u,xi$. Select $j$ and check both pairings. Build $overline(s)=J s_infinity$.],
  [Product on $v$], [Set $t=J v$, $q=M_0 D t$ and return $v+J T q$. This is $cal(L)v$ because $M_0 Pi=M_0$.],
  [Observe], [For the common residual $rho=overline(s)-cal(L)y$ evaluate $F J rho$ in cell space.],
  [Recover], [Apply the scalar formula of Theorem 7 at the selected pivot. Recover exterior pressures, update the face flux and check the full grid.],
)
#caption([Table 3.])[These operations describe the projected algorithm. The six measured variants solve their own systems without the extra projection $J$.]

#linebreak-section(10,[The failed pivot identifies a useful direction])

Assume $R_infinity$ is invertible. A direction $u$ is visible if $F u!=0$. Since $F xi=(I+F G)F u$ and $I+F G$ is invertible, $F xi$ is then nonzero too. Choose a cell row $f$ that is nonzero on both, and set $j=f F$. Such a row exists. For example, choose one coordinate nonzero on each vector. If neither coordinate sees both, their sum does.

#lead([Theorem 8. Loss of one physical dimension.])[
For a visible $u$, the projection of §9 has
$ rank(F J)=rank F-1. $
For *every* initial common iterate, minimizing a positive-definite cell loss of $F J(overline(s)-cal(L)y)$ over full Krylov corrections yields exact restored pressure by step $rank F-1$. The same row serves every load and regular pivot. If $d<=0$ and $alpha,kappa>0$, the direction is always visible.
]

#proof[The relation
$ F J=F-(F xi)(f F)/(f F xi)=P_(f,F xi) F $
shows $im(F J)=im F inter ker f$. The restriction of $f$ to $im F$ is nonzero. Its kernel has codimension one. Now factor $cal(L)=I+(J G)(F J)$ and apply Theorem 6 with $F J$ as the observation. Theorem 7 identifies the observed residual with the restored physical residual.

Because $H z=0$, the row $g=eta H D$ factors as $eta H F$. If $F u=0$, then $g u=0$ and Theorem 4 implies $d=alpha kappa$. This contradicts $d<=0$ when $alpha,kappa>0$.]

== What if the direction is invisible?

If $F u=0$ then $xi=u$ by $R_infinity=I+G F$. Multiplying the shift and load formulas by $F$ kills their changes. At the same interface vector $y$, the two untransported prescriptions already give equal physical residuals. They give identical pressure when $S$ is injective. No dimension saving is inferred from this direction.

== The meaning of the improvement

Since $im F$ lies in $ker m$, $rank F<=dimop V-1$. At a nonpositive pivot the bound for the projected physical search is at most $dimop V-2$. Removing one observable dimension improves an upper bound. The actual grade can be smaller before or after projection. The first step in §15 illustrates how the two stopping objectives separate even with exact data.

A row chosen only for nonzero pairings may have small denominators in floating point. Neither a good angle nor a speedup follows from the existence proof. Our measured methods in §16 do not include this projection.

== A direct diagnostic for the chosen row

In Euclidean coordinates record the two normalized pairings
$ rho_u=abs(j u)/(norm(j)_2 norm(u)_2), quad
 rho_xi=abs(j xi)/(norm(j)_2 norm(xi)_2). $
The formula for $J$ gives $norm(J)_2<=1+1/rho_xi$. Also, if the scalar numerator in the restoration has error at most $epsilon$ and its denominator is exact, the induced vector error is at most $epsilon norm(u)_2/abs(theta_beta j xi)$. These are elementary sensitivity checks, separate from the rank proof. Large amplification would justify keeping the unprojected solve even when an observable direction exists.

#linebreak-section(11,[A three-layer pressure matrix])

Consider the transverse constant mode of a wall-bounded grid with three retained layers. Exterior layers have zero storage and density one. The homogeneous exterior response to a constant boundary value is constant, so it adds no stiffness in this mode. We work per transverse grid point, with density $(1,r,1)$, storage $(a,t,a)$, $a>0$, $r>0$ and $t>=0$. The end values match the reference.

#let layers = {
  set text(size:9.7pt)
  let data = (([Exterior],[1],[0]),([First],[1],[$a$]),([Middle],[$r$],[$t$]),([Last],[1],[$a$]),([Exterior],[1],[0]))
  box(width:100%,height:108pt)[
    #for (i,entry) in data.enumerate() {
      let x=71pt + 74pt*i
      let bg=if i==2 {rgb("#f9ede4")} else if i==0 or i==4 {rgb("#eff2f3")} else {tint}
      place(top+left,dx:x,dy:25pt,rect(width:68pt,height:59pt,inset:4pt,fill:bg,stroke:.42pt+rule)[
        #align(center)[#text(fill:if i==2 {rust} else {ink},weight:"bold",entry.at(0)) \
          #v(3pt)#entry.at(1) \
          #v(3pt)#entry.at(2)]
      ])
    }
    #place(top+left,dx:146pt,dy:16pt,line(length:215pt,stroke:1.2pt+teal))
    #place(top+left,dx:218pt,dy:1pt,head[Retained band])
    #place(top+left,dx:2pt,dy:47pt,text(fill:grey,[Density]))
    #place(top+left,dx:2pt,dy:65pt,text(fill:grey,[Storage]))
    #place(top+left,dx:145pt,dy:91pt,text(fill:teal,[First plane sets the pressure pin.]))
  ]
}
#layers
#caption([Figure 2.])[The reduction is for plane-constant fields. The full tests also excite transverse modes. Removing one exterior layer at each wall does not remove its particular load.]

Write $lambda_f=2/(1+r)$ and define the symmetric path matrix
$ L(a,t,g)=mat(a+g,-g,0;-g,t+2g,-g;0,-g,a+g). $
Then $S=L(a,t,lambda_f)$ and $A=L(a,a,1)$. The quadratic form of $L(a,t,g)$ at $(x,y,v)$ is
$ a(x^2+v^2)+t y^2+g((x-y)^2+(v-y)^2), $
strictly positive for a nonzero field when $g>0$. Both matrices are positive definite. The projection uses $z=A e=a e$ with $m=(1,1,1)$, $ell=(1,0,0)$.

== The actual split on this mode

Let $U=(6+a)/(6+r t)$, $delta=(r-1)/(r+1)$ and $C=diag(1,r U,1)$. With three interface slots,
$ T(x,y,v)=(delta(x+U y),-delta(U y+v),(1-U)y), $
$ D(i,j,k)=(-i+k,i-j+4k,j+k). $
The third column gathers the two axial neighbors and four equal transverse neighbors. Direct multiplication gives $S C=A+D T$. For instance, $1-delta=lambda_f$, $1+delta=r lambda_f$ and $(6+r t)U=6+a$. The implementation omits inactive rows. The algebra keeps the slots so the same formulas apply even if $r=1$ or $U=1$.

For a direct check, the first component of $A q+D T q$ is $(a+1-delta)x-(1+delta)U y$. The middle component is
$ -(1-delta)(x+v)+(6+a+(2delta-4)U)y
    =-lambda_f (x+v)+(t+2lambda_f)r U y. $
Reflection exchanges the end components. This proves the split on arbitrary triples, including nonsymmetric fields. It also shows why replacing the coefficient six by the number of axial neighbors would change the model. Four transverse neighbors carry the same value as the center and still enter the chosen scaling.

#linebreak-section(12,[One pole at every positive density ratio])

For $b=(b_1,b_2,b_3)^T$ put $h_3=(b_3-b_1)/(1+a)$. The pinned inverse on the reference path and its response to $chi=(a,t,a)^T$ are
$ H b=(0,(b_2-b_1+h_3)/(3+a),h_3)^T, quad h=(0,(t-a)/(3+a),0)^T. $
Indeed $A H b=b-((b_1+(H b)_2)/a)A e$, so the two projections in Lemma 1 agree. The physical total and the scaled row are $B=2a+t$ and $eta=(a,r t U,a)$. Therefore
$ d(a,r,t)=2a+t-r t U (t-a)/(3+a). $

#lead([Theorem 9. A genuine obstruction.])[
For each $a,r>0$ there is a unique $t_*>=0$ with $d(a,r,t_*)=0$. It lies strictly above $a$. At $t_*$ the balanced load $(1,-2,1)^T$ admits no scalar correction at the initial interface iterate $y=0$ in the original prescription. The physical equation still has a unique solution.
]

#proof[Clear the positive denominator and define
$ (3+a)(6+r t)d=-3r t^2+P t+Q, $
$ P=6(3+a)+3r a(4+a), quad Q=12a(3+a). $
Put $t_*=(P+sqrt(P^2+12r Q))/(6r)$. Squaring and substituting gives
$ d=(t_*-t)(3r t+Q/t_*)/((3+a)(6+r t)). $
The second factor is positive for $t>=0$, so $d$ changes sign once. As $d(a,r,a)=3a>0$, the root lies above $a$.

For the displayed load, $H b=(0,-3/(3+a),0)^T$ and $m b-eta H b=3r t_* U/(3+a)>0$. The equation $c d=m b-eta H b$ is inconsistent. Section 11 gives positive definiteness independently of this elimination.]

== Two exactly representable benchmark poles

#tg((60pt,74pt,1fr,50pt,38pt,47pt),
  [Input], [$(a,r,t_*)$], [Original $d$ as $t$ varies], [$B$], [$alpha$], [$beta_(1/2)$],
  [Unit], [$(3/4,1,12)$], [$(12-t)(16t+15)/(20(t+6))$], [$27/2$], [$6$], [$9/8$],
  [Dense], [$(3/2,16,9)$], [$(9-t)(32t+6)/(3(16t+6))$], [$12$], [$51/5$], [$10/17$],
)
#caption([Table 4.])[Totals and shifts in the last three columns are evaluated at $t_*$. For the half margin the new pivots are $27/4$ and $6$. Multiplying a plane by its number of cells rescales both totals, leaving the shifts unchanged.]

Every positive margin now yields a regular system. In this model $w=(1,1/(r U),1)^T$, hence $kappa=1$, and the two positivity conditions hold even when the central storage vanishes.

== What becomes large?

For the balanced load above the original scalar would be
$ c=(3r t U)/((3+a)d) $
at $y=0$. Its numerator stays positive and finite as $t$ tends to $t_*$. The factorization shows that $c$ has a simple pole, even though the physical inverse at $t_*$ exists. For a right-hand side with vanishing numerator the original scalar may instead be undetermined. This distinction explains why a test of the pivot is needed before a particular load is used.

#linebreak-section(13,[Two crossings as reference Mach varies])

Take a linear acoustic law with unit time and grid scales. The nondimensional bulk modulus is one in the retained ends and $1/k$ in the central layer. For $k>0$ and a positive reference Mach number $M$, storage is $a=M^2$ at the ends and $t=k a$ in the center. The exterior layers of the model still have zero storage. Varying $M$ moves both $a$ and $t$.

Define the positive parameter $lambda=2(k+2)/(r k)$, $mu=k-4-lambda$ and $Delta=2 sqrt(3lambda)-mu$. The numerator in §12 simplifies to give
$ d(a,r,k a)=(3r k a)/((3+a)(6+r k a)) Q(a), $
$ Q(a)=a^2-mu a+3lambda=(a-sqrt(3lambda))^2+a Delta. $

#lead([Theorem 10. Critical density.])[
For $0<k<=4$ the pivot is positive for $M,r>0$. If #box[$k>4$] set
$ r_*=(2(k+2))/(k(sqrt(k-1)-sqrt(3))^2). $
If $r<r_*$ the pivot stays positive. If $r=r_*$ it vanishes only at $a=sqrt(3lambda)$, without changing sign. For $r>r_*$ there are two positive roots
$ a_(plus.minus)=(mu plus.minus sqrt(mu^2-12lambda))/2. $
The pivot is negative exactly between them. The two failure points in $M$ are $sqrt(a_(-))$ and $sqrt(a_(+))$.
]

#proof[For $k<=4$, $Delta>0$. Otherwise factor
$ Delta=(sqrt(lambda)+sqrt(3)-sqrt(k-1))(sqrt(lambda)+sqrt(3)+sqrt(k-1)). $
The second factor is positive. The first vanishes exactly for $r=r_*$ and decreases as $r$ grows. The completed square settles $Delta>=0$. For $Delta<0$, $mu>2sqrt(3lambda)>0$ makes the discriminant positive and less than $mu^2$. Both roots are positive. Factoring $Q$ gives the signs.]

== A sign-change search can miss the failure

#tg((54pt,58pt,128pt,1fr),
  [Ratio $k$], [Density $r$], [Factorization of $Q$], [Zero set in $a=M^2$],
  [$16$], [$1$], [$(a-3/4)(a-9)$], [Two roots at $3/4$ and $9$],
  [$6$], [$16$], [$(a-1/3)(a-3/2)$], [Two roots at $1/3$ and $3/2$],
  [$13$], [$10/13$], [$(a-3)^2$], [A double root at $3$],
)
#caption([Table 5.])[The first two paths each meet a benchmark pole in Table 4. The second crossing on either path, and the tangency in the third row, follow from the algebra. The 84 numerical conditions in §17 vary $t$ at fixed $a$.]

The parameter $M$ governs a frozen pressure equation. It is independent of the local velocity that would determine an actual flow Mach number.

#linebreak-section(14,[Exactly when does the old formula survive?])

The positivity threshold $k<=4$ does not give a uniform relative margin. For $a=M^2>0$, let $R=d/B$ in this section only. Direct substitution gives
$ R=1-(k-1)/(k+2) dot (r k a(6+a))/((3+a)(6+r k a)). $

#lead([Theorem 11. Sharp uniform floor.])[
Fix $k>0$. Over all positive density ratios and all positive reference Mach numbers,
$ inf_(r,M>0) R=min(1,(4-k)/(k+2)). $
For $0<=gamma<=1$ the minimum shift is zero on that entire family precisely when
$ k<=(4-2gamma)/(1+gamma). $
In particular, the half-margin formula needs no shift on the entire family exactly for $k<=2$.
]

#proof[For $k<=1$ the ratio is at least one. For any $epsilon>0$, setting $a=1$ and $r=epsilon/k$ gives $R<1+epsilon$. For $k>1$ write
$ R-(4-k)/(k+2)=(k-1)/(k+2) dot (12(3+a)+r k a^2)/((3+a)(6+r k a))>0. $
Take $r=6/(k a^2)$. The excess becomes
$ (k-1)/(k+2) dot (a(7+2a))/((3+a)(1+a))<3a. $
Thus $a=epsilon/3$ approaches the claimed floor within $epsilon$. Every positive $a$ is $M^2$ for some $M>0$. Solving $gamma<=min(1,(4-k)/(k+2))$ proves the last assertions.]

#let floorplot = {
  let x(k)=33pt + 44pt*k
  let y(r)=99pt - 80pt*r
  let f(k)=calc.min(1,(4-k)/(k+2))
  set text(size:9pt)
  box(width:100%,height:150pt)[
    #for r in (1,.5,0) {
      place(top+left,line(start:(x(0),y(r)),end:(x(6),y(r)),stroke:if r==0 {.7pt+grey} else {.45pt+rule}))
      place(top+left,dx:7pt,dy:y(r)-4pt,text(fill:grey,str(r)))
    }
    #for k in range(7) {
      place(top+left,line(start:(x(k),14pt),end:(x(k),123pt),stroke:.42pt+rule))
      place(top+left,dx:x(k)-2.5pt,dy:130pt,text(fill:grey,str(k)))
    }
    #place(top+left,curve(curve.move((x(0),y(1))),..range(1,241).map(i=>curve.line((x(i/40),y(f(i/40))))),stroke:1.65pt+teal))
    #for (k,txt) in ((1,[Full]),(2,[Half]),(4,[Zero])) {
      place(top+left,dx:x(k)-2.5pt,dy:y(f(k))-2.5pt,circle(radius:2.5pt,fill:rust))
      place(top+left,dx:x(k)+7pt,dy:y(f(k))-10pt,text(fill:rust,weight:"bold",txt))
    }
    #place(top+left,dx:310pt,dy:128pt,text(fill:grey,[$k$]))
    #place(top+left,dx:327pt,dy:14pt,box(width:118pt)[
      #set par(justify:false,leading:4.3pt)
      #head[Worst relative pivot] \
      The plotted quantity is the greatest lower bound for each material ratio $k$. It can be approached by changing density and Mach together.
    ])
  ]
}
#floorplot
#caption([Figure 3.])[At $k=4$ every finite positive pair still gives $d>0$. Yet no positive uniform floor remains. The zero-storage point $M=0$ has its own rule in §4.]

For the three nominal floors $1$, $1/2$ and $1/16$, the respective largest material ratios guaranteeing no shift everywhere are $1$, $2$ and $62/17$. Above each threshold some pairs of density and Mach require a shift. Other pairs can still use the old formula. This is a rule for the end-matched three-layer model. It says nothing about exact bit agreement in a particular implementation.

#linebreak-section(15,[One projected step on the three-layer mode])

#lead([Corollary 12. A common row for all loads.])[
Fix $a,r>0$ and $t>=t_*(a,r)$. There is a single row $j$ for these coefficients such that, for every positive margin $gamma$, every load and every starting vector, one full projected Krylov step with the physical objective suffices to recover exact pressure. Either the initial pressure is already exact or one search direction is enough.
]

#proof[Section 12 gives $d<=0$, $alpha>0$ and $kappa=1$. Theorem 8 supplies a row independent of load and margin. The cell space has dimension three, so $rank F<=2$ and $rank(F J)<=1$. By Theorem 3 every such shift is nonnegative with positive pivot. Theorems 4 and 7 give a regular system and the restoration. The one-step conclusion follows.]

== An exact check with a nonzero remaining residual

Use the dense pole $(a,r,t)=(3/2,16,9)$, $b=(2,-2,0)^T$ and $y=0$. Choose the row $j=(1,-1,2)$ on the three interface slots. This is $f F$ for $f=(1/3)(-1,2,-1)$. Direct substitution gives
$ j u=17/4, quad j xi=169/51, quad overline(s)=(2154,-126,-1140)^T/2873. $
With $v=(17/11) overline(s)$, the residual of the common solve is
$ overline(s)-cal(L)v=6840/31603 (-1,1,1)^T. $
The vector $(-1,1,1)^T$ lies in $ker j$ and its $D$-image is $(2,2,2)^T$. Thus $F J$ annihilates this residual. For $gamma=1/2$ the restored pressure is
$ p=(11356/9295,-34/169,-136/9295)^T. $
It satisfies $S p=(2,-2,0)^T$. One may verify all numbers with rational arithmetic. The interface residual is visibly nonzero. Here $F overline(s)=(-6/17,0,6/17)^T$. The unique step length that cancels this vector is $17/11$. It leaves a nonzero full residual, so no other choice on that line can solve the interface system. Theorem 6 then gives two steps for the full residual.

#slot([Why this direction works.])[
For $y=(i,j_2,k_3)^T$ in $ker j$, $F y=(-w_0,0,w_0)^T$ with $w_0=(i+j_2)/2$. This antisymmetric cell mode has eigenvalue $1+a$ under the reference path. The scaled mean removes the pin. Hence $F cal(L)y=(1-delta/(1+a)) F y$ on $ker j$, giving the factor $17/11$ above. The displayed substitution is an illustrative hand calculation. The general existential claim is checked by Lean.
]

The same calculation can be restored at any of the three nominal margins. At this pole $beta_gamma=20gamma/17$ and $theta_beta=1+1/beta$, with $d_beta=12gamma$. For example, $gamma=1/2$ gives $beta=10/17$ and $theta_beta=27/10$. Although $x_beta$ changes, $p$ and the remaining residual do not. The accompanying record gives the exact arithmetic to reproduce these values.

#lead([Boundary of the claim.])[
One projected step counts a Krylov direction. It excludes reference solves, forming the row, restoration and certification. A three-dimensional grid also carries nonconstant transverse modes. Its step count is measured separately in §17.
]

#linebreak-section(16,[Six implementations and the three test sets])

The full problem in §3 uses walls normal to the axial coordinate and periodic transverse directions. A band contains the variable part. Each exterior layer has constant material within its transverse plane. A transverse FFT and axial tridiagonal elimination reduce each exterior to a boundary response and a load for the band. Final back substitution recovers exterior pressures. The interface rows model jumps and changes in storage times density. Details of the split and baseline are in [1, §§11–12].

For an interior cell with density $rho_i$, storage $s_i$ and reference addition $tau_i$, the split uses $U_i=(6+tau_i)/(6+rho_i s_i)$ and $C_i=rho_i U_i$. A density jump from cell $i$ to cell $j$ contributes the oriented column $e_j-e_i$ and row
$ ((rho_j-rho_i)/(rho_j+rho_i))(U_i q_i+U_j q_j). $
Where the product changes, a second type of column sums the six neighboring coordinates with row $(1-U_i)q_i$. The scalar response $chi=S e$ includes exterior contributions from the retained boundary planes. The integrated exterior particular solutions determine the band load total. The full predicted source sums to zero because wall fluxes vanish and periodic faces cancel.

#tg((63pt,116pt,1fr),
  [Variant], [Constant component], [Implementation],
  [#mono[legacy]], [$beta=0$], [Original code. Reject if $abs(d)<=10^(-12) B$ for positive storage.],
  [#mono[scaled]], [$c_0=(m b)/B$], [Use §4. No computation of $H chi$.],
  [#mono[peak]], [$max(0,max_i h_i)$], [Shift every entry of the auxiliary response and recompute the pivot.],
  [#mono[least]], [$gamma=1$], [Use the minimum displacement of §5.],
  [#mono[half]], [$gamma=1/2$], [Same branch, lower requested margin.],
  [#mono[small]], [$gamma=1/16$], [Same branch, smallest tested margin.],
)
#caption([Table 6.])[The code checks finiteness and positive masses before use. At zero storage all six retain the first-plane gauge. The auxiliary response uses only the zero transverse frequency if direct inspection finds $chi$ constant on each plane. A single unequal entry triggers the full transform.]

#slot([Archived inputs.])[
All six methods use the fixed #mono[strip_dc] route on 85 development and 26 additional frames from [1]. We disable its adaptive selector. The 111 input fingerprints agree with the archive. On the 92 frames with an archived result for this route, all reproduced baseline states match bit for bit.
]

#slot([Acoustic sweep.])[
A $12 times 8 times 8$ grid, band width six, combines two predicted face fields, three material profiles and 15 reference scales. The scales are zero and $2^j$ for
$ j in {-40,-30,-20,-10,-6,-3,-1,0,1,2,4,6,8,10}. $
Storage is $M^2/K_i$. The first profile has unit density and one layer with $K_i=1/32$. The second has densities 1 and 1000 with unit modulus. The third uses density labels 1, 1000 and 2700, with interior $1/K_i$ from $1/4$ to $4$. Other moduli are one. There are 90 inputs.
]

#slot([Pole neighborhoods.])[
On $5 times 4 times 4$ cells take Table 4 with central storage $t=t_*+epsilon$. For both families use $epsilon=0$ and $plus.minus 2^(-j)$ at
$ j in {49,36,30,26,20,17,12,8,4,0}. $
Each of 42 inputs is tested both with exterior elimination and with #mono[full_dc], which retains the exterior during iteration. All perturbations are exactly representable in binary64. The two routes give 84 conditions for each method.
]

#linebreak-section(17,[Where did the original solver fail?])

We keep a restart length of 20, a cap of 3,000 iterations and a whole-grid residual limit of $10^(-9)$. Success includes full recovery, checks of all rows, a certificate from the stored values and an independent NumPy check. A failed method receives no fallback result. The 1,710 rows count each method and condition once.

#tg((60pt,69pt,53pt,66pt,62pt,1fr),
  [Variant], [Archive steps], [Bit hits], [Acoustic steps], [Pole pass], [Pole steps total / max],
  [#mono[legacy]], [11,567], [111], [2,156], [45 / 84], [607 / 170],
  [#mono[scaled]], [12,614], [40], [3,378], [84 / 84], [588 / 9],
  [#mono[peak]], [11,567], [105], [2,145], [84 / 84], [630 / 10],
  [#mono[least]], [11,567], [108], [2,147], [84 / 84], [630 / 10],
  [#mono[half]], [11,567], [111], [2,148], [84 / 84], [630 / 10],
  [#mono[small]], [11,567], [111], [2,152], [84 / 84], [630 / 10],
)
#caption([Table 7.])[Every method passed all 111 archived and all 90 acoustic inputs. Bit hits count identical stored pressures and fluxes relative to the baseline on the archival set. Pole step counts include successful solves only. The baseline sum covers just 45 cases.]

#let stripmap = {
  let x(i)=100pt + i*16.5pt
  let y(i)=23pt + i*18pt
  let rows=(
    ("Unit · strip",".....xxxdddddxx......"),
    ("Unit · full",".....xxxdddddxxx....."),
    ("Dense · strip","......xxdddddxx......"),
    ("Dense · full","......xxdddddxx......"),
  )
  let exps=("0","4","8","12","17","20","26","30","36","49","0","49","36","30","26","20","17","12","8","4","0")
  set text(size:8.8pt)
  box(width:100%,height:126pt)[
    #for (i,val) in exps.enumerate() {
      place(top+left,dx:x(i),dy:9pt,box(width:15pt,align(center,text(fill:if i==10 {ink} else {grey},if i==10 {"•"} else {val}))))
    }
    #place(top+left,dx:0pt,dy:9pt,text(fill:grey,[Exponent $j$]))
    #for (i,row) in rows.enumerate() {
      place(top+left,dx:0pt,dy:y(i)+3pt,text(fill:ink,row.at(0)))
      for (k,sym) in row.at(1).clusters().enumerate() {
        let col=if sym=="." {teal} else if sym=="d" {ink} else {rust}
        place(top+left,dx:x(k),dy:y(i),rect(width:15pt,height:15pt,inset:0pt,fill:col,align(center+horizon,text(fill:white,weight:"bold",if sym=="." {"·"} else {upper(sym)}))))
      }
    }
    #place(top+left,dx:100pt,dy:99pt,text(fill:grey,[Negative offsets]))
    #place(top+left,dx:260pt,dy:99pt,text(fill:ink,[Zero]))
    #place(top+left,dx:381pt,dy:99pt,text(fill:grey,[Positive offsets]))
  ]
}
#stripmap
#caption([Figure 4.])[Legacy status in increasing order of $epsilon$. Teal dots mark passes. Dark D denotes pivot rejection (20). Rust X marks the iteration cap (19). The middle column is unperturbed. Every other column uses magnitude $2^(-j)$, including $2^0=1$ at the two ends.]

For the exact unit pole, the strip calculation with #mono[half] used five iterations. The upper bounds on all-row residual, pressure energy error and weighted flux error were below $1.374 times 10^(-15)$, #box[$2.265 times 10^(-15)$] and $2.609 times 10^(-15)$, respectively. On the dense pole it took ten iterations. These are full-grid results with the tested algorithms.

Across the 111 archived inputs the corresponding maxima for #mono[half] were below $4.932 times 10^(-10)$, $1.043 times 10^(-7)$ and $1.043 times 10^(-7)$. Independent rational elimination on the 42 pole inputs checked the bounds and work intervals on all 465 successful runs. The reference solutions served only in this subsequent check.

#lead([Choice after testing.])[
The standalone example defaults to #mono[half]. Both #mono[half] and #mono[small] reproduce every archived baseline state in Table 7, and the former requests the larger margin. This choice is retrospective. The #mono[scaled] variant used fewer steps on the pole tests and more on the acoustic tests. No method wins all criteria.
]

#linebreak-section(18,[Faster preparation, little pressure-time change])

Only the 111 archived inputs were timed. For each input a seeded order rotated by one position per pass. Six passes put each method in each position once, giving $111 times 6 times 6=3996$ timing records. Each pass rebuilt setups, reusing a case's setup across frames. The pressure stage ran on a single thread. Verification could use eight workers. The host was an Apple M4 Max under concurrent load.

#tg((60pt,68pt,65pt,60pt,67pt,1fr),
  [Variant], [Preparation], [Pressure], [Certified], [All checks], [Pressure wins],
  [#mono[scaled]], [1.8044], [0.9777], [0.9797], [0.9802], [1 / 6],
  [#mono[peak]], [1.7073], [0.9997], [0.9985], [0.9987], [3 / 6],
  [#mono[least]], [1.7700], [1.0044], [1.0022], [1.0011], [5 / 6],
  [#mono[half]], [1.7903], [1.0026], [1.0032], [1.0018], [4 / 6],
  [#mono[small]], [1.8055], [0.9977], [1.0016], [0.9986], [2 / 6],
)
#caption([Table 8.])[Within each pass, divide total baseline time by total variant time. Entries are medians of six ratios. Above one favors the variant. Preparation is the interface assembly and constant-component work inside the pressure stage. Initial solver setup is a separate charge in the certified total.]

#let timesplot = {
  let x(r)=79pt + (r - 0.95)*3080pt
  let y(i)=17pt + i*17.5pt
  let r=(.99209,1.00439,1.00076,1.01283,.96410,1.04281)
  set text(size:9pt)
  box(width:100%,height:143pt)[
    #for k in (.96,.98,1,1.02,1.04) {
      place(top+left,line(start:(x(k),5pt),end:(x(k),117pt),stroke:if k==1 {.85pt+grey} else {.43pt+rule}))
      place(top+left,dx:x(k)-10pt,dy:122pt,text(fill:grey,if k==1 {"1.00"} else {str(k)}))
    }
    #for (i,q) in r.enumerate() {
      let col=if q < 1 {rust} else {teal}
      place(top+left,dx:4pt,dy:y(i)-4pt,text(fill:grey,[Pass #str(i+1)]))
      place(top+left,line(start:(x(1),y(i)),end:(x(q),y(i)),stroke:1.55pt+col))
      place(top+left,dx:x(q)-2.6pt,dy:y(i)-2.6pt,circle(radius:2.6pt,fill:col))
      place(top+left,dx:402pt,dy:y(i)-4pt,text(fill:col,str(q)))
    }
  ]
}
#timesplot
#caption([Figure 5.])[Paired ratios for the #mono[half] pressure stage. Passes one and five took longer than their baselines. The observed range was 0.9641–1.0428. This small sample does not establish stable whole-stage acceleration.]

Every alternative reduced preparation time in all six passes. For #mono[half] the range was 1.7176–1.9228. But the baseline median for this part was 38.652 ms, about 0.47% of the 8,153.702 ms median pressure time per pass. Even eliminating it entirely would have limited effect. The median #mono[half] pressure time was 8,238.250 ms. Separate medians can order differently from the median of paired ratios.

A rough scale calculation isolates the opportunity. Holding all other costs fixed and dividing only the baseline preparation fraction by 1.7903 predicts a factor
$ 1/(1-0.00474+0.00474/1.7903) approx 1.0021. $
This uses the ratio of two separate median times to estimate a cost fraction. It is a sensitivity calculation, independent of the observed paired ratio of 1.0026. Larger gains would require a change to the iterations, modal solves or recovery.

The pressure stage includes recovery and C++ checks on all cells. The certified total adds feature extraction, setup, integer witness construction, checking and outward rounding. The last total adds a separate NumPy check. Compilation, case generation, reference solves, fingerprints and CSV output are excluded. None of the numbers is a comparison against the Ushijima implementations.

#linebreak-section(19,[What the saved flux certifies])

We summarize the separate error check from [1]. Return to the full grid of §3 and set $cal(A)=N^T W_f N+Sigma$, $R_f=W_f^(-1)$. For the stored fields $p,f$ form three distinct defects
$ d_f=f-u_f+W_f N p, quad r_c=N^T f-Sigma p, quad
 e_p=N^T u_f-cal(A)p=r_c-N^T d_f. $
They check the recorded face update, continuity and the pressure equation. The sign of $e_p$ is opposite to the matrix-minus-load residual used earlier.

Let $q$ be any exact solution. Define $norm(x)_Q^2=x^T Q x$ for a symmetric positive semidefinite matrix $Q$. The work error is the recorded decrease of quadratic energy less the exact decrease. Expansion gives
$ cal(E) &=(norm(u_f)_(R_f)^2-norm(f)_(R_f)^2-norm(p)_Sigma^2)/2
          - ((N^T u_f)^T q)/2 \
   &= -f^T R_f d_f + norm(d_f)_(R_f)^2/2 - norm(p-q)_(cal(A))^2/2. $
If the verifier establishes $r_c=N^T h_f+Sigma t$, any trial vector $v$ gives
$ 2v^T e_p-norm(v)_(cal(A))^2 <= norm(p-q)_(cal(A))^2
   <= norm(d_f-h_f)_(R_f)^2+norm(t)_Sigma^2. $
The bound on the weighted face error follows as well. Since $f-f_* = d_f-W_f N(p-q)$ for $f_*=u_f-W_f N q$, the triangle inequality gives
$ norm(f-f_*)_(R_f) <= norm(d_f)_(R_f)+norm(p-q)_(cal(A)). $

The lower bound on pressure follows by completion of the square. The upper pressure bound follows by substituting the witness into $e_p$ and using weighted Cauchy–Schwarz. Both ends use only recorded or constructed quantities. A sign is reported only when the resulting interval settles it.

== The same physical equation can give different signs

#tg((67pt,70pt,85pt,1fr),
  [Method], [Steps], [Error sign], [Enclosure of $10^(16) cal(E)$],
  [#mono[scaled]], [5], [Negative], [$[-2.973,-2.972]$],
  [#mono[peak]], [5], [Negative], [$[-1.864,-1.863]$],
  [#mono[least]], [5], [Negative], [$[-1.724,-1.723]$],
  [#mono[half]], [5], [Positive], [$[0.510,0.511]$],
  [#mono[small]], [5], [Positive], [$[3.482,3.483]$],
)
#caption([Table 9.])[Unit pole, strip elimination, full three-dimensional input. Intervals were widened outwards for display. The exact model is fixed. Each sign refers to the actual binary64 pressure and saved face flux of that method. The original solver rejected the pivot.]

Across 111 archived inputs #mono[scaled] yielded 18 opposite signs relative to the original, eight from negative to positive and ten from positive to negative. For #mono[half] no sign changed there, but three did on the 90 acoustic inputs. Equality of exact solutions cannot imply identity of stored arrays. A signed discrepancy in discrete pressure work alone does not identify a thermodynamic heat source.

#linebreak-section(20,[Verification, reproducibility and limits])

The Lean development uses real linear maps. It checks the projected inverse, residual identities, regularity and transport, the first physical Krylov index, the common projected system, the exact pole family and both material thresholds. Table 10 gives entry points. The accompanying #mono[claims.tsv] links the arguments to individual declarations.

#tg((88pt,127pt,1fr),
  [Sections], [Module], [Selected declaration],
  [3–4], [#mono[BandGaugeTest]], [#mono[exact_iff], #mono[discrepancy]],
  [4, 8], [#mono[BandPressure]], [#mono[physical]],
  [5], [#mono[BandPivotEnvelope]], [#mono[envelope], #mono[perturbed]],
  [6–7], [#mono[BandPivotSwitch]], [#mono[switch_exact]],
  [8], [#mono[BandDrop]], [#mono[gap_formula], #mono[drop_iff]],
  [9–10], [#mono[BandPivotGain]], [#mono[restored_pressure], #mono[physical_gain]],
  [11–12], [#mono[BandPivotExamples]], [#mono[genuine_obstruction]],
  [13–14], [#mono[BandPivotThreshold]], [#mono[acoustic_crossings], #mono[uniform_no_shift]],
  [15], [#mono[BandPivotOneStep]], [#mono[one_step]],
)
#caption([Table 10.])[Modules under #mono[proofs/formal] use Lean 4.19.0. The five roots and their dependency audit are under #mono[records/scaled-pressure]. The proof of the physical stopping criterion uses the full search-space theory from the earlier development.]

The source closure contains 59 local modules with 437 named source theorems, including dependencies. The audit and kernel replay agree. The recorded axioms are propositional extensionality, quotient soundness and classical choice. This checks the formal statements and their proofs. The mapping from floating-point arrays to the abstract hypotheses still requires separate review.

== Reproduction

From #mono[research], set #mono[x=examples/scaled-pressure]. With the configured proof environment, the commands below replay the kernel check, check the archive, audit rational path systems and test the illustrated stored fields. The last line requires the native verifier and its Python dependencies.
#block(inset:8pt,fill:tint,width:100%)[
  #mono("python3 -B verify.py scaled-pressure") \
  #mono("python3 -B \"$x/check.py\"") \
  #mono("python3 -B \"$x/algebra.py\"") \
  #mono("python3 -B \"$x/solve.py\" --verify \"$x/data/example.npz\" --controls")
]

The rational path check used 102 systems, including 24 with singular reference and positive physical storage. Among 94 positive-storage systems the original denominator was positive 76 times, negative 16 times and zero twice. It checked 468 applicable shift comparisons. The measured build used Apple clang 21, vDSP, Python 3.12.14, NumPy 2.5.5 and SciPy 1.18.1. The example directory supplies the inputs, patches, method order, timing data and rebuild commands.

#slot([Scope and disclosure.])[
The proofs do not verify the C++ implementation, FFT arithmetic or the complete coupled flow equations. Local Mach limits, turbulent transport, shock heating and motion of solid interfaces remain separate problems. This manuscript, code and Lean proofs were developed with AI assistance. Independent review and replication are needed. No claim of priority is made.
]

#pagebreak()
= References
#let bib(n,b) = block(above:9pt,below:9pt,width:100%,
 grid(columns:(24pt,1fr),[#head("["+str(n)+"]")],[#b]))

== Pressure algorithms and flow models

#bib(1,[KASUMI. _Certifying the sign of pressure work errors from stored face fluxes._ Working Paper 11, 27 December 2026. Companion manuscript, #mono[output/pdf/pressure-correction.pdf].])
#bib(2,[S. Ushijima, M. Takemura and I. Nezu. #link("https://doi.org/10.2208/journalam.5.133")[Implicit computational method for incompressible flows with collocated grid system]. _Journal of Applied Mechanics_, JSCE 5 (2002), 133–140.])
#bib(3,[S. Ushijima, Y. Okuyama and I. Nezu. #link("https://doi.org/10.2208/journalam.6.185")[Implicit computational algorithm for 3D incompressible flows with collocated grid system and its parallelization]. _Journal of Applied Mechanics_, JSCE 6 (2003), 185–192.])
#bib(4,[R. Motonishi and S. Ushijima. #link("https://doi.org/10.2208/jscejj.23-15020")[Pressure computations of incompressible density flow on collocated grid using 3D multigrid preconditioning]. _Japanese Journal of JSCE_ 80(15) (2024), 23-15020.])
#bib(5,[K. Aoki, S. Ushijima, N. Miyagi and D. Toriu. #link("https://doi.org/10.2208/jscejam.70.I_289")[Parallel 3D computational method for compressible fluids with high and low Mach numbers]. _Journal of Japan Society of Civil Engineers_, Series A2 70(2) (2014), I_289–I_296.])
#bib(6,[D. P. O’Leary and O. Widlund. #link("https://www.cs.umd.edu/users/oleary/reprints/j04.pdf")[Capacitance matrix methods for the Helmholtz equation on general three-dimensional regions]. _Mathematics of Computation_ 33(147) (1979), 849–879.])
#bib(7,[M. S. Dodd and A. Ferrante. #link("https://doi.org/10.1016/j.jcp.2014.05.024")[A fast pressure-correction method for incompressible two-fluid flows]. _Journal of Computational Physics_ 273 (2014), 416–434.])
#bib(8,[S. P. MacLachlan, J. M. Tang and C. Vuik. #link("https://doi.org/10.1016/j.jcp.2008.07.022")[Fast and robust solvers for pressure-correction in bubbly flow problems]. _Journal of Computational Physics_ 227 (2008), 9742–9761.])

== Low rank, paired products and projected iteration

#bib(9,[Y. Saad and M. H. Schultz. #link("https://doi.org/10.1137/0907058")[GMRES: A generalized minimal residual algorithm for solving nonsymmetric linear systems]. _SIAM Journal on Scientific and Statistical Computing_ 7(3) (1986), 856–869.])
#bib(10,[W. W. Hager. #link("https://doi.org/10.1137/1031049")[Updating the inverse of a matrix]. _SIAM Review_ 31(2) (1989), 221–239.])
#bib(11,[A. Gaul, M. H. Gutknecht, J. Liesen and R. Nabben. #link("https://doi.org/10.1137/110820713")[A framework for deflated and augmented Krylov subspace methods]. _SIAM Journal on Matrix Analysis and Applications_ 34(2) (2013), 495–518.])
#bib(12,[H. Flanders. #link("https://www.jstor.org/stable/2031700")[Elementary divisors of $A B$ and $B A$]. _Proceedings of the American Mathematical Society_ 2(6) (1951), 871–874.])
#bib(13,[P. C. Hansen, K. Hayami and K. Morikuni. #link("https://doi.org/10.1016/j.cam.2022.114352")[GMRES methods for tomographic reconstruction with an unmatched back projector]. _Journal of Computational and Applied Mathematics_ (2022), 114352.])
#bib(14,[A. K. Carr, E. de Sturler and M. Embree. #link("https://arxiv.org/abs/2210.12053")[Analysis of GMRES for low-rank and small-norm perturbations of the identity matrix]. arXiv 2210.12053 (2022).])
