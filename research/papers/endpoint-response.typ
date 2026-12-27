#import "style.typ": *
#show: paper.with(
  id:"WP 05",
  title:"Two endpoint evaluations for minimax recovery of a power sum",
  short:"Compensated readings at a fixed error tolerance",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
When an instrument reports a pressure, the true value may lie anywhere in a small interval. Can we use both ends of that interval to improve the estimate of a missing power sum? We prove that two polynomial evaluations per report suffice for an exact worst-case optimum with exact lower sums, even when the competing response may use the entire vector of raw readings nonlinearly. The correction from lower sums is fixed and linear. A root count explains why the two evaluations work even when the polynomial has a turning point inside the interval. We give the sharp range of tolerances, exact rational code and a six-component energy application. A cubic example doubles the admissible dyadic error relative to direct evaluation.
]
#mini[Keywords #h(5pt) Optimal recovery · Finite differences · Interlacing · Bounded observation errors · Lean]
#v(3pt)
= 1#h(.65em)A report specifies an interval

Let $u,v in [0,1]$ be a true entry and its report, with $abs(u-v)<=d$. The feasible interval is $I_v=[a,b]$, where $a=max(0,v-d)$ and $b=min(1,v+d)$. To estimate a monic polynomial $P(u)$, one could use $P(v)$. Another option is to choose $P$ for width $2d$ and return
$ F(v) = (P(a)+P(b))/2. $
If $P$ turns inside the interval then $P(a)$ and $P(b)$ can miss the largest or smallest feasible value. Despite this, for a suitable polynomial the rule achieves the best possible uniform accuracy.

== 1.1#h(.45em)Why choose the polynomial?

Suppose the target is $sum_j u_j^N$ and we already know the lower power sums. We can add any polynomial $Q$ of degree below $N$ to $u^N$ because we can subtract $sum_j Q(u_j)$ exactly. The choice of $P(u)=u^N+Q(u)$ changes the sensitivity to errors in the reports while preserving the quantity being estimated. This is the design freedom we optimize.

#lead([Main result.])[
Fix $N=n+1>=2$. For $0<2d<=h_n$ the least uniform error over monic $P$ of degree $N$ and arbitrary real responses $F(v)$ is
$ C_n (d)=frac(2 N d(1 - 2d)^n,4^n). $
This is attained by the displayed endpoint rule. The threshold $h_n$ is explicit in Section 2. For $h_n<2d<1$, every admissible rule incurs a strictly larger worst error.
]

#let error-plot = {
  let x(t) = 23pt + 261pt*t
  let y(u) = 108pt - 82pt*u
  let d = 1/16
  let err(v,centered) = {
    let h = if centered {2*d} else {d}
    let c = (3+6*h - 5*h*h)/8
    let f(t) = t*t*t - 1.5*t*t + c*t
    let a = calc.max(0,v - d)
    let b = calc.min(1,v + d)
    let s = calc.sqrt(.25 - c/3)
    let r = if centered {(f(a)+f(b))/2} else {f(v)}
    let e = calc.max(calc.abs(f(a) - r),calc.abs(f(b) - r))
    for t in (.5 - s,.5 + s) {
      if a<=t and t<=b {e=calc.max(e,calc.abs(f(t) - r))}
    }
    e/(147/8192)
  }
  set text(size:9pt)
  box(width:100%,height:132pt)[
    #for z in (0,.5,1) {
      place(top+left,dx:2pt,dy:y(z)-3pt,text(fill:grey,str(z)))
      place(top+left,line(start:(23pt,y(z)),end:(284pt,y(z)),stroke:.4pt+rule))
    }
    #for t in (0,.25,.5,.75,1) {
      place(top+left,dx:x(t)-5pt,dy:115pt,text(fill:grey,str(t)))
    }
    #for (flag,col) in ((false,rust),(true,teal)) {
      let pts = range(1,321).map(i=>curve.line((x(i/320),y(err(i/320,flag)))))
      place(top+left,curve(curve.move((x(0),y(err(0,flag)))),..pts,stroke:1.35pt+col))
    }
    #place(top+left,dx:300pt,dy:12pt,box(width:149pt)[
      #set par(justify:false,leading:4.5pt,spacing:6pt)
      #head[Worst error given $v$]\
      In units of $C_2 (1/16)$. Horizontal axis $v$.

      #text(fill:rust,weight:"bold")[Direct evaluation]\
      Peak $225/196$.

      #text(fill:teal,weight:"bold")[Endpoint average]\
      Peak $1$.
    ])
  ]
}
#error-plot
#caption([Figure 1.])[Both cubic designs use the same tolerance $d=1/16$. Each curve uses its own optimal polynomial. At a given report, the maximum over the feasible interval occurs at an endpoint or a stationary point. The improvement is in the global peak.]

#linebreak-section(2, [From a response to a finite increment])

For $d>=0$ and fixed $P$, define the uniform error and the first modulus on $[0,1]$ by
$ e_d (P,F)=sup_(v in [0,1], u in I_v) abs(P(u)-F(v)), $
$ omega_h (P)=max_(0<=x<=y<=1, y - x<=h) abs(P(y)-P(x)). $
The response $F$ can be any function on the reports. We allow an infinite supremum and phrase each Lean result as a quantified bound.

#lead([Lemma 1. Feasible diameter.])[
For every real polynomial $P$,
$ min_F e_d (P,F) = frac(omega_(2d) (P),2). $
]

#proof[
If $0<=x<=y<=1$ and $y-x<=2d$, the two inputs can produce the same report $(x+y)/2$. The two errors at that report cannot both be smaller than $abs(P(y)-P(x))/2$. Conversely, use for each report the midpoint of the minimum and maximum of $P$ on $I_v$. These exist by continuity and their difference is at most $omega_(2d) (P)$.
]

This is the scalar form of the conditional center principle [1]. Computing the range of a nonmonotone polynomial may require solving a polynomial equation even for rational input. Section 3 gives conditions under which the two endpoint values suffice for the *global* bound.

== 2.1#h(.45em)The width theorem from Working Paper 03

We use the following results from KASUMI Working Paper 03 [2, Sections 2–5]. For $0<h<1$, write
$ A_n (h)=frac(2 N h(1-h)^n,4^n), quad r=h/(1-h), quad N=n+1. $
For the Chebyshev polynomial $T_n$ of the first kind, the polynomial $G_r$ is uniquely determined by
$ G_r (0)=0, quad G_r (z+1)-G_r (z)=T_n (1-2r z). $
Set $chi_n (r)=G'_r (1)$ and let $rho_n$ be the first positive zero of $chi_n$. Put
$ h_n=rho_n/(1+rho_n), quad P_h (u)=(-1)^n A_n (h)G_r (u/h). $

Every monic $P$ of degree $N$ satisfies $omega_h (P)>=A_n (h)$. Indeed, $P(x+h)-P(x)$ has degree $n$ and leading coefficient $N h$ on $[0,1-h]$, so the classical minimax property [3] applies. Equality for the full modulus holds exactly when $h<=h_n$ and $P=P_h+c$ for a constant $c$. The threshold is $h_1=1/2$ and $1/(n^2+1)<h_n<4/(3 n^2+4)$ for $n>=2$.

A second fact is essential. If $h<=h_n$, then $G'_r$ has $n$ distinct real zeros in $[1,1/h-1]$, with consecutive zeros separated by at least one. In these rescaled coordinates, $G_r$ changes by at most one over every step of length at most one in $[0,1/h]$.

== 2.2#h(.45em)An exact width test

The width theorem gives a rational test. For $0<h<1$, form $r=h/(1-h)$. Accept $h$ precisely when
$ r<=1, quad n^2 r<=4/3, quad chi_n (r)>=0. $
If $n^2 r<=1$ the derivative test is automatic. The two restrictions on $r$ matter. For example, $chi_2 (r)=1-4r+4r^2/3$ is positive at $r=9$, but $h=9/10$ is too wide. The test makes equality at the first zero a valid case and excludes later sign changes.

Lemma 1 and the imported bound give $e_d (P,F)>=C_n (d)$ for every monic $P$ when $0<2d<1$. Equality requires the doubled width to pass this test. The remaining issue is how to attain the bound using only the two ends of $I_v$.

#linebreak-section(3, [Why the two endpoint values suffice])
#set par(leading:6.65pt)

#lead([Theorem 1. Endpoint inequality.])[
Let $p$ be a real polynomial of degree $n+1>=2$ such that $p'$ has $n$ distinct zeros $c_i$ in $[1,B-1]$ separated by at least one. Suppose $abs(p(y)-p(x))<=1$ whenever $0<=x<=y<=B$ and $y-x<=1$. For every $0<=a<=x<=b<=B$ with $b-a<=1$,
$ abs(2p(x)-p(a)-p(b))<=1. $
]

#proof[
We prove the upper inequality. Apply it also to $-p$ for the lower one. Suppose $2p(x)-p(a)-p(b)>1$. The point $x$ lies strictly between $a$ and $b$ by the increment hypothesis. By continuity we can shorten the interval slightly from the right, keeping the strict inequality and $x$ in the interior. Renaming the right endpoint $b$, put $w=b-a$, so $0<w<1$.

*The sum of two translates.* Write $q=p'$ and define
$ W(t)=p(t)+p(t+w), quad W'(t)=q(t)+q(t+w). $
For each zero $c_i$ of $q$, the values of $W'$ at $c_i-w$ and $c_i$ are respectively $q(c_i-w)$ and $q(c_i+w)$. They have opposite signs since $c_i$ is the only zero of $q$ between them and is simple. Thus $W'$ has at least one zero in each open interval $(c_i-w,c_i)$. These intervals are disjoint. The degree of $W'$ is $n$, so there is exactly one zero in each.

*The interval carrying a violation.* Let $c$ maximize $p$ on $[a,b]$. We have
$ W(a)<2p(c)-1. $
Either endpoint, if maximal, would contradict the unit bound on increments. Hence $a<c<b$, $p(c)>p(a)$ and $q(c)=0$. In particular $c-w<a<c$ and both $c-w$ and $c+w$ belong to $[0,B]$. The same bound now gives
$ W(c-w)>=2p(c)-1, quad W(c)>=2p(c)-1. $

*Two forbidden zeros.* The mean value theorem on $[a,c]$ gives a point where $q$ is positive. Since $q$ has no zero on $[c-w,c)$, we get $W'(c-w)=q(c-w)>0$. Yet $W(a)$ lies strictly below both $W(c-w)$ and $W(c)$. The mean value theorem applied to $W$ gives points $s,t$ with
$ c-w<s<a<t<c, quad W'(s)<0<W'(t). $
Continuity forces two distinct zeros of $W'$ in $(c-w,c)$, contradicting the count above.
]

== 3.1#h(.45em)The role of strict interlacing

The argument uses strict interlacing for a translate shorter than the root spacing [4, 5]. It allows equality both in the spacing assumption and in the final window length. The preliminary shortening avoids a count with coincident zeros. Clearance from the domain edges ensures that both comparison windows lie in the interval where the increment bound applies.

#let roots = {
  let x(t) = 81pt+111pt*t
  let w = 3/4
  let axis = ((16pt,ink,[$q(t)$],(1,2,3)),(46pt,rust,[$q(t+w)$],(1-w,2-w,3-w)),
    (76pt,teal,[$W'(t)$],((13-calc.sqrt(37))/8,13/8,(13+calc.sqrt(37))/8)))
  set text(size:9pt)
  box(width:100%,height:113pt)[
    #for i in (1,2,3) {
      place(top+left,dx:x(i - w),dy:4pt,rect(width:111pt*w,height:84pt,fill:tint))
    }
    #for (y,col,name,rs) in axis {
      place(top+left,dx:4pt,dy:y - 4pt, text(fill:col,name))
      place(top+left,line(start:(81pt,y),end:(442pt,y),stroke:.6pt+rule))
      for t in rs {
        place(top+left,dx:x(t)-3.2pt,dy:y - 3.2pt,circle(radius:3.2pt,fill:col))
      }
    }
    #for t in (0,.25,1,1.25,2,2.25,3) {
      place(top+left,dx:x(t)-6pt,dy:94pt,text(fill:grey,str(t)))
    }
  ]
}
#v(5pt)
#roots
#caption([Figure 2.])[Take $q(t)=(t-2)^3-(t-2)$ and $w=3/4$. The zeros of $W'$ are $13/8$ and $(13 plus.minus sqrt(37))/8$. Each shaded gap contains exactly one. The vertical alignment identifies the endpoints of the three gaps.]

#linebreak-section(4, [The scalar optimum and its limits])
#set par(leading:6.7pt)

For each tolerance $d$ with $0<2d<1$, take $h=2d$, $P=P_h$ from Section 2 and write
$ F_d (v)=frac(P_h (max(0,v-d))+P_h (min(1,v+d)),2). $

#lead([Theorem 2. Sharp scalar recovery.])[
The uniform bound $C_n (d)$ is attainable for a monic polynomial of degree $N$ and some response exactly when $h<=h_n$. In that regime $P_h$ and $F_d$ attain it. Every optimal polynomial equals $P_h+c$ for a constant $c$. No uniqueness of the response is required.
]

#proof[
The lower bound and the restriction on $P$ follow from Lemma 1 and Section 2. If $h<=h_n$, take any true entry $u$ in $I_v=[a,b]$. Then
$ 0<=a/h<=u/h<=b/h<=1/h, quad frac(b-a,h)<=1. $
Theorem 1 applies to $p=G_r$ with $B=1/h$. Multiply its inequality by $frac(A_n (h),2)$, using $abs((-1)^n)=1$. This gives
$ abs(P_h (u)-F_d (v))<=frac(A_n (2d),2)=C_n (d). $
The argument even allows $v$ outside $[0,1]$ if $u in [0,1]$ and $abs(u-v)<=d$. At $v=d$ the possible true values $0,h$ differ in polynomial value by exactly $A_n (h)$, since $G_r (1)-G_r (0)=T_n (1)=1$. The displayed bound is attained. Adding $c$ to both $P_h$ and the response leaves every error unchanged.
]

== 4.1#h(.45em)Improvement at the same tolerance

Requiring the direct rule $F(v)=P(v)$ gives the minimum $A_n (d)$ at the *same* sensor error $d$ [2]. A width $2d$ within the explicit regime ensures that $d$ is also within it. Hence
$ frac(C_n (d), A_n (d))=lr((frac(1-2d,1-d)))^n<1. $
The factor one half in Lemma 1 uses the doubled width. It does not describe the improvement over the optimal direct rule.

#tight[
#table(columns:(98pt,1fr,1fr,1fr,1fr,1fr,1fr),align:(left,center,center,center,center,center,center),
[Degree $N$],[2],[3],[4],[5],[9],[17],
[Tolerance $d$],[$1/4$],[$1/10$],[$1/20$],[$1/34$],[$1/130$],[$1/514$],
[Error ratio],[0.66667],[0.79012],[0.85027],[0.88419],[0.93964],[0.96926],
[Reduction],[33.33%],[20.99%],[14.97%],[11.58%],[6.04%],[3.07%],
)
]
#caption([Table 1.])[Here $d=1/(2(n^2+1))$ always passes the doubled-width test. The ratio is $(2n^2/(2n^2+1))^n$, rounded for display. The gain can be small at high degree.]

== 4.2#h(.45em)Local accuracy and a counterexample

Take $P(u)=u^2-u$, $d=1/4$ and $v=1/2$. Both endpoint values are $-3/16$, but the feasible minimum is $-1/4$. The best local return is $-7/32$. The endpoint rule incurs local error $1/16$, twice the local optimum. Its global error is still optimal at $C_1 (1/4)=1/8$. This example separates the uniform guarantee from the conditional center of Section 2.

Widen to $d=1/2$ and keep $v=1/2$. The endpoint response is zero and errs by $1/4$ at $u=1/2$. The constant response $-1/8$ guarantees $1/8$ on the entire domain. This is also optimal for that polynomial by Lemma 1. The endpoint formula alone therefore cannot replace the width test.

#linebreak-section(5, [All raw readings may be used together])

#set par(leading:6.85pt)
Fix an integer $m>=1$, a tolerance $d>=0$, and reports $V=(v_1,dots,v_m)$ of $U=(u_1,dots,u_m)$ in $[0,1]^m$, with $abs(u_j-v_j)<=d$. Write $M_i=sum_(j=1)^m u_j^i$ and $M_0=m$. For $0<=i<=n$ there is a separate lower-sum report $H_i$ with $abs(H_i-M_i)<=E_i$, where $E_i>=0$. All choices in this error box are admissible. For
$ P(u)=u^N+sum_(i=0)^n a_i u^i, quad S(P,E)=sum_(i=0)^n abs(a_i) E_i, $
consider estimates
$ hat(M)_N=R(V)-sum_(i=0)^n a_i H_i. $
The raw response $R$ is arbitrary. The coefficients are fixed before the measurements. Lower observations enter through this fixed linear correction only.

#lead([Theorem 3. Exact vector reduction.])[
For every fixed monic $P$, the least achievable uniform error over all $R$ is
$ frac(m,2) omega_(2d) (P)+S(P,E). $
When $0<2d<=h_n$, the choice $P=P_(2d)$ and $R(V)=sum_j F_d (v_j)$ attains $m C_n (d)+S(P,E)$. With exact lower sums, $m C_n (d)$ is the minimum over both $P$ and $R$. For $h_n<2d<1$ every pair has strictly larger uniform error with exact lower sums.
]

#proof[
For any estimator in this class the signed error is
$ M_N-hat(M)_N=sum_(j=1)^m P(u_j)-R(V)+sum_(i=0)^n a_i (H_i-M_i). $
Summing optimal scalar returns from Lemma 1 and bounding the last term by $S(P,E)$ gives the upper bound. In the stated regime Theorem 2 supplies the explicit endpoint return.

For the lower bound repeat a single true entry $u$ and a single report $v$ at all positions. Write $D(v)=R(v,dots,v)/m$. Choose $H_i-M_i$ as $E_i$ or $-E_i$ to make the last sum equal $S(P,E)$ and reverse all these signs to realize $-S(P,E)$. Both choices keep $V$ fixed. If the guarantee is $A$, then
$ m abs(P(u)-D(v))+S(P,E)<=A $
by taking the larger absolute error. Lemma 1 now gives the opposite inequality. Apply Theorem 2 for the minimization with exact lower sums.
]

An equivalent feasibility test holds at *every* tolerance $d>=0$. With $P$ and $E$ fixed, some $R$ achieves $A$ exactly when all increments of $P$ at separation at most $2d$ have absolute value at most $frac(2(A-S(P,E)),m)$. This form avoids taking a supremum over arbitrary response functions.

== 5.1#h(.45em)What the lower bound assumes

When the count is known set $H_0=m$ and $E_0=0$. If the other reports are means, multiply them and their error bounds by $m$. Correlations or feasibility constraints on $H$ can prevent the two opposed choices above. The upper bound survives any reduction of the error set.

When some $E_i>0$, choosing $P$ also changes $S(P,E)$. Optimization over coefficients is then a different problem. Allowing $R$ itself to condition on $H$ would change the class more radically. For example, if $m=1$ the exact first moment already reveals the true entry and a nonlinear estimator can compute its $N$th power without using a raw report.

#linebreak-section(6, [From a power sum to six energy terms])
#set par(leading:7.25pt)

We apply Theorem 3 to the specific finite-volume shock train of [2, Section 8]. Take $m=N=n+1$ unresolved tiles. Each tile contains opposed fronts in a three-continuum flow with slip, a fluidized solid phase, shifted pressures and adiabatic exponent two. Let $p_j in [ell,H]$ be the effective pressure ratios with $1<ell<H$, and set $u_j=(p_j-ell)/(H-ell)$.

Take nonnegative time steps with sum
$ 0<T<=1/(32(1+(ell+3)/(2(ell-1)))). $
The prescribed exact history includes integrated phase mass, momentum, energy and internal energy, pressure powers through $n$, and separate normal and shear velocities. Its time-zero pressure readings recover $M_0,dots,M_n$ exactly. Only the normalized individual reports carry the error $d$ in the following transfer.

== 6.1#h(.45em)The target

Let $G=sum_j p_j$, $S=sum_j (p_j-1)^2/(p_j+3)$ and let $E,B,F$ denote the model's per-tile internal-energy increments from continuous time on the projected row, backward Euler and its stopped predictor. In this paragraph $E$ is an energy, separate from the uncertainty bounds in Section 5. In the archive's energy convention the six entries are
$ (4T(G-N-S),4T S,16N T,N E-4T(G+3N), N(B-E),N(F-B)). $
These are compression, shock heat, drag heat, spatial error, time error and iteration error. They sum to $N F$. We bound the largest absolute component error. For a prescribed $0<xi<1$ put $b=ell+3$, $s=(H-ell)xi/4$, $(z_0,w_0)=(0,1)$ and
$ z_(i+1)=s z_i+w_i, quad w_(i+1)=s w_i+b z_(i+1), quad
 R_0 (xi)=32 T frac(4 N s^N,b(b+4s)z_N). $

#lead([Theorem 4. Simultaneous guarantee.])[
For $0<2d<=h_n$, if
$ d(1-2d)^n<=frac(xi^N,4N), $
there exists a single estimator using only the prescribed history and the reports, with error at most $R_0 (xi)$ in each of the six terms for every allowed train and reading.
]

#proof[
The one-channel transfer in [2] takes an estimate of the normalized $N$th mean with error at most $2(xi/4)^N$. Its signed sum input uses the scale $(-1)^N (H-ell)^N$. The proof first bounds the corresponding physical measurement, then applies the joint theorem for the six targets. By Theorem 3 our mean error is bounded by $C_n (d)$. Comparing $C_n (d)$ with the stated scalar allowance yields exactly the displayed condition.
]

This criterion is necessary and sufficient for the scalar allowance within Section 5's class when the lower sums are exact. It proves sufficiency for the six entries. A different estimator could exploit the full history and the reports together. The program certifies the target and computes the scalar estimate. The final conditional center of the feasible shock heats in the transfer is an existence result over the reals.

The scalar guarantee is independent of a reference flow. Verifying that the front geometry, the observation history and the instrument error bound hold in a new application remains a separate task.

#linebreak-section(7, [One dyadic level saved in a cubic example])
#set par(leading:7.35pt)

Choose $N=m=3$, $[ell,H]=[2,10]$, one time step $T=1/128$ and $xi=5/6$. The time limit is $1/112$. We have $ell+(H-ell)xi=26/3$, $b=5$, $s=5/3$, $z_3=200/3$ and $R_0 (5/6)=1/280$. The allowed error in the third mean is $2(xi/4)^3=125/6912$.

#lead([A strict separation.])[
At tolerance $d=1/16$, both $d$ and $2d$ pass Section 2's test. The optimal direct rule fails the scalar allowance. The optimal endpoint rule passes it.
$ C_2 (1/16)=147/8192 < 125/6912 < 675/32768=A_2 (1/16). $
]

#tight[
#table(columns:(1fr,79pt,100pt,1.5fr),align:(left,center,center,left),
[Estimator],[Tolerance],[Mean error],[Outcome],
[Direct],[$1/32$],[$2883/262144$],[Passes],
[Direct],[$1/16$],[$675/32768$],[Fails],
[Endpoint average],[$1/16$],[$147/8192$],[Passes],
[Any in Section 5],[$>=1/8$],[$>=27/1024$],[Fails by a lower bound],
)
]
#caption([Table 2.])[All rows use exact lower sums. The first three values are sharp. The last row uses the doubled-width bound $frac(A_2 (1/4),2)$. It applies even though $1/4$ lies above $h_2$.]

Thus the first passing dyadic tolerance as $j$ increases in $d=2^(-j)$ moves from $j=5$ to $j=4$. This is a statement about permitted absolute error. A hardware bit count requires a separate model of quantization, clipping and drift. Theorem 4 certifies the six-component target at $d=1/16$.

== 7.1#h(.45em)An exact readout with a tight surcharge

Use the polynomial for $h=1/8$,
$ P_h (u)=u^3-frac(3,2)u^2+frac(235,512)u. $
Let each true entry be $1/8$ and each report $1/16$. Each feasible interval is $[0,1/8]$, the return is $147/8192$, the exact sums are $M_1=3/8$, $M_2=3/64$, and $M_3=3/512$. With $H_1=M_1$ and $H_2=M_2$ we obtain $hat(M)_3=-393/8192$ and exact error $441/8192$.

Now report $H_1=13/32$ and $H_2=11/256$, with independent bounds $E_1=1/32$ and $E_2=1/256$. The surcharge and the revised error are
$ S=frac(235,512) E_1+frac(3,2) E_2 = 331/16384, quad
 abs(M_3-hat(M)_3)=1213/16384. $
The revised estimate is $-1117/16384$. The raw contribution and surcharge add exactly. Negative estimates are possible. Clipping the result to the feasible range changes the estimator class. The noisy case tests the scalar theorem only, since Theorem 4 assumes exact lower sums.

== 7.2#h(.45em)A mixed triple with clipped intervals

Take true values $(1/16,15/16,1/2)$ and reports $(0,1,7/16)$. The feasible intervals are $[0,1/16]$, $[15/16,1]$ and $[3/8,1/2]$. The exact lower sums are $3/2$ and $145/128$. The output $7917/8192$ differs from the true sum $243/256$ by $141/8192$, below the guaranteed $441/8192$. This case exercises both clipping branches and an interior report in one call.

#linebreak-section(8, [Rational computation and precision selection])
#set par(leading:6.75pt)

== 8.1#h(.45em)Computing the estimate

The executable accepts integer or fractional tokens. In read mode the count $m>=1$ is independent of the polynomial degree. A measurement must supply $m$ normalized reports in $[0,1]$, then $n$ lower sums and $n$ nonnegative error bounds. The zeroth sum is fixed at $m$. The procedure is as follows.

+ Check $0<2d<1$ and run the exact width test of Section 2. On failure produce no estimate.
+ Construct $G_r$ by downward coefficient elimination in the first difference. A term $c_(k+1) z^(k+1)$ contributes $(k+1)c_(k+1)$ to degree $k$, with higher coefficients already known. Set the constant to zero and rescale to obtain $P_(2d)$.
+ Evaluate $P_(2d)$ at both clipped endpoints for every report. Average the two totals, subtract the fixed lower correction and return the result with the bound $m C_n (d)+S(P,E)$.

For rational inputs each operation above is rational. The estimator requires no search for a real root and no evaluation of conditional extrema. Its Lean proof compares a rational output with arbitrary real true values satisfying the measurement bounds. The program cannot check those bounds from the raw record alone.

== 8.2#h(.45em)Which dyadic exponent suffices?

Let $d_j=2^(-j)$ for integers $j>=0$. Given a valid target, find the first $j$ such that $2d_j<=h_n$ and $C_n (d_j)<=2(xi/4)^N$. The rational comparison for a target specified directly in energy units uses the existing channel test, so recovering $xi$ numerically is unnecessary.

#lead([Proposition 5. Precision certificate.])[
The search terminates and every larger exponent passes. For $j>0$, put
$ w=min(2d_j,1/(2N)). $
If $C_n (w)>2(xi/4)^N$, no smaller exponent can meet the scalar allowance in Theorem 3's class with exact lower sums.
]

#proof[
A sufficiently small positive tolerance passes both tests. Within the eligible range the optimal error is nondecreasing in tolerance by inclusion of uncertainty sets. For every coarser dyadic width the admissible pairs include those of width $w$. Since $0<2w<1$, the lower bound from Lemma 1 and Section 2 applies at $w$ even when its width test fails.
]

The witness uses the maximum of $t(1-2t)^n$ over $0<=t<=min(2d_j,1/2)$, as seen by differentiation. The program returns `minimum` when the exclusion succeeds and `restricted` otherwise. The latter verdict certifies the first exponent for the explicit formula. The minimum over all of Section 5's estimators remains unresolved in that case.

== 8.3#h(.45em)Reproduction

After the repository setup, run `python3 verify.py endpoint-response --keep` and start the example with #box[`python3 run.py endpoint-response`]. Enter the following two lines to reproduce the target and the noisy triple.

`fraction 3 2 10 1/128 5/6` \
`read 3 1/16 3 1/16 1/16 1/16 13/32 11/256 1/32 1/256`

The first returns the energy target, exponent, tolerance, mean bound, verdict, witness tolerance and witness lower bound. The second returns the estimated sum, total error, raw contribution and surcharge. Section 7 gives the expected values.

#linebreak-section(9, [Relation to earlier results and formal evidence])
#set par(leading:6.0pt)

For scalar output the conditional center in [1, Section 1] is the midpoint of the feasible extremes. That general observation yields Lemma 1. The model in [1] takes a linear quantity of interest. Our scalar target $P(u)$ can be nonlinear in the unknown input. A global optimum here can differ from the conditional center even for a quadratic.

The minimax and spacing results in [2] use direct evaluation. We use them, including the exact cutoff, at width $2d$. The classical minimax theorem [3] supplies the fixed-step lower bound. Interlacing for translated real-rooted polynomials is classical [4, Lemma 7] and appears in [5, Lemma 9 and proof of Theorem 2]. We give a direct sign count to locate each zero of the sum of translates. The proposed contribution for review is Theorem 1's endpoint inequality and its use in an explicit global optimum for Theorem 3. Searches on polynomial moduli, interlacing, endpoint means and optimal recovery have not established priority.

== 9.1#h(.45em)Claim map and limits

The common prefix for modules in this table is `FiniteWidthResponse`. The namespace is `Kasumi.Buried.Moment.Higher.FiniteWidth`. The accompanying records list the full names.

#tight[
#table(columns:(110pt,121pt,1fr),align:(left,left,left),
[Claim],[Module suffix],[Lean entry points],
[Feasible diameter],[`Scalar`, `Center`],[`halves`, `response_iff`],
[Translate zeros],[`Mesh`, `Roots`],[`pair_root`, `no_double`],
[Theorem 1],[`Crest`, `Peak`, `Window`],[`crest_control`, `endpoint_control`],
[Theorem 2],[`Scalar`, `Center`],[`response_formula`, `response_family`],
[Theorem 3],[`Diagonal`, `Minimax`],[`responds_iff`, `centered_cutoff`],
[Theorem 4],[`Joint`],[`centered_reference_free`],
[Arithmetic],[`Digital`],[`centered_cast`, `centered_digital`],
[Proposition 5],[`Precision`, `Witness`],[`centered_exponent`, `centered_global`],
[Cubic case],[`Example`],[`centered_sample_step`, `centered_sample_six`],
)
]

The Lean 4.19.0 checks use pinned mathlib, trust level zero, errors on warnings, axiom inspection and kernel replay. Independent exact tests reconstruct the polynomial by Newton interpolation at integer arguments. They matched 717 program replies, checked 13,294 feasible inputs and attained the full bound with nonzero lower-sum errors in 76 cases. They also checked 7,440 rational triples for five other polynomials with separated derivative zeros. Prose, figures, tables, parsing, runtime and instrument calibration are outside the formal guarantee. The physical result assumes the stated shock train and time window. General front interactions, elastic solids and local temperature errors remain open.

An AI coding assistant contributed to the proof, implementation and manuscript. This working paper has not been peer reviewed.

== References

#tight[
#ref(1)[M. Ettehad and S. Foucart (2020). Instances of computational optimal recovery. Dealing with observation errors. #link("https://arxiv.org/pdf/2004.00192")[arXiv:2004.00192], Section 1.]
#ref(2)[KASUMI Working Paper 03 (2026). #emph[A sharp width threshold for the modulus of monic polynomials.] Companion manuscript and proof archive in this collection.]
#ref(3)[NIST Digital Library of Mathematical Functions. #link("https://dlmf.nist.gov/18.38#i")[§18.38(i)]. Minimax property of Chebyshev polynomials.]
#ref(4)[O. Katkova, B. Shapiro and A. Vishnyakova (2011). Multiplier sequences and logarithmic mesh. #emph[C. R. Acad. Sci. Paris, Ser. I] 349, 35–38. #link("https://www.numdam.org/item/CRMATH_2011__349_1-2_35_0.pdf")[Lemma 7, p. 37].]
#ref(5)[P. Brändén, I. Krasikov and B. Shapiro (2013). Elements of Pólya-Schur theory in finite difference setting. #link("https://arxiv.org/pdf/1204.2963")[arXiv:1204.2963v2], Lemma 9 and Theorem 2.]
]
