#import "style.typ": *
#show: paper.with(
  id:"WP 03",
  title:"A sharp width threshold for the modulus of monic polynomials",
  short:"Finite increments and compensated pressure readings",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
How small can the largest change of a monic polynomial be when its argument moves by at most a given distance? Fixing the distance gives a classical Chebyshev bound, but a shorter move can cost more. We find the exact interval of widths on which the fixed-distance answer solves the full problem, for every degree. Its endpoint is a rational transform of the first positive zero of an explicit polynomial. The proof uses one-sided signs at extremal pairs, then counts roots of three related derivatives. It yields an exact rational decision procedure and a sharp scalar error bound for recovering a missing power sum. In a model of unresolved shocks this gives a sufficient accuracy for six energy terms, with no reference flow as input.
]
#mini[Keywords #h(5pt) First modulus of continuity · Chebyshev polynomials · Finite differences · Lean]
#v(3pt)
= 1#h(.65em)Can a shorter step be worse?

Let $N=n+1>=2$ and $0<d<1$. Among real monic polynomials $P$ of degree $N$, consider minimizing
$ omega_d (P)=max {abs(P(y)-P(x)) : 0<=x<=y<=1, y-x<=d}. $
The domain of the maximum includes every pair of possible readings in a normalized pressure interval with absolute error at most $d$. A calibration based solely on the two ends of each full step can fail even in degree three.

#lead([Main result.])[
Put $A_n (d)=frac(2(n+1)d(1 - d)^n,4^n)$. Every candidate costs at least $A_n (d)$. There is a degree-dependent $d_n$ such that equality is possible exactly for $d<=d_n$. In that range the minimizer is unique up to a constant. We find $d_1=1/2$ and, for $n>=2$,
$ 1/(n^2+1)<d_n<4/(3 n^2+4). $
A test using rational arithmetic decides the exact boundary, including equality, for rational $d$.
]

#let cubic-plot = {
  let x(t) = 24pt + t*253pt
  let y(u) = 112pt - u*88pt
  let value(t,d) = {
    let a = (3+6*d - 5*d*d)/8
    let z = d*t
    (z*z*z - 1.5*z*z + a*z)/(.375*d*(1 - d)*(1 - d))
  }
  set text(size:9pt)
  box(width:100%,height:131pt)[
    #for a in (0,.5,1,1.2) {
      place(top+left,dx:1pt,dy:y(a)-3pt,text(fill:grey,str(a)))
      place(top+left,line(start:(24pt,y(a)),end:(277pt,y(a)),stroke:.44pt+rule))
    }
    #for t in (0,.25,.5,.75,1) {
      place(top+left,dx:x(t)-5pt,dy:118pt,text(fill:grey,str(t)))
    }
    #for (d,color) in ((1/6,teal),(1/3,rust)) {
      let pts=range(1,121).map(i=>curve.line((x(i/120),y(value(i/120,d)))))
      place(top+left,curve(curve.move((x(0),y(0))),..pts,stroke:1.4pt+color))
    }
    #place(top+left,dx:x(.75)-2.4pt,dy:y(value(.75,1/3))-2.4pt,circle(radius:2.4pt,fill:rust))
    #place(top+left,dx:295pt,dy:8pt,box(width:153pt)[
      #set par(justify:false,leading:4pt,spacing:5pt)
      #head[First interval of the cubic]\
      Horizontal axis $t$ \
      Vertical axis $frac(P_d (d t), A_2 (d))$

      #text(fill:teal,weight:"bold")[$d=1/6$]#h(.6em)Full step is worst.

      #text(fill:rust,weight:"bold")[$d=1/3$]#h(.6em)At $t=3/4$ the ratio is $35/32$. At $t=1$ it is $1$ for both curves.
    ])
  ]
}
#v(5pt)
#cubic-plot
#caption([Figure 1.])[Each polynomial minimizes the maximum over steps of exactly its own width. The point above the unit line rules out one of them for the full bound. Section 6 gives the formulas.]

== 1.1#h(.45em)A reason to optimize the width

Suppose that the first $n$ power sums are already known, but a new sensor reads each entry with an error of at most $d$. Subtracting the known lower terms of a monic polynomial evaluated at those readings estimates the next power sum. Every such polynomial is exact at zero error. The choice of lower terms controls its sensitivity. Section 7 shows that the worst error is precisely the number of readings times $omega_d (P)$. Section 8 transfers this result to pressure measurements. No claim of priority is made.


#linebreak-section(2, [The only possible equality case])

Fix $n>=1$. Write $T_n (cos theta)=cos(n theta)$ and $sigma_i=(-1)^i$. With $r=d/(1-d)$, let $G_r$ be the unique polynomial with
$ G_r (0)=0, quad Delta G_r (z):=G_r (z+1)-G_r (z)=F_r (z):=T_n (1-2r z). $
Existence follows by descending elimination. For $j>=1$, $Delta z^j$ has degree $j-1$ and leading coefficient $j$. The map $Delta$ therefore takes polynomials of degree at most $n+1$ vanishing at zero bijectively to polynomials of degree at most $n$. In particular $G_r$ has degree $n+1$ for $r>0$. Define
$ q_r=G'_r, quad chi_n (r)=q_r (1), quad P_d (x)=sigma_n A_n (d) G_r (x/d). $
Primes on polynomials in $z$ mean differentiation in $z$. The function $chi_n$ is a polynomial in $r$ since $Delta^(-1)$ on the anchored space is linear with constant coefficients. We retain $n$ in $chi_n$ and $A_n$ even when suppressing it in $G_r$ and $P_d$.

#lead([Theorem 1.])[
Let $rho_n$ be the first positive zero of $chi_n$. It exists. For all $0<d<1$, the inequality $omega_d (P)<= A_n (d)$ holds for a monic polynomial of degree $n+1$ exactly when
$ d<=d_n:=rho_n/(1+rho_n) quad "and" quad P=P_d+C $
for some real constant $C$. Then $omega_d (P)=A_n (d)$. Above that width every monic polynomial of this degree costs strictly more.
]

== 2.1#h(.45em)Alternation at a fixed distance

The leading coefficient of $F_r$ is $sigma_n 4^n r^n/2$ by the Chebyshev recurrence. Dividing by $n+1$ gives that of $G_r$. Substitution shows that $P_d$ is monic. On $0<=z<=1/r$ its full step, divided by $sigma_n A_n (d)$, is $F_r (z)$ and has maximum absolute value one. Put
$ b_i=(1-cos(i pi/n))/2, quad t_i=b_i/r quad (0<=i<=n). $
Then $F_r (t_i)=sigma_i$. For a competitor set $Q(z)=frac(sigma_n P(d z),A_n (d))$. Suppose every full step costs at most $A_n (d)$. The leading terms of $Q$ and $G_r$ agree. The residual $R=F_r-Delta Q$ has degree at most $n-1$. Also $sigma_i R(t_i)>=0$. In the Lagrange interpolation formula the coefficient of degree $n$ satisfies
$ 0=sum_(i=0)^n R(t_i)/(product_(j!=i)(t_i-t_j)). $
The denominators have signs $sigma_n sigma_i$, so each summand vanishes. This forces $R=0$ and $Q-G_r$ constant. The first full step of $P_d$ costs exactly $A_n (d)$. This proves the lower bound and rigidity even for overlapping steps.

The remaining issue is whether $G_r$ has increments of absolute size at most one on all subintervals of length at most one in $[0,S]$, where $S=1+1/r$. Call this property feasibility. The next three sections settle it.

== 2.2#h(.45em)A minimum exists beyond the threshold

There is no issue of a strict inequality being lost at an unattained infimum. Subtract the value at zero. On this finite-dimensional space of anchored polynomials of degree at most $N$, the modulus at any fixed positive width is a norm. A function of modulus zero is constant by chaining finite steps. The monic slice is closed and a nonempty sublevel set is compact by equivalence of norms. This elementary existence observation is separate from the formal statement, which compares each competitor and gives the actual minimizer throughout the first regime. The value of the minimum at larger widths is left open here.


#linebreak-section(3, [What the saturated intervals force])

#set par(leading:7.2pt)
In this section write $G=G_r$, $F=F_r$, $q=q_r$ and $I_i=[t_i,t_i+1]$. The endpoints $0,S$ of the domain are included. Two identities will be useful. First, $F(1/r-z)=sigma_n F(z)$. Applying $Delta$ to $-sigma_n G(S-z)$ and using uniqueness modulo constants gives
$ q(S-z)=sigma_n q(z). $
Second, $q(t_i+1)=q(t_i)$ for $0<i<n$, by differentiating $Delta G=F$ at an interior extremum of $F$.

#lead([Lemma 1.])[
Feasibility requires $r<=b_1$ and $chi_n (r)>=0$. The first inequality is equivalent to pairwise disjoint interiors of the $I_i$.
]

#proof[
For every $i$ the function $u |-> sigma_i (G(t_i+u)-G(t_i))$ takes value one at $u=1$ and is at most one to its left. Its derivative at one is nonnegative. Therefore
$ sigma_i q(t_i+1)>=0 quad (0<=i<=n). $
Index zero gives $chi_n (r)>=0$. At index one we obtain $q(t_1)<=0$ by the second identity if $n>=2$, and by reflection from $q(1)>=0$ if $n=1$. Yet $q(x)>0$ for every $x<1$. Indeed, in Lagrange interpolation at $t_i+1$ all basis polynomials have sign $sigma_i$ at such $x$. The summands are nonnegative and at least one is positive since $q$ has degree $n$. Hence $t_1>=1$.

For $0<=i<n$, $b_(i+1)-b_i=sin((2i+1)pi/(2n))sin(pi/(2n))$. Its minimum is $b_1=sin^2 (pi/(2n))$. Dividing by $r$ proves the equivalence.
]

== 3.1#h(.45em)Why the boundary is crossed only once

#lead([Lemma 2.])[
On $0<r<=b_1$, $chi'_n (r)<0$.
]

#proof[
Use the polynomial $H(z)=r partial_r G_r (z)$. The parameter derivative commutes with the fixed unit difference, giving
$ Delta H(z)=z F'(z), quad H'(1)=r chi'_n (r). $
The right side of the first identity vanishes at $t_0,dots,t_(n-1)$. Rolle's theorem gives a root of $H'$ inside each of the first $n$ unit intervals. Their interiors are disjoint and $H'$ has degree $n$, so this accounts for all of them. Its leading coefficient has sign $sigma_n$ because the leading term of $G_r$ is proportional to $sigma_n r^n$. Exactly one root lies to the left of $1$ and the remaining $n-1$ to its right. The sign at $1$ is $sigma_n (-1)^(n-1)=-1$.
]

This argument controls the sign only up to $b_1$. The restriction matters because $chi_n$ can return to positive values outside that interval. The rational test in Section 6 excludes such spurious returns.

#let root-strip = {
  let x(t) = 43pt + 44pt*t
  set text(size:9pt)
  box(width:100%,height:111pt)[
    #for (i,u) in (0,2,6,8).enumerate() {
      place(top+left,dx:x(u),dy:16pt,rect(width:44pt,height:72pt,fill:tint))
      place(top+left,dx:x(u)+17pt,dy:3pt,head[$I_#i$])
      place(top+left,line(start:(x(u),16pt),end:(x(u+1),16pt),stroke:1pt+teal))
    }
    #for i in range(10) {
      place(top+left,dx:x(i)-2pt,dy:95pt,text(fill:grey,str(i)))
    }
    #for (name,row,roots,color) in (
       ([$H'$],31,(.445313,2.520105,6.534582),rust),
       ([$q'$],56,(4.5 - 3.5/calc.sqrt(3),4.5 + 3.5/calc.sqrt(3)),grey),
       ([$q$],81,(1,4.5,8),teal)) {
      place(top+left,dx:8pt,dy:row*1pt - 3pt,text(fill:color,name))
      place(top+left,line(start:(43pt,row*1pt),end:(439pt,row*1pt),stroke:.6pt+rule))
      for t in roots {
        place(top+left,dx:x(t) - 3.1pt,dy:row*1pt - 3.1pt,circle(radius:3.1pt,fill:color))
      }
    }
  ]
}
#v(7pt)
#root-strip
#caption([Figure 2.])[Root locations at $n=3$, $r=0.125$. Shaded intervals have length one. Top markers approximate the roots of $32 H'(z)=44-123z+57z^2-6z^3$. The lower two rows anticipate Sections 4 and 5. The outer roots of $q$ just touch the first and last unit intervals.]


#linebreak-section(4, [Locating the first positive zero])

Write $k=n^2 r$. When $0<r<=b_1$ we have $k<=pi^2/4<=4$. For $n>=2$, $n^2 b_1>=2$ since $(sin x)/x$ decreases on $(0,pi]$ and $pi/(2n)<=pi/4$. In particular the interval $1<=k<=4/3$ lies strictly inside this range when $n>=2$.

#lead([Lemma 3.])[
For $0<r<=b_1$,
$ 1-k<=chi_n (r)<=1-k+n^2 (n^2-1)r^2/6. $
The first inequality is strict if $n>=2$.
]

#proof[
The $n-1$ interior equalities $q(t_i+1)=q(t_i)$ place a root $s_i$ of $q'$ in each $(t_i,t_i+1)$ for $1<=i<n$. There are no others since $q'$ has degree $n-1$. The leading coefficient of $q$ has sign $sigma_n$. Consequently, on $z<=t_1$,
$ q'(z)=-c product_(i=1)^(n-1)(s_i-z), quad c>0. $
Thus $q$ is strictly decreasing and convex there, strictly convex for $n>=2$. In particular this holds on $[0,1]$. The Chebyshev recurrence gives $T'_n (1)=n^2$ and $T''_n (1)=n^2 (n^2-1)/3$ by induction. Evaluating the step identity and its first two derivatives at zero yields
$ integral_0^1 q(z) dif z=1, quad q(1)-q(0)=-2k, $
$ q'(1)-q'(0)=4n^2 (n^2-1)r^2/3. $
The graph lies below its secant and above both endpoint tangents. Integrate the left tangent on the left half and the right tangent on the right half. With $M=(q(0)+q(1))/2$, this gives
$ M-(q'(1)-q'(0))/8<=1<=M. $
Strict convexity gives strictness on the right. Substitute $M=chi_n (r)+k$.
]

== 4.1#h(.45em)The critical ratio

On $4/3<=k<=4$, the upper bound is at most $1-k+k^2/6<0$. Indeed this quadratic is convex and negative at both endpoints. Thus feasibility implies $k<4/3$. If $n>=2$, at $k=1$ Lemma 3 gives strict positivity. Lemma 2 and continuity give precisely one zero $rho_n$ in $0<r<=b_1$, with
$ 1<n^2 rho_n<4/3. $
For $n=1$, $G_r (z)=z-r(z^2-z)$, so $chi_1 (r)=1-r$ and $rho_1=1=b_1$. In all degrees $rho_n$ is the first positive zero. The transformation $d=r/(1+r)$ is increasing, which gives the bounds on page 1. We have shown necessity. We next show that no interior pair gives an earlier obstruction.

== 4.2#h(.45em)A check on the signs

For $n=2$ and $r=1/4$ the field is $q(z)=25/12-5z/2+z^2/2$. Its integral over the first unit interval is $1$ while the average of its endpoint values is $13/12$. The two tangents integrate to $13/12-1/8=23/24$. Consequently the lemma enforces $0<chi_2 (1/4)<=1/8$, consistent with its exact value $1/12$.

The proof only needs quadratic antiderivatives and the mean value theorem. The formal version subtracts each affine comparison from $q$, applies the mean value theorem to a polynomial primitive on the appropriate subinterval, and then adds the inequalities.


#linebreak-section(5, [Why shorter steps are safe])

Assume $0<r<=rho_n$. The unit intervals $I_i$ have disjoint interiors, $q(1)>=0$, and $n^2 r<4/3$. We locate the zeros of $q$ relative to these intervals.

#lead([Lemma 4.])[
There is exactly one root of $q$ in each closed gap $[t_i+1,t_(i+1)]$ for $0<=i<n$, and no other root. Including $0$ and $S$, the resulting ordered points have successive distances at least one.
]

#proof[
For $n=1$, $q(1)>=0$ and $q(1/r)<=0$ by reflection, and $q$ is linear. For $n>=2$ let $a=pi/(4n)$ and
$ h_i=(1-cos((i+1/2)pi/n))/2, quad u_i=h_i/r quad (0<=i<n). $
Then $F(u_i)=0$, so Rolle's theorem puts a zero of $q$ in $(u_i,u_i+1)$. The two distances to neighboring extrema before division by $r$ are
$ h_i-b_i=sin((4i+1)a)sin a, quad b_(i+1)-h_i=sin((4i+3)a)sin a. $
Except for $h_0-b_0$ and $b_n-h_(n-1)$ each is at least $sin(3a)sin a$. By the monotonicity of $(sin x)/x$ applied at $pi/8$ and $3pi/8$,
$ n^2 sin(3a)sin a>=4sin(3pi/8)sin(pi/8)=sqrt(2)>4/3. $
These distances therefore exceed $r$. For $1<=i<n-1$ we get $t_i+1<u_i$ and $u_i+1<t_(i+1)$, placing the entire open interval in the required gap.

For $i=0$ the root lies strictly before $t_1$ since $u_0+1<t_1$. It cannot be before $1$ since $q$ is strictly decreasing up to $t_1$ and $q(1)>=0$. Reflection supplies the root of the final gap. The gaps are separated by the unit intervals and $q$ has degree $n$, proving both assertions.
]

== 5.1#h(.45em)A compact extremum argument

#proof[
To finish Theorem 1, maximize $abs(G(y)-G(x))$ for $0<=x<=y<=S$ and $y-x<=1$. This set is compact. If the maximum exceeded one, the pair would satisfy $0<y-x<1$, since full steps are bounded by the Chebyshev norm. Fix the sign of the nonzero difference. Varying either endpoint slightly shows that each endpoint strictly inside $(0,S)$ is stationary. Thus the endpoints are distinct members of the list in Lemma 4, contradicting their distance.

This also covers $r=rho_n$, where the derivative at the end of the first step vanishes. Allowing the roots in Lemma 4 to lie on the boundary is essential.
]

The Lean argument implements the same extremum test with two successive one-variable optimizations. For a positive violation it first minimizes the value at the left endpoint, holding the right fixed, then maximizes the right value with the new left endpoint fixed. A negative violation is treated by negation.

== 5.2#h(.45em)Relation to a slope bound

Minimizing a global Lipschitz constant instead gives $L_n=2(n+1)/4^n$. Indeed $P'/(n+1)$ is monic of degree $n$, and the Chebyshev norm on $[0,1]$ is $2/4^n$ after monic normalization. Integrating the scaled Chebyshev polynomial attains this derivative bound. Thus $L_n d$ is the sharp certificate obtainable in this way.

The finite-width calculation yields $A_n (d)=L_n d(1-d)^n$ when $d<=d_n$. The relative gain vanishes at fixed $n$ as $d$ tends to zero. For positive widths the gain is strict, though it need not change a discrete bit count. Section 9 gives a case in which it does. Comparing these two bounds does not assert that the polynomial minimizing the global Lipschitz constant actually incurs error $L_n d$.


#linebreak-section(6, [An exact test with rational operations])

For rational $d$, Section 4 and Theorem 1 give a decision without computing any trigonometric numbers. Put $r=d/(1-d)$ and $k=n^2 r$.

#lead([Algorithm 1.])[
Reject inputs outside $n>=1$ and $0<d<1$. If $r>1$ or $k>4/3$, the fixed-step formula is unattainable. If $k<=1$, accept. Otherwise accept exactly when $chi_n (r)>=0$.
]

The guard follows from Lemmas 1 and 3. Conversely, for $n>=2$ the guard implies $r<b_1$, where Lemma 2 applies. For $n=1$ the condition $r<=1$ suffices. The cheap test alone certifies $d<=1/(n^2+1)$, which includes $d<=1/(2n^2)$.

== 6.1#h(.45em)Constructing the polynomial

Compute $F_r$ by the Chebyshev recurrence with argument $1-2r z$. Let $f_j$ be its coefficient of $z^j$, and let $g_j$ be that of $G_r$. Since the coefficient of $z^j$ in $Delta z^l$ for $l>j$ is $binom(l,j)$, set $g_0=0$ and solve for $j=n,n-1,dots,0$ in that order,
$ g_(j+1)=frac(1,j+1) (f_j-sum_(l=j+2)^(n+1) binom(l,j)g_l), quad
  chi_n (r)=sum_(l=1)^(n+1) l g_l. $
The coefficient of $x^j$ in $P_d$ is $sigma_n A_n (d) g_j d^(-j)$. This uses quadratically many arithmetic operations with tabulated factorials. Integer lengths and cancellation can be substantial. The guarantee assumes exact operations. It supplies no floating-point stability result.

#tight[
#table(columns:(42pt,1fr,1fr,42pt,1fr,1fr),align:(center,center,center,center,center,center),
[$n$],[Lower],[Upper],[$n$],[Lower],[Upper],
[1],[0.50000000],[0.50000000],[6],[0.03070010],[0.03070011],
[2],[0.21584318],[0.21584319],[8],[0.01753811],[0.01753812],
[3],[0.11111111],[0.11111112],[16],[0.00445148],[0.00445149],
[4],[0.06617321],[0.06617322],[32],[0.00111713],[0.00111714],
[5],[0.04353596],[0.04353597],[64],[0.00027955],[0.00027956],
)
]
#caption([Table 1.])[Rational brackets for $d_n$ from an independent Bernoulli calculation. Lower endpoints pass. Upper endpoints fail except for the exact first row at $n=1$.]

An independent route to the same quantities uses the identity $B_(j+1)(z+1)-B_(j+1)(z)=(j+1)z^j$ for the Bernoulli polynomials [2]. In particular
$ G_r (z)=sum_(j=0)^n frac(f_j,j+1)(B_(j+1)(z)-B_(j+1)(0)), quad
chi_n (r)=sum_(j=0)^n f_j B_j (1). $
We use this expansion to cross-check the executable recurrence. It also explains why a polynomial rather than a transcendental condition identifies the threshold.

== 6.2#h(.45em)The cubic and the sign guard

For $n=2$ substitution gives
$ chi_2 (r)=1-4r+4r^2/3, quad rho_2=(3-sqrt(6))/2, $
$ P_d (x)=x^3-3x^2/2+frac(3+6d-5d^2,8)x. $
At $d=1/3$ this polynomial changes by $35/576>1/18=A_2 (1/3)$ between zero and $1/4$. At $d=9/10$ the ratio is $r=9$ and $chi_2 (r)=73>0$, yet the width fails Lemma 1. Testing only the sign would accept an invalid design. For the quartic in Figure 2 the same recursion gives $chi_3 (r)=(1-r)(1-8r)$ and $d_3=1/9$.


#linebreak-section(7, [A missing power sum from noisy entries])

Let $m>=1$ and let the true entries $u_j$ and reported entries $v_j$ lie in $[0,1]$, with $abs(u_j-v_j)<=d$ for $1<=j<=m$. Write $M_i=sum_(j=1)^m u_j^i$, with $M_0=m$. Suppose $H_i$ is a reading of $M_i$ with $abs(H_i-M_i)<=E_i$ for $0<=i<=n$ and $E_i>=0$. Given $P(x)=x^(n+1)+sum_(i=0)^n a_i x^i$, form
$ hat(M)_(n+1)=sum_(j=1)^m P(v_j)-sum_(i=0)^n a_i H_i. $
The correction uses the same polynomial on every entry. Its raw contribution depends on the entries only through a sum, so the ordering of the readings is immaterial if a pairing with the stated error exists.

#lead([Theorem 2.])[
For any fixed monic $P$ of degree $n+1$, the exact maximum of $abs(M_(n+1)-hat(M)_(n+1))$ over all the data above is
$ m omega_d (P)+sum_(i=0)^n abs(a_i) E_i. $
Here the lower-sum errors may vary independently. For exact lower sums, the smallest worst error in this family is $m A_n (d)$ if $d<=d_n$, attained precisely by $P_d+C$.
]

#proof[
The error before taking absolute values is
$ sum_(j=1)^m (P(u_j)-P(v_j))+sum_(i=0)^n a_i (H_i-M_i). $
The triangle inequality gives the upper bound. For the reverse choose a pair attaining the modulus and order it to make the polynomial difference nonnegative. Use the same pair at every index. Shift $H_i$ above $M_i$ by $E_i$ for $a_i>=0$ and below it by $E_i$ otherwise. The two contributions now have the same sign, giving equality. Apply Theorem 1 when all $E_i=0$.
]

== 7.1#h(.45em)What the box permits

The lower observations are sums. If a sensor returns means with error bounds $e_i$, convert both readings and errors by multiplying by $m$. Typically $H_0=m$ is known and $E_0=0$. If the readings must themselves be jointly consistent with another exact pressure profile, the upper bound remains valid but attainability of the surcharge may be lost.

The theorem optimizes over monic compensation with exact lower sums. A positive surcharge changes the objective, and a design optimized for raw error can then be inferior. Other estimators can also use the observed lower sums to restrict the possible true entries before choosing a response.

== 7.2#h(.45em)A channel in mean units

For any allowed error $e$ on the missing mean, the exact-lower-sum test is $A_n (d)<=e$ in the eligible range. Since a wider admissible interval contains all smaller intervals, failure at an eligible width rules out every coarser width for this class, even beyond the range where Theorem 1 supplies a formula.

This distinction is useful when testing dyadic budgets. Let $d=2^(-j)$ be the first passing budget as $j$ increases. At the preceding width $2d$, try that width if eligible, otherwise try $min(2d,1/(n^2+1))$. A failure at this witness certifies that no monic correction at any smaller exponent works. If the witness passes, the procedure reports only the first passing exponent for the guarded formula.


#linebreak-section(8, [Transfer to six energy terms])

We use the shock train and finite-volume comparison specified by the accompanying proofs. There are $N=n+1$ unresolved tiles with effective pressure ratios $p_j in [ell,h]$, $1<ell<h$. Each tile contains two opposed fronts in a three-continuum flow with slip. The construction uses shifted pressures, adiabatic exponent two and a fluidized solid phase. Write $u_j=(p_j-ell)/(h-ell)$. Reported normalized pressures and their errors satisfy Section 7.

Take a list of nonnegative time steps with sum $0<T<=1/(32(1+(ell+3)/(2(ell-1))))$. We assume exact access to the prescribed history. It includes integrated phase mass, momentum, energy and internal energy, pressure powers through degree $n$, and separate normal and shear velocity observations. It determines all $M_i$ for $i<=n$ by triangular conversion of the pressure readings at time zero followed by affine normalization.

== 8.1#h(.45em)Observable and target

Put $G=sum_j p_j$ and $S=sum_j (p_j-1)^2/(p_j+3)$. The prescribed shock heat removes the isentropic compression part of the internal-energy rise. Let $E,B,F$ denote the model's per-tile internal-energy increments from continuous time on the projected row, backward Euler and its stopped predictor. The six target entries, in one energy convention, are
$ (4T(G-N-S), 4T S, 16N T, N E-4T(G+3N), N(B-E), N(F-B)). $
They are compression, shock heat, drag heat, spatial error, time error and iteration error. They sum to $N F$. The metric is the maximum absolute error over the six entries.

To parameterize the target choose $0<x<1$. Set $b=ell+3$, $u=(h-ell)x/4$, $(s_0,w_0)=(0,1)$,
$ s_(i+1)=u s_i+w_i, quad w_(i+1)=u w_i+b s_(i+1), quad
 R(x)=32 T frac(4 N u^N,b(b+4u)s_N). $
The target increases with $x$. It is a total error in energy units.

#lead([Theorem 3.])[
For $0<d<=d_n$, if
$ d(1-d)^n<=frac(x^N,4N), $
there exists a single estimator using the exact history and the reported normalized pressures whose six errors are bounded by $R(x)$ for every train and admissible reading in this family.
]

#proof[
We invoke the one-channel theorem in the proof archive (`Higher.joint`, `Optic.pure_power` and `Lobe.first_budget`). For the stated history and time steps, a report of the normalized $N$th mean with absolute error at most $2(x/4)^N$ suffices for $R(x)$. The channel there represents the signed raw sum after multiplication of the normalized sum by $(-1)^N (h-ell)^N$. Its error scales by the absolute factor. Theorem 2 bounds the error in our mean by $A_n (d)$. Comparing this with $2(x/4)^N$ gives exactly the displayed condition.
]

The transfer proves sufficiency. Necessity for the prescribed scalar accuracy holds within the monic readout class. We do not infer necessity for every six-output estimator from individual sensor readings.

The imported estimator takes the midpoint of the possible shock heats consistent with the history and the one channel. The known total increase then determines the corresponding compression estimate. The remaining four entries follow from the history and the projected row. This step is an existence argument over real numbers. The rational program computes the scalar report and certifies the target. It does not evaluate the conditional midpoint or return six estimates.


#linebreak-section(9, [A cubic design for three pressure readings])

#set par(leading:8.9pt)
Take $N=m=3$, $[ell,h]=[2,10]$, one step of length $1/128$ and $x=7/8$. The time limit is $1/112$. For $ell+(h-ell)x=9$, the recurrence gives $b=5$, $u=7/4$, $s_3=1107/16$ and
$ R(7/8)=343/88560. $

#lead([One dyadic level saved.])[
At $d=1/16$, the effective input width satisfies
$ d(1-d)^2=225/4096<343/6144=frac((7/8)^3,12)<1/16. $
Thus Theorem 3 certifies the target. A design based only on the optimal global Lipschitz constant requires $d<=343/6144$. Its first passing dyadic budget is $1/32$.
]

At the coarser width $1/8$, the fixed-step bound is exact since $1/8<1/5<=d_2$, and $49/512>343/6144$. By Section 7.2 no monic correction with exact lower sums can attain the prescribed scalar allowance at this or any coarser width. The exponent $4$ is therefore minimal in that class. These exponents specify an absolute error requirement $2^(-j)$ on a normalized pressure. Converting it to hardware resolution needs a model of quantization, drift and clipping.

== 9.1#h(.45em)What the sensor returns

Use $P(x)=x^3-(3/2)x^2+(859/2048)x$. The per-reading bound is $675/32768$. For a true triple $(1/16,15/16,1/2)$ take reported values $(0,1,7/16)$ and exact lower sums $M_1=3/2$, $M_2=145/128$. The estimated third sum is $31773/32768$, compared with the true $243/256$. Its error is $669/32768$, below the certified $2025/32768$.

#tight[
#table(columns:(1.45fr,1fr,1fr,1fr),align:(left,right,right,right),
[Data],[Raw bound],[Surcharge],[Total bound],
[Mixed triple, exact],[2025/32768],[0],[2025/32768],
[Repeated pair, exact],[2025/32768],[0],[2025/32768],
[Repeated pair, noisy],[2025/32768],[1243/65536],[5293/65536],
)
]
#caption([Table 2.])[Bounds on the third sum. Division by three converts each to a mean error. Only exact lower sums enter the six-output guarantee of Theorem 3.]

For the repeated pair set every true entry to $1/16$ and every reading to zero. The true sum is $3/4096$, while the unmodified estimate is $-2001/32768$. Although a sum of cubes here is nonnegative, the prescribed linear correction may be negative. Its absolute error exactly attains the bound.

For the noisy row set $H_1=7/32$, $H_2=1/128$, $E_1=1/32$ and $E_2=1/256$. The estimate is $-5245/65536$ and its error attains the larger certificate. The readings exercise an independent error box. Imposing additional physical consistency or clipping the output changes the estimator or the admissible set.

== 9.2#h(.45em)Reproducing the decisions

After verification, start `python3 run.py finite-width` in the research directory. These two requests reproduce the target calculation and the mixed triple.

`fraction 3 2 10 1/128 7/8` \
`read 3 1/16 0 1 7/16 3/2 145/128 0 0`

The first line returns the target, exponent, normalized width, scalar mean bound and a verdict. Here `minimum` refers to the scalar criterion. The second returns the estimated sum, total bound, raw contribution and surcharge. A width outside Theorem 1 gives `outside` in read mode and no estimate.


#linebreak-section(10, [Related work and limits])

#set par(leading:5.65pt)
== 10.1#h(.45em)What is classical

For steps of exactly one width, Section 2 reduces the problem to the monic Chebyshev theorem [1]. The inverse step operator on polynomials is also classical. Equation 24.4.1 of [2] gives the Bernoulli formula used for Table 1. Neither fact ensures that the resulting primitive meets the shorter-step constraints.

In terms of $P'$, each increment is an integral over a segment. Bruni Bruno and Erb [3, Proposition 3.1] give a root-counting proof of uniqueness for polynomial interpolation of averages on segments with disjoint interiors. Related root counting appears here. Our segments include every subinterval up to a fixed width. Their integrals enter without normalization by segment length.

Brändén, Krasikov and Shapiro [4, Theorem 2] study finite differences acting on real-rooted polynomials with a prescribed minimum zero spacing. Their forward transformation preserves a spacing bound under its hypotheses. Here we prescribe a difference and must prove spacing for the derivative of its primitive, including distances to the domain boundaries. Lemma 4 uses the geometry of Chebyshev extrema and the sign of one endpoint derivative.

Talvila [5, Theorem 4.1] minimizes a bound involving total variation and an endpoint value in quadrature for the Alexiewicz norm. A local supremum of a single increment differs from the sum of variations along a partition. Ettehad and Foucart [6, Theorem 4] derive optimal linear maps for a bounded observation model with a linear quantity of interest. Our raw readings enter through polynomial evaluation. The contribution of lower-sum errors is the familiar support function of a box.

== 10.2#h(.45em)Scope of the application

Subtracting reversible compression in shock diagnostics has precedent in gas dynamics [7, Eq. 6]. We fix the convention and the pressure law of the proof archive. KASUMI Working Paper 01 studies conditional centers from pressure intervals and a measured sum. Here the information includes exact lower moments and a history, and the design is chosen before seeing any data.

The companion weak solution has planar fronts and special transverse shear. Its marked upstream laboratory Mach number can be set to any nonnegative value. The incoming normal Mach number relative to the shock remains $sqrt((3p+1)/4)$ for a pressure ratio $p$. These statements concern the specific solution family and time window. The present transfer does not cover general front collisions, arbitrary constitutive laws, elastic solids or errors in a local temperature field. Sensor calibration and the assumed measurement bounds need independent validation.

== 10.3#h(.45em)Proposed contribution

The main claim for review is the exact first-width regime in every degree, including the first-root criterion, the two-sided location estimate and the proof of failure beyond that regime. Searches on monic polynomial moduli, finite differences, segment averages, root spacing and optimal recovery found the adjacent results above. We have not established historical priority or excluded earlier equivalent formulations.

The pointwise strict inequality for larger widths is not a formula for the optimum there. In particular an arbitrary sign test on the polynomial $chi_n$ can accept spurious designs. Future work should address that remaining optimization, the weighted objective when lower sums are noisy and estimators that condition on the individual clipped intervals.


#linebreak-section(11, [Formal evidence and references])

The local statements use the namespace `Kasumi.Buried.Moment.Higher.FiniteWidth`. The table omits the common module prefix `FiniteWidth`. The source files live under `proofs/formal`. The record directory gives the fully qualified names.

#tight[
#table(columns:(111pt,125pt,1fr),align:(left,left,left),
[Claim],[Module suffix],[Lean entry point],
[Full-step uniqueness],[`Rigidity`],[`rigid_at_nodes`, `rigid`],
[Lemmas 1 and 2],[`Necessary`, `CriticalSign`],[`end_signs`, `signs_force`, `turn`],
[Lemma 3 and root],[`Enclosure`, `Critical`],[`bracket`, `better`, `critical_least`],
[Lemma 4],[`Slots`, `Sufficiency`],[`field_slots`, `field_apart`],
[Short increments],[`Local`, `Necessary`],[`test_all`, `unit_sharp`],
[Theorem 1],[`Sharp`],[`exact_family`, `sharp_cutoff`, `above`],
[Theorem 2],[`Noisy`],[`noisy_iff`, `exact_box`, `optimal_sum`],
[Theorem 3],[`Joint`],[`reference_free`, `readout_target`],
[Algorithm 1],[`Sweep`, `Check`],[`chi_exact`, `check_exact`, `terms_exact`],
[Executable bound],[`Readout`, `Precision`],[`digital`, `exponent_exact`, `applies_to_six`],
[Minimality and case],[`Witness`, `Example`],[`globally_minimal`, `sample_six`],
)
]

Run `python3 verify.py finite-width --keep` after the setup described in the repository guide. The verifier checks the import closure under Lean 4.19.0 and a pinned mathlib revision at trust level zero with warnings treated as errors. It checks axiom dependencies and replays local kernel declarations. For the companion weak-solution result in Section 10 see `Kasumi.BuriedWeak.all_lab_mach` in the pressure study's `BuriedWeakSolution` module.

An AI coding assistant contributed to the arguments, Lean proofs, code and manuscript. This working paper has not been peer reviewed. The typeset text, plots, numerical tables, complexity estimates, parser and host runtime are outside the logical guarantees. The independent rational checks use Bernoulli polynomials for the step equation and a binomial expansion for the heat recurrence. The kernel, foundations and library remain part of the trust boundary.

== References

#tight[
#ref(1)[NIST Digital Library of Mathematical Functions. Sections 18.5(i), 18.38(i). Chebyshev representation and minimax property. #link("https://dlmf.nist.gov/18.5#i")[dlmf.nist.gov/18.5.i] and #link("https://dlmf.nist.gov/18.38#i")[dlmf.nist.gov/18.38.i]]
#ref(2)[NIST Digital Library of Mathematical Functions. Section 24.4(i), Eq. 24.4.1. Bernoulli polynomial differences. #link("https://dlmf.nist.gov/24.4#E1")[dlmf.nist.gov/24.4.E1]]
#ref(3)[L. Bruni Bruno and W. Erb (2023). Polynomial interpolation of function averages on interval segments. Proposition 3.1. #link("https://arxiv.org/pdf/2309.00328")[arXiv:2309.00328]]
#ref(4)[P. Brändén, I. Krasikov and B. Shapiro (2013). Elements of Pólya-Schur theory in finite difference setting. Theorem 2. #link("https://arxiv.org/pdf/1204.2963")[arXiv:1204.2963v2]]
#ref(5)[E. Talvila (2016). Higher order corrected trapezoidal rules in Lebesgue and Alexiewicz spaces. #emph[Journal of Classical Analysis] 8, 77-90. #link("https://doi.org/10.7153/jca-08-07")[doi.org/10.7153/jca-08-07]]
#ref(6)[M. Ettehad and S. Foucart (2020). Instances of computational optimal recovery. Dealing with observation errors. Theorem 4. #link("https://arxiv.org/pdf/2004.00192")[arXiv:2004.00192]]
#ref(7)[K. Schaal and V. Springel (2015). Shock finding on a moving mesh. I. Shock statistics in non-radiative cosmological simulations. #emph[Monthly Notices of the Royal Astronomical Society] 446, 3992-4007. #box[#link("https://doi.org/10.1093/mnras/stu2386")[doi.org/10.1093/mnras/stu2386]]]
]
