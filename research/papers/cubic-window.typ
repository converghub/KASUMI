#import "style.typ": *
#show: paper.with(
  id:"WP 07",
  title:"The least oscillation of a monic cubic at every window width",
  short:"A cubic minimax theorem and a rational recovery rule",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
How small can the largest change of a monic cubic be between any two points at most $h$ apart? On the unit interval we find three regimes. Below the first transition, a fixed step of length $h$ detects the optimum. Then a shorter boundary interval becomes decisive. At width $1/2$ the minimum reaches its final value. We prove uniqueness up to constants and give a rational test for every proposed error bound. A passing test supplies a polynomial and a recovery rule for a cubic power sum. We apply the rule to a pressure measurement in a specified shock train and exhibit a case where averaging two endpoint values misses the target.
]
#mini[Keywords #h(5pt) Modulus of continuity · Cubic polynomials · Optimal recovery · Exact arithmetic · Lean]
#v(3pt)
= 1#h(.65em)The problem and the answer

For a real polynomial $p$ and $h>0$ write
$ omega_h (p) = max_(0<=x<=y<=1, y-x<=h) abs(p(y)-p(x)), quad
 M(h) = min_(p " monic cubic") omega_h (p). $
Only changes in value matter, so we set the constant term of the minimizing cubic to zero. Define
$ P_D (x) = x^3 - 3/2 x^2 + (3/4-D)x, quad tau = (9-2sqrt(6))/19 approx 0.21584. $

#lead([Theorem 1.])[
Every minimizing polynomial is $P_D$ plus a constant. The entries at each common boundary agree.
#v(2pt)
#tight[
#table(columns:(1fr,1fr,1fr),align:center,
[Width],[Minimum $M(h)$],[Parameter $D$],
[$0<h<=tau$],[$frac(3h(1-h)^2,8)$],[$(3-6h+5h^2)/8$],
[$tau<=h<=1/2$],[$u^2 (3/2-2u)$],[$3(1/2-u)^2$],
[$h>=1/2$],[$1/16$],[$3/16$],
)]
In the middle row, $u$ is the unique root in $0<u<=min(h,1/4)$ of
$ u^2 (3/2-2u) = h(3(1/2-u)^2 - h^2/4). $
]

#let window-plot = {
  let cut = (9 - 2*calc.sqrt(6))/19
  let x(h) = 25pt + 400pt*h
  let y(z) = 115pt - 1450pt*z
  let f(h) = 3*h*(1 - h)*(1 - h)/8
  let g(h) = {
    if h<=cut {return f(h)}
    if h>=.5 {return 1/16}
    let a = cut
    let b = calc.min(.25,h)
    for j in range(42) {
      let u = (a+b)/2
      let w = .5 - u
      if u*u*(1.5 - 2*u) < h*(3*w*w - h*h/4) {a = u} else {b = u}
    }
    a*a*(1.5 - 2*a)
  }
  set text(size:9pt)
  box(width:100%,height:136pt)[
    #for (z,t) in ((0,[0]),(1/32,[$1/32$]),(1/16,[$1/16$])) {
      place(top+left,dx:-3pt,dy:y(z)-4pt,text(fill:grey,t))
      place(top+left,line(start:(24pt,y(z)),end:(284pt,y(z)),stroke:.38pt+rule))
    }
    #for (z,t) in ((0,[0]),(cut,[$tau$]),(.5,[0.5]),(.65,[0.65])) {
      place(top+left,dx:x(z)-4pt,dy:122pt,text(fill:grey,t))
    }
    #for z in (cut,.5) {
      place(top+left,line(start:(x(z),12pt),end:(x(z),115pt),stroke:(paint:rule,thickness:.6pt,dash:"dashed")))
    }
    #for (fn,col,w) in ((g,teal,1.75pt),(f,rust,1.15pt)) {
      let pts = range(1,261).map(i=>curve.line((x(i/400),y(fn(i/400)))))
      place(top+left,curve(curve.move((x(0),y(0))),..pts,stroke:w+col))
    }
    #for z in (cut,.5) {
      place(top+left,dx:x(z)-2.5pt,dy:y(g(z))-2.5pt,circle(radius:2.5pt,fill:teal))
    }
    #place(top+left,dx:303pt,dy:19pt,box(width:143pt)[
      #set par(justify:false,leading:4.7pt,spacing:7pt)
      #head[All lengths up to $h$]\
      The minimum $M(h)$.

      #text(fill:rust,weight:"bold")[Only length $h$]\
      The lower bound $frac(3h(1-h)^2,8)$.

      The curves agree up to $tau$.
    ])
  ]
}
#window-plot
#caption([Figure 1.])[Width $h$ is on the horizontal axis. At $h=1/2$ the true minimum exceeds the fixed-step bound by one third. The middle branch is drawn by bisection. Section 3 proves its existence and uniqueness.]
#linebreak-section(2, [Two boundary steps and a central step])
#set par(leading:6.65pt)

For a step $s in [0,1]$, write $Delta_s p(x)=p(x+s)-p(x)$ on $0<=x<=1-s$. Every monic cubic has a unique representation
$ p(x) = P_D (x)+ b (x^2-x)+c, quad L_D (s)=s(D-s^2/4). $
If the coefficients of $x$ and $x^2$ are $a_1,a_2$, then $b=a_2+3/2$ and $D=-3/4-a_1-a_2$. The two steps touching the boundary and the step centered at $1/2$ give
$ Delta_s p(0) &= P_D (s)-b s(1-s), \
  Delta_s p(1-s) &= P_D (s)+b s(1-s), \
  -Delta_s p((1-s)/2) &= L_D (s). $
Thus any bound on $omega_h (p)$ must control $P_D (s)+abs(b)s(1-s)$ and $L_D (s)$ for every allowed $s$. For #box[$b=0$] these two constraints are sufficient. In fact
$ Delta_s P_D (x) &= -L_D (s)+3s(x-(1-s)/2)^2 \
 &= P_D (s)-3s x(1-s-x). $
The minimum increment occurs at the center and the maximum at either boundary.

#lead([Lemma 2.])[
For $0<h<=1/2$ and $D>=3/16$, the largest absolute increment of $P_D$ is
$ omega_h (P_D)=max { L_D (h), max_(0<=s<=h) P_D (s) }. $
]

#proof[
The preceding identities reduce the problem at fixed $s$ to two inequalities. For $0<=s<=h<=1/2$,
$ L_D (h)-L_D (s)=(h-s)(D-(h^2+h s+s^2)/4)>=0, $
because each of the three quadratic terms is at most $1/4$.
]

== 2.1#h(.45em)When all three steps have the same length

Take $s=h<1$. The maximum of $L_D (h)$ and $P_D (h)$ is at least their average
$ (L_D (h)+P_D (h))/2=frac(3h(1-h)^2,8). $
Equality forces $D=(3-6h+5h^2)/8$. The boundary increments then force $b=0$. This also recovers the classical Chebyshev lower bound [1] for the quadratic $Delta_h p$ with leading coefficient $3h$ on $[0,1-h]$.

To test all shorter steps, note that $P'_D (s)=3(1/2-s)^2-D$ is decreasing for $0<=s<=1/2$. At the forced $D$ its value at $h$ is
$ P'_D (h)=(19h^2-18h+3)/8. $
This is nonnegative through the smaller root $tau$. Also $D>=3/16$ in this range, by substituting $0<h<=tau<1/4$ in its formula. Lemma 2 proves attainment and completes the first row of Theorem 1. Immediately above $tau$, the derivative at $h$ turns negative. A slightly shorter boundary step gives a strictly larger increase. This is the obstruction that motivates Section 3.

The general threshold theorem in [2] proves this first row as well. The Lean proof uses that theorem at degree three and identifies its critical ratio $(3-sqrt(6))/2$ with $tau/(1-tau)$.
#linebreak-section(3, [The shorter interval that determines the minimum])
#set par(leading:6.5pt)

For $0<u<=1/4$ introduce
$ D(u)=3(1/2-u)^2, quad K(u)=u^2(3/2-2u). $
Then $P'_(D(u)) (u)=0$ and $P_(D(u)) (u)=K(u)$. In fact the identity
$ K(u)-P_(D(u)) (s) = (u-s)^2(3/2-2u-s) $
makes $u$ a global maximizer on $[0,1]$. We seek a width $u<=h$ where this boundary rise equals the central drop at length $h$.

== 3.1#h(.45em)Existence and uniqueness of the shorter length

Fix $tau<=h<=1/2$ and put $F_h (u)=K(u)-L_(D(u)) (h)$. On $[0,1/4]$, $K$ is strictly increasing and $D$ is strictly decreasing. Hence $F_h$ is continuous and strictly increasing. We check its signs at $tau$ and $min(h,1/4)$.

- At $u=tau$, Section 2 gives $F_tau (tau)=0$. The inequality for $L_D$ in Lemma 2 and $D(tau)>=3/16$ give $F_h (tau)<=0$.
- If $h<=1/4$, then $F_h (h)=h(18h-19h^2-3)/4>=0$ by the definition of $tau$.
- If $h>=1/4$, the right endpoint gives $F_h (1/4)=1/16-L_(3/16) (h)>=0$ by Lemma 2 and $L_(3/16) (1/2)=1/16$.

These signs yield precisely one admissible $u$. It is strictly less than $h$ for $tau<h<=1/2$. At the transitions it equals $tau$ and $1/4$, respectively.

== 3.2#h(.45em)Optimality and rigidity

#proof[
For this $u$, the cubic $P_(D(u))$ has modulus $K(u)$ by Lemma 2, since the two terms in its maximum coincide. For any competitor $p=P_D+b(x^2-x)+c$ of modulus at most $K(u)$, the centered step forces $L_D (h)<=K(u)=L_(D(u)) (h)$, hence $D<=D(u)$. Conversely, the boundary steps of length $u$ force
$ K(u) >= P_D (u)+abs(b)u(1-u) = K(u)+(D(u)-D)u+abs(b)u(1-u). $
It follows that $D=D(u)$ and $b=0$. This proves the middle row, including the claimed uniqueness.
]


#let contact-plot = {
  let h = 54/163
  let u = 39/163
  let D = 3*(.5 - u)*(.5 - u)
  let a = u*u*(1.5 - 2*u)
  let p(s) = s*(.75 - D + s*(s - 1.5))
  let l(s) = s*(D - s*s/4)
  let x(t) = 24pt + 236pt*t/h
  let y(z) = 103pt - 81pt*z/a
  set text(size:9pt)
  box(width:100%,height:124pt)[
    #for (z,t) in ((0,[0]),(a,[$K$])) {
      place(top+left,dx:7pt,dy:y(z)-4pt,text(fill:grey,t))
      place(top+left,line(start:(23pt,y(z)),end:(265pt,y(z)),stroke:.4pt+rule))
    }
    #for (z,t) in ((0,[0]),(u,[$u$]),(h,[$h$])) {
      place(top+left,dx:x(z)-2pt,dy:109pt,text(fill:grey,t))
    }
    #for z in (u,h) {
      place(top+left,line(start:(x(z),y(a)),end:(x(z),y(0)),stroke:(paint:rule,thickness:.6pt,dash:"dashed")))
    }
    #for (fn,col,z) in ((p,rust,u),(l,teal,h)) {
      let pts = range(1,251).map(i=>curve.line((x(h*i/250),y(fn(h*i/250)))))
      place(top+left,curve(curve.move((x(0),y(0))),..pts,stroke:1.5pt+col))
      place(top+left,dx:x(z)-2.4pt,dy:y(a)-2.4pt,circle(radius:2.4pt,fill:col))
    }
    #place(top+left,dx:288pt,dy:18pt,box(width:163pt)[
      #set par(justify:false,leading:4.5pt,spacing:7pt)
      #text(fill:rust,weight:"bold")[Boundary rise]\
      $P_D (s)$ peaks at $u=39/163$.

      #head[Central drop]\
      $L_D (s)$ peaks at $h=54/163$.

      Both reach $K=506493/8661494$.
    ])
  ]
}
#contact-plot
#caption([Figure 2.])[The competing changes as functions of the step length $s$. At the optimal cubic, the largest rise is already attained at $u$, while the largest drop requires the full width $h$.]

== 3.3#h(.45em)Why the minimum stops increasing

At $h=1/2$ the balanced cubic is $P_(3/16) (x)=x(x-3/4)^2$. It lies between zero and $1/16$ on the whole unit interval, by the factorization above at $u=1/4$. Thus its modulus never exceeds $1/16$. Every $h>=1/2$ includes the pairs of width at most $1/2$, which already force that value and that polynomial up to a constant. This completes Theorem 1.

Adding a constant to center this last cubic gives $frac(T_3 (2x-1),32)$, with $T_3$ the classical Chebyshev polynomial. The full oscillation is twice its uniform norm. The same minimum therefore persists even when #box[$h>1$] and the width restriction becomes redundant.
#linebreak-section(4, [An exact decision without solving the cubic])
#set par(leading:6.85pt)

The minimum in Theorem 1 involves an algebraic root. For designing an instrument we often need a different answer. Can we meet a specified tolerance $A$, and can we produce coefficients using only the arithmetic of the inputs?

#lead([Theorem 3. Rational feasibility.])[
For $h>0$ there exists a monic cubic with $omega_h (p)<=A$ exactly when the following test passes. If $h>1/2$, test $A>=1/16$ and take $D=3/16$. Otherwise set
$ D=A/h+h^2/4, quad J=A-1/8+D/2. $
Use the first applicable row.
#v(2pt)
#tight[
#table(columns:(1fr,1fr),align:left,
[Condition],[Required comparison],
[$D>=3/4$],[$A>=0$],
[$D<=3(1/2-h)^2$],[$P_D (h)<=A$],
[All other cases],[$J>=0$ and $J^2>=4(D/3)^3$],
)]
On success $P_D$ has modulus at most $A$. All tests and the output coefficients are rational for rational $h,A$.
]

== 4.1#h(.45em)Why this choice of $D$ loses no feasible solution

#proof[
Theorem 1 covers $h>1/2$. For $0<h<=1/2$, a competitor with parameter $D'$ and modulus at most $A$ must satisfy $L_(D') (h)<=A$, or $D'<=D$. The boundary steps then imply
$ P_D (s)<=P_(D') (s)<=A quad (0<=s<=h). $
Conversely assume just $P_D (s)<=A$ throughout this range. Substituting $s=h/2$ and $A=L_D (h)$ gives
$ D>=3/16+(h-1/2)^2/4, quad A>=h(1-h)/4. $
Thus Lemma 2 applies and yields $omega_h (P_D)=A$.
]

== 4.2#h(.45em)Why the three comparisons suffice

#proof[
The derivative $3(1/2-s)^2-D$ decreases on $[0,h]$. The first two rows put the maximum at zero and $h$, respectively. Otherwise it lies at $s=1/2-v$ with $v=sqrt(D/3)>0$. At that point
$ P_D (1/2-v)=1/8-D/2+2v^3. $
Hence the last comparison is $2v^3<=J$, equivalent to the sign and square tests together. This proves Theorem 3.
]

The sign test matters. At $h=1/2$ and $A=0$ one gets $D=1/16$, $J=-3/32$ and $J^2>4(D/3)^3$. A test that kept only the square would accept zero error.

For a passing target with $h<=1/2$, the selected cubic spends exactly $A$ at the center. If $A>M(h)$, the procedure solves the design constraint and the selected cubic can have greater modulus than the optimizer. The distinction will matter for the measurements in Section 6.

An implementation only needs field operations and order comparisons. At a fixed width its number of such operations is bounded independently of the input denominators. This count does not bound the cost in bits. The sizes of integer numerators and denominators affect the actual running time.
#linebreak-section(5, [Recovering a cubic power sum])
#set par(leading:6.7pt)

Take $m>=1$ true entries $X=(x_1,dots,x_m)$ and raw reports $V=(v_1,dots,v_m)$ in $[0,1]^m$. Fix $d>0$. Every pair of lists with $abs(x_j-v_j)<=d$ is allowed, including repetitions. Let $S_i=sum_j x_j^i$. The target is $S_3$. We have two more inputs $H_1,H_2$ with independent deterministic bounds $abs(H_i-S_i)<=E_i$, where $E_i>=0$. The count $m$ is exact. No distribution is assigned to any error.

We fix a monic cubic $p=x^3+a_2 x^2+a_1 x+a_0$ before observing the reports and form
$ hat(S)_3 = R(V) - a_0 m - a_1 H_1 - a_2 H_2. $
In *direct mode*, $R(V)=sum_j p(v_j)$. In *response mode*, $R$ may be an arbitrary real function of the entire raw list. In both classes the use of $H_1,H_2$ is confined to the stated correction. Allowing $R$ to use these sums as additional arguments changes the problem.

#lead([Theorem 4.])[
Write $k=1$ for direct mode and $k=2$ for response mode. For a fixed $p$ the least uniform error on the sum is
$ frac(m,k) omega_(k d) (p)+abs(a_1)E_1+abs(a_2)E_2. $
With exact lower sums, the least error per entry over both the polynomial and the allowed raw rule in the chosen class is
$ B_* (d)=M(k d)/k. $
The polynomial is unique up to a constant and given by Theorem 1 at $h=k d$.
]

#proof[
With exact lower sums the error is the difference between $sum_j p(x_j)$ and $R(V)$. For direct evaluation the triangle inequality gives the bound. Repeating a maximizing pair in every coordinate attains it.

In response mode, take any $x,y$ with $abs(x-y)<=2d$ and repeat their common report $(x+y)/2$. The two possible true lists give sums of polynomial values $m p(x)$ and $m p(y)$. One must incur error at least half their difference in magnitude. Conversely for each $v_j$ the compatible inputs lie in
$ I_(v_j)=[max(0,v_j-d),min(1,v_j+d)]. $
The midpoint between the smallest and largest values of $p$ on that interval has error at most $frac(omega_(2d) (p),2)$. Adding these midpoints proves attainability for every fixed $p$.

In either case the lower-sum errors add a shift in $[-C,C]$ with $C=abs(a_1)E_1+abs(a_2)E_2$. Both endpoints are possible for every pair $X,V$ by choosing the signs of the two errors independently. This makes the surcharge exact. Setting $E_1=E_2=0$ and applying Theorem 1 proves the last statements.
]

The raw response need not be unique. With uncertain lower sums the displayed fixed-polynomial formula remains exact. Optimizing its sum of oscillation and coefficient penalties is an additional problem.

== 5.1#h(.45em)Why the restriction on lower sums matters

If the response can depend nonlinearly on the exact lower sums, the two lists in the proof may be distinguishable. For example, when $m=1$ the first sum identifies the true entry. When $m=2$ the identity
$ S_3=(3 S_1 S_2-S_1^3)/2 $
determines the answer even with no raw reports. In either example the unrestricted risk is zero. Theorem 4 is useful when calibration fixes two linear coefficients in advance, while later processing of the raw reports can be more flexible. The physical application in Section 8 has $m=3$.
#linebreak-section(6, [Two endpoint evaluations with a one-sided bound])
#set par(leading:6.6pt)

At a rational target $B$ per entry, apply Theorem 3 with $h=k d$ and $A=k B$. On success use the resulting polynomial $P_D$. Direct mode evaluates the cubic at each report. In response mode, the true input is somewhere in $I_v=[a,b]$, potentially containing a turning point of the cubic. A conditional midpoint can require an irrational number even for rational data. We give a different response that stays rational.

#lead([Proposition 5.])[
In response mode a passing test supplies the following per-entry value.
$ r(v)=cases(
  1/32 & "if" h>1/2,
  min(P_D (a),P_D (b))+B & "if" h<=1/2 " and " a+b<=1,
  max(P_D (a),P_D (b))-B & "otherwise."
) $
Then $abs(P_D (x)-r(v))<=B$ for every $x in I_v$. Thus $R(V)=sum_j r(v_j)$ suffices, including at #box[$B=B_* (d)$].
]

#proof[
If $h>1/2$, then $0<=P_(3/16) (x)<=1/16$ and $B>=1/32$. Otherwise $D>=3/16$ by Section 4 and $b-a<=h<=1/2$. Suppose $a+b<=1$. This gives $b<=3/4$. On $[0,3/4]$, $P'_D (x)=3(1/2-x)^2-D$ can change from positive to negative but cannot change from negative to positive. Hence a minimum on $[a,b]$ is attained at an endpoint. All values on this interval lie within $2B$ above that minimum. The second row follows. If $a+b>1$, apply the same argument after reflection, using $P_D (1-x)=P_D (1)-P_D (x)$.
]

For $h<=1/2$, Theorem 3 forces $omega_h (P_D)=k B$ even when $B>B_* (d)$. Theorem 4 makes the total bound $m B+abs(3/4-D)E_1+frac(3E_2,2)$ exact for the supplied polynomial. For $h>1/2$, replace $B$ in this expression by $1/(16k)$ for the sharp bound. The program consistently displays the requested allowance $m B$ plus the surcharge.

== 6.1#h(.45em)Why a simple average can fail

At $d=1/8$ take $B=729/27436$ and use response mode. The data give $h=1/4>tau$ and
$ D=100171/438976, quad J=37083/877952, quad J^2-4(D/3)^3=13533015502097/570986845964402688>0. $
For report $v=1/8$ the possible inputs fill $[0,1/4]$. The naive average $r_0=(P_D (0)+P_D (1/4))/2$ violates the bound at the admissible input $x=2/9$,
$ P_D (2/9)-r_0-B=314191/2560108032>0. $
Proposition 5 returns $B$ since the lower endpoint value is zero. The compatible input $x=0$ attains the full error. This example is beyond the width range of the endpoint-average theorem [3]. It explains why the choice of response matters even after a successful polynomial design.
#let excess-plot = {
  let D = 100171/438976
  let B = 729/27436
  let f(t) = t*(.75 - D + t*(t - 1.5))
  let err(t,r) = 10000*(f(t) - r - B)
  let x(t) = 25pt + 4900pt*(t - .2)
  let y(z) = 30pt - 9pt*z
  set text(size:9pt)
  box(width:100%,height:137pt)[
    #for z in (-9,-6,-3,0,2) {
      place(top+left,dx:6pt,dy:y(z)-4pt,text(fill:grey,str(z)))
      place(top+left,line(start:(24pt,y(z)),end:(271pt,y(z)),stroke:if z==0 { .8pt+grey } else { .36pt+rule }))
    }
    #for z in (.20,.21,.22,.23,.24,.25) {
      place(top+left,dx:x(z)-7pt,dy:118pt,text(fill:grey,str(z)))
    }
    #for (r,col) in ((f(.25)/2,rust),(B,teal)) {
      let pts = range(1,251).map(i=>{
        let t = .2 + i/5000
        curve.line((x(t),y(err(t,r))))
      })
      place(top+left,curve(curve.move((x(.2),y(err(.2,r)))),..pts,stroke:1.5pt+col))
      place(top+left,dx:x(2/9)-2.3pt,dy:y(err(2/9,r))-2.3pt,circle(radius:2.3pt,fill:col))
    }
    #place(top+left,dx:293pt,dy:16pt,box(width:155pt)[
      #set par(justify:false,leading:4pt,spacing:6pt)
      #text(weight:"bold")[Error minus allowance]\
      Units of $10^(-4)$.

      #text(fill:rust,weight:"bold")[Endpoint average]\
      Positive values violate the bound.

      #head[Proposition 5]\
      The guarantee holds for all $x$.
    ])
  ]
}
#excess-plot
#caption([Figure 3.])[A detail of the interval $[0,1/4]$ at $v=1/8$. The horizontal coordinate is the true entry $x$. The dots mark $x=2/9$. This is a comparison for the same cubic and the same report.]
#linebreak-section(7, [Computing the minimum and choosing a tolerance])
#set par(leading:6.6pt)

Theorem 3 compares any rational $A$ to the *real* minimum, including equality. It therefore supports two searches that answer different engineering questions. Both use exact rationals throughout.

== 7.1#h(.45em)A bracket for the optimal error at a chosen tolerance

Fix a rational $d>0$. Set $l_0=0$ and $r_0=1/(16k)$. At each step apply the test to
$ h=k d, quad A=k(l_j+r_j)/2. $
If it passes, replace the right endpoint by the midpoint. Otherwise replace the left endpoint. The output after $j$ steps satisfies
$ l_j<B_* (d)<=r_j, quad r_j-l_j=1/(16 k dot 2^j). $
The initial bounds follow from Theorem 1. Theorem 3 maintains the strict left inequality even at equality with the midpoint. Induction gives the length. The right endpoint is a feasible design target, so the bracket also constructs a rule whose error per entry is within its length of the optimum.

For example, response mode at $d=1/8$ and $j=18$ gives
$ 111135/4194304 < B_* (1/8) <= 222271/8388608. $
This enclosure is entirely below $729/27436$. Section 6 used the larger target to demonstrate a design at a specified physical tolerance.

== 7.2#h(.45em)The least dyadic exponent for an error allowance

#lead([Corollary 6.])[
Let $B>0$ be rational and let $d_j=2^(-j)$ for integers $j>=0$. The executable returns an exponent $j_*$ such that, for any $m>=1$ with exact lower sums,
$ "a uniform sum error of at most " m B " is possible at " d_j quad <==> quad j>=j_*. $
This holds in either estimator class, using its own exponent.
]

#proof[
The predicate $M(k d_j)<=k B$ is decidable by Theorem 3 and equivalent to the stated guarantee by Theorem 4. It is monotone in $j$ by inclusion of the feasible pairs for each polynomial. It holds eventually because $M(h)=frac(3h(1-h)^2,8)$ for sufficiently small $h$. A terminating search for the first passing exponent gives the result.
]

In particular the search can return $j_*=0$ when the requested error is large enough. The test covers all positive widths, including those beyond the first transition. The use of $d_j$ refers to an absolute tolerance on a normalized value. The number of bits required by a particular quantizer also depends on its clipping, representation and rounding convention.

== 7.3#h(.45em)Evaluating the sum

For $c=3/4-D$, the returned pair consists of
$ sum_j r(v_j)-c H_1+frac(3 H_2,2), quad m B + abs(c) E_1 + frac(3 E_2,2). $
Here direct mode uses $r(v)=P_D (v)$. The response is computed once per entry and accumulated. The arithmetic cost after parameter selection is linear in the list length when counting field operations. The theorem compares these rational outputs with all compatible real true lists.
#linebreak-section(8, [Pressure accuracy for three unresolved tiles])
#set par(leading:6.55pt)

We specialize the finite-volume transfer of [2, Section 8] to three tiles. Each has two opposed fronts in a prescribed three-continuum shock train with slip, a fluidized solid, shifted pressures and adiabatic exponent two. For effective pressure ratios $p_j in [ell,H]$, $1<ell<H$, set $x_j=(p_j-ell)/(H-ell)$. Nonnegative time steps must have sum
$ 0<T<=1/(32(1+(ell+3)/(2(ell-1)))). $
The exact history contains integrated phase masses, momenta, energies and internal energies, separate normal and shear velocities, and pressure powers through degree two. It determines $S_1,S_2$ at time zero. The three supplementary raw reports of $x_j$ may each have error at most $d$.

Let $G=sum_j p_j$, $Q=sum_j (p_j-1)^2/(p_j+3)$ and let $U,V,W$ be the per-tile internal-energy changes on the projected row in continuous time, under backward Euler and with its stopped predictor. Here $V$ denotes an energy. The six components of the balance are
$ (4T(G-3-Q),4T Q,48T,3U-4T(G+9),3(V-U),3(W-V)). $
In order they represent compression work, shock heat, drag heat, spatial error, time error and iteration error. Their sum is $3W$.

#lead([Corollary 7.])[
Choose $0<xi<1$ and set $b=ell+3$, $s=frac((H-ell)xi,4)$. If $M(k d)<=frac(k xi^3,32)$ for either $k=1$ or $k=2$, a single estimator from the stated history and reports has absolute error at most
$ R_0 (xi)=frac(384 T s^3,b(b+4s)(b+s)(b+3s)) $
in every component for every compatible train.
]

#proof[
Theorem 4 gives a mean error at most $xi^3/32=2(xi/4)^3$. This is the sufficient scalar allowance in [2]. The rate formula there uses $z_3=b^2+4b s+3s^2=(b+s)(b+3s)$. Applying its joint transfer gives the stated bound.
]

== 8.1#h(.45em)An exponent that a narrower formula could not decide

For $[ell,H]=[2,10]$, $T=1/128$ and $xi=18/19$, we have $s=36/19$, $B=729/27436$ and $R_0 (xi)=139968/31778635$. Compare the optimal errors per entry below.

#tight[
#table(columns:(1fr,1fr,1fr,1fr),align:(left,center,center,center),
[Mode],[$d=1/16$],[$d=1/8$],[$d=1/4$],
[Direct],[$675/32768$],[$147/4096$],[$M(1/4)$],
[Response],[$147/8192$],[$M(1/4)/2$],[$1/32$],
)]
#caption([Table 1.])[The bracket in Section 7 proves $M(1/4)/2<B$. Direct mode passes at $1/16$ and fails at $1/8$. Response mode passes at $1/8$ and fails at $1/4$.]

The endpoint-average analysis in [3] stops at $2d=tau$. At $d=1/8$ its lower bound $27/1024$ lies below $B$ and cannot rule out feasibility. The program in [3] returns `restricted` at $1/16$. The present test gives `minimum` at $1/8$. The least scalar exponents are four and three.

The six-component statement is a sufficient condition. Its estimator uses a conditional center of feasible shock heats. The program computes the cubic estimate and design tolerance. The final six-dimensional estimator is an existence result. Other uses of the history might secure the targets with less information.
#linebreak-section(9, [Reproduction and independent checks])
#set par(leading:6.6pt)

After setup, run #box[`python3 verify.py cubic-window --keep`]. Next start the console with #box[`python3 run.py cubic-window`]. Every command takes a mode, either `direct` or `response`. Give exact integers or fractions with positive denominators. To reproduce the design in Section 8, its tolerance check and one readout, enter the lines below.

#v(2pt)
`fraction response 2 10 1/128 18/19` \
`probe response 1/4 729/27436` \
`design response 1/8 729/27436` \
`bracket response 1/8 18` \
`read response 1/8 729/27436 3 1/8 1/8 1/8 0 0 0 0`

The corresponding replies are

`ok 139968/31778635 3 1/8 729/27436 minimum` \
`ok false` \
`ok 100171/438976 0/1 229061/438976 -3/2 1/1` \
`ok 111135/4194304 222271/8388608 1/8388608` \
`ok 2187/27436 2187/27436 2187/27436 0/1`

The first reply gives the energy target, least exponent, tolerance, mean allowance and verdict. The design line gives $D$ followed by the coefficients in ascending order. The bracket lists the excluded left endpoint, feasible right endpoint and length. The last line reads three raw reports, the two lower sums and their two error bounds. It returns the estimated third sum, total bound and its two contributions. Here $S_1=0$ forces all true entries to vanish. The output attains the full displayed error.

== 9.1#h(.45em)Testing the algebraic decision independently

An independent rational implementation solves the balance equation by monotone isolation in $u$. For a middle width it forms the two polynomials $F_h (u)$ from Section 3 and $K(u)-A$. A common root in the admissible interval yields equality. The unique admissible root of $F_h$ is simple because $K'(u)>0$ and $D'(u)<0$ there. A polynomial greatest common divisor detects equality by a sign change over the bracket. Otherwise bisection eventually separates the target from the range of $K$ on the shrinking bracket. This approach avoids the signed square test in Theorem 3.

To test exact equality inside the middle regime we used six rational contacts. One is $h=54/163$, $u=39/163$ in Figure 2. The following construction generates candidates that can be checked by substitution. For rational $t$ put
$ lambda=frac(6t(1-t),1-3t^2), quad q=1+t(lambda-2), quad
 u=frac(lambda,2lambda+1+(lambda+1)q), quad h=lambda u. $
Inserting $h=lambda u$ in the balance equation and dividing through by $u$ gives a quadratic in $u$. Multiplying the quadratic by four gives discriminant $12(lambda+1)^2((lambda-1)^2+2)$. Since $3q^2=(lambda-1)^2+2$, this is a rational square for the chosen values of $t$. At $t=1/4$ this gives the displayed pair. Each test checks $1<lambda<2$, $0<u<=1/4$, $u<h<1/2$ and the exact balance, then tries $A=K(u)$ and both perturbations by $10^(-18)$.

The independent check matched 1,938 program replies, including 27 rejection or boundary cases. It tested 18,810 compatible true entries and 1,734 pairs near rational contacts. In 167 readouts the error reached the stated bound. These finite tests exercise the implementation. The uniform statements rely on the proofs.
#linebreak-section(10, [Relation to earlier work and scope of the proof])
#set par(leading:5.7pt)

Classical minimax approximation [1] supplies the fixed-step lower bound and explains the terminal polynomial. The all-degree theory of [2] identifies when the first bound is attained. The general optimal recovery principle in [4, Section 1] explains the conditional midpoint in Theorem 4. The repeated-list argument and the lower-sum surcharge are from [2, 3]. Our use of these results fixes a linear correction in advance and permits nonlinear processing of the remaining reports.

One can view $p(y)-p(x)$ as a bivariate approximation problem on a strip in the unit square. Its degree-three part $y^3-x^3$ has coefficient sum zero. The normalization in [5, Definition 1.1] requires sum one, and the lower-degree terms here must themselves be differences. The step $p(x+s)-p(x)$ is also an integral of $p'$ over a segment. Segment interpolation [6] asks to match prescribed integrals at finitely many segments. Here the locations and lengths vary continuously and we minimize their largest absolute integral.

The proposed contribution for review is the middle regime of Theorem 1, the exact feasibility reduction of Theorem 3 and the rational construction in Proposition 5. Searches on monic extremal polynomials, moduli of continuity, finite differences and optimal recovery have not established priority.

== 10.1#h(.45em)Formal correspondence

The module names in the table have prefix `CubicWindow`. The accompanying records give fully qualified theorem names. Lean 4.19.0 and pinned mathlib were used with trust level zero, warnings as errors, axiom inspection and kernel replay.

#tight[
#table(columns:(84pt,141pt,1fr),align:(left,left,left),
[Result],[Module suffix],[Lean entry points],
[Theorem 1],[`Root`, `Balanced`, `All`],[`balanced`, `contact_family`, `all_widths`],
[Lemma 2],[`Arcs`],[`upper_arc`, `lower_arc`, `descent_increasing`],
[Theorem 3],[`Reduction`, `Decision`],[`short_iff`, `decide_exact`, `prescribed`],
[Theorem 4],[`Tight`, `Optimal`],[`fixed_box`, `global_optimum`, `optimal_shape`],
[Proposition 5],[`Rule`, `Report`, `Tight`],[`one_side_error`, `optimal_report`, `fixed_exact`],
[Section 7],[`Optimal`, `Precision`, `Sensor`],[`bracket_contains`, `globally_minimal`, `digital`],
[Section 8],[`Joint`, `Packet`, `Example`],[`six`, `from_packet`, `example_levels`, `example_six`],
)
]

The proofs do not verify the prose, figures, test oracle, console, compiler, sensor calibration or suitability of the flow model. The transfer covers the specified shock train. General front interactions and elastic solids remain open. An AI coding assistant contributed to the proofs, implementation and writing. This working paper has not been peer reviewed.

== References

#tight[
#ref(1)[NIST Digital Library of Mathematical Functions. #link("https://dlmf.nist.gov/18.38#i")[§18.38(i)]. Minimax property of Chebyshev polynomials.]
#ref(2)[KASUMI Working Paper 03 (2026). #emph[A sharp width threshold for the modulus of monic polynomials.] Companion manuscript and proof archive in this collection.]
#ref(3)[KASUMI Working Paper 05 (2026). #emph[Two endpoint evaluations for minimax recovery of a power sum.] Companion manuscript and proof archive in this collection.]
#ref(4)[M. Ettehad and S. Foucart (2020). Instances of computational optimal recovery. Dealing with observation errors. #link("https://arxiv.org/pdf/2004.00192")[arXiv:2004.00192], Section 1.]
#ref(5)[M. Dressler, S. Foucart, M. Joldes, E. de Klerk, J. B. Lasserre and Y. Xu. #link("https://foucart.github.io/publi/LeastCheby_v3.pdf")[Least multivariate Chebyshev polynomials on diagonally-determined sets], Definition 1.1.]
#ref(6)[L. Bruni Bruno and W. Erb. Polynomial interpolation of function averages on interval segments. #link("https://arxiv.org/pdf/2309.00328")[arXiv:2309.00328], equations (1.1)–(1.2) and Proposition 3.1.]
]
