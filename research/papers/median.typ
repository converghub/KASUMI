#import "style.typ": *
#show: paper.with(
  id:"WP 09",
  title:"Minimax recovery of the third moment from two sums and a noisy median",
  short:"Three bounded entries with exact first and second sums",
  date:"27 December 2026",
)

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
For three bounded numbers, suppose the first two power sums are exact and each number is reported with error at most $d$. We prove that retaining only the median of the reports preserves the optimal uniform error for the third raw moment. A formula using arithmetic and comparisons attains the same error from any one reading within $d$ of the true median. Two triples with identical data prove the lower bound. For every positive tolerance below one quarter, the rule strictly improves on all fixed linear uses of the two sums. We also prove the same optimal error for the moment when an entire prescribed pressure history is available, with a sufficient accuracy guarantee for six energy components.
]
#mini[Keywords #h(5pt) Optimal recovery · Order statistics · Power sums · Measurement error · Lean]
#v(4pt)
= 1#h(.65em)How many raw reports must be retained?

Let $X=(x_1,x_2,x_3) in [0,1]^3$. Define $S_i=sum_(j=1)^3 x_j^i$ and the target $m_3=S_3/3$. We know $S_1,S_2$ exactly. A vector $V in [0,1]^3$ is reported with $abs(v_j-x_j)<=d$ for each $j$, where $d>=0$. Alternatively, we can acquire a single number $v$ with $abs(v-"med"(X))<=d$. Equal entries and worst-case errors of either sign are allowed. The two forms of observation need no probability model.

#lead([Theorem 1.])[
The least uniform absolute error for $m_3$ is the same for arbitrary functions of $(S_1,S_2,V)$ and arbitrary functions of $(S_1,S_2,v)$. For $q=min(2d,1/2)$ it is
$ R(d)=frac(q(1-q),8)=cases(
  frac(d(1-2d),4) & "if" 0<=d<=1/4,
  1/32 & "if" d>=1/4.
) $
For rational data, the attaining rule of Section 3 gives a rational answer.
]

#let risk-plot = {
  let cut = (9 - 2*calc.sqrt(6))/19
  let x(t) = 27pt + 832pt*t
  let y(z) = 126pt - 3180pt*z
  let fixed(t) = {
    let h = 2*t
    if h<=cut {return 3*h*(1 - h)*(1 - h)/16}
    if h>=.5 {return 1/32}
    let a = cut
    let b = calc.min(.25,h)
    for j in range(40) {
      let m = (a+b)/2
      let c = .5 - m
      if m*m*(1.5 - 2*m) < h*(3*c*c - h*h/4) {a=m} else {b=m}
    }
    a*a*(1.5 - 2*a)/2
  }
  let joint(t) = {
    let q = calc.min(2*t,.5)
    q*(1 - q)/8
  }
  set text(size:9pt)
  box(width:100%,height:151pt)[
    #for (z,t) in ((0,[0]),(1/64,[$1/64$]),(1/32,[$1/32$])) {
      place(top+left,dx:-2pt,dy:y(z)-4pt,text(fill:grey,t))
      place(top+left,line(start:(26pt,y(z)),end:(288pt,y(z)),stroke:.4pt+rule))
    }
    #for (z,t) in ((0,[0]),(.125,[$1/8$]),(.25,[$1/4$])) {
      place(top+left,dx:x(z)-5pt,dy:134pt,text(fill:grey,t))
    }
    #for z in (.125,.25) {
      place(top+left,line(start:(x(z),14pt),end:(x(z),126pt),stroke:(paint:rule,thickness:.6pt,dash:"dashed")))
    }
    #for (fn,col) in ((fixed,rust),(joint,teal)) {
      let pts = range(1,251).map(i=>curve.line((x(i/800),y(fn(i/800)))))
      place(top+left,curve(curve.move((x(0),y(0))),..pts,stroke:1.5pt+col))
      place(top+left,dx:x(.125)-2.4pt,dy:y(fn(.125))-2.4pt,circle(radius:2.4pt,fill:col))
    }
    #place(top+left,dx:304pt,dy:21pt,box(width:145pt)[
      #set par(justify:false,leading:4.4pt,spacing:7pt)
      #text(fill:rust,weight:"bold")[Fixed linear correction]\
      Two fixed weights for the sums, any rule for the raw reports.

      #head[Theorem 1]\
      Joint processing of sums and median. Error $3/128$ at $d=1/8$.
    ])
  ]
}
#risk-plot
#caption([Figure 1.])[Optimal worst error as a function of the per-entry tolerance $d$. Each curve already allows arbitrary processing of the full raw vector. Only the allowed use of the lower sums changes. Section 6 proves the strict gap.]

An application arises when a flow calculation retains the first two pressure sums over three unresolved regions and one additional statistic can be recorded. In Section 8 a fixed set of correction coefficients requires individual errors at most $1/16$ on a dyadic scale. The nonlinear rule meets the same target with just a median of accuracy $1/8$. The result concerns worst-case observation error in normalized units. A quantizer or a pressure sensor needs a separate calibration model.
#linebreak-section(2, [Two indistinguishable triples])
#set par(leading:6.5pt)

The reporting error is adversarial. A rule $F$ using the full list has uniform error at most $B$ if
$ abs(m_3 (X)-F(S_1 (X), S_2 (X), V))<=B $
for every allowed pair $X,V$. The scalar-median definition is the same with $V$ replaced by any $v$ in the prescribed distance of the median of $X$. This includes reports $v$ just outside $[0,1]$.

== 2.1#h(.45em)The lower bound

For $q=min(2d,1/2)$ consider
$ X &= (0,(1+q)/2,1-q/2), \
  Y &= (q/2,(1-q)/2,1), \
  V &= (q/4,1/2,1-q/4). $
All three lists are in nondecreasing order. The largest change between corresponding true entries is $q$, so the common midpoint list $V$ is compatible with each triple. Direct calculation gives
$ S_1 (X)=S_1 (Y)=3/2, quad S_2 (X)=S_2 (Y)=frac(5-2q+2q^2,4), $
$ m_3 (Y)-m_3 (X) = frac(q(1-q),4)=2R(d). $
Every full-list estimator must give the same answer on these two inputs. The triangle inequality forces an error of at least $R(d)$ on one of them. The common median reading $1/2$ gives the identical lower bound for scalar reporting.

#let pair-plot = {
  let x(t) = 72pt + 334pt*t
  set text(size:9.7pt)
  box(width:100%,height:135pt)[
    #for z in (0,.25,.5,.75,1) {
      place(top+left,line(start:(x(z),13pt),end:(x(z),109pt),stroke:.38pt+rule))
      place(top+left,dx:x(z)-4pt,dy:116pt,text(fill:grey,str(z)))
    }
    #for (tag,yy,xs,col) in (([$X$],20pt,(0,.625,.875),teal),([$V$],60pt,(.0625,.5,.9375),grey),([$Y$],100pt,(.125,.375,1),rust)) {
      place(top+left,dx:44pt,dy:yy - 4pt,text(fill:col,tag))
      place(top+left,line(start:(x(0),yy),end:(x(1),yy),stroke:.4pt+rule))
      for u in xs {
        place(top+left,dx:x(u)-3.1pt,dy:yy - 3.1pt,circle(radius:3.1pt,fill:col))
      }
    }
    #for (a,b) in ((0,.125),(.625,.375),(.875,1)) {
      place(top+left,line(start:(x(a),20pt),end:(x(b),100pt),stroke:.65pt+grey))
    }
    #place(top+left,dx:x(.5)-3.2pt,dy:56.8pt,circle(radius:3.2pt,fill:grey))
  ]
}
#pair-plot
#caption([Figure 2.])[At $d=1/8$ neighboring rows differ by at most $1/8$ in each coordinate. Lines connect an entry of $X$ to the corresponding entry of $Y$ through the common report. Here the two third moments are $39/128$ and $45/128$.]

== 2.2#h(.45em)Why a rule for one median suffices

For any three numbers
$ "med"(x,y,z) = min(max(x,y), max(min(x,y),z)). $
Both minimum and maximum preserve a coordinatewise error bound. Applying this identity to $X$ and $V$ shows $abs("med"(X)-"med"(V))<=d$. A successful estimator for the scalar input therefore supplies an estimator for the full vector. Together with the lower bound, an explicit construction will prove Theorem 1.

The comparison is uniform. Some individual records do benefit from the outer readings. Section 3.2 gives a record for which these readings eliminate all remaining uncertainty.
#linebreak-section(3, [A formula using arithmetic and comparisons])
#set par(leading:6.55pt)

Write the true values in sorted order as $0<=l<=t<=r<=1$, where $t$ is the unknown median. Use the observed sums to compute
$ a=S_1, quad b=S_2, quad e=(a^2-b)/2, quad C=a^3/3-a e, $
$ P(z)=z^3-a z^2+e z, quad g(z)=C+P(z). $
The elementary symmetric polynomials give the identities
$ e=l t+l r+t r, quad m_3=C+l t r, quad
 P(z)-l t r=(z-l)(z-t)(z-r). $
Thus $g(t)=m_3$. Moreover $P'(t)=(t-l)(t-r)<=0$, and
$ g(0)<=m_3<=g(1). $
The last interval follows by evaluating the factorization at zero and one. It can be used to restrict a proposed endpoint value even though the extreme entries $l,r$ are unavailable.

== 3.1#h(.45em)The four branches

Put $w=v-d$ and $u=v+d$. Use these values without clipping. The rule below tests rows in order and uses $P'(z)=3z^2-2a z+e$.

#lead([Algorithm 1.])[
#table(columns:(1fr,1.42fr),align:(left,left),
[First applicable condition],[Return for $m_3$],
[$d>=1/4$],[$1/32+b/2-frac(3a,16)$],
[$P'(u)<=0$],[$max(g(0),g(u))+R(d)$],
[$P'(w)<=0$],[$min(g(1),g(w))-R(d)$],
[Both endpoint slopes positive],[$g(a/3)$],
)
]
#caption([Table 1.])[The two middle rows use an endpoint to locate one side of an interval of length $2R(d)$. The final row uses the mean $a/3$ as argument. All branches use only rational operations on rational inputs.]

The upper endpoint $u$ can produce a *lower* bound on the target. Indeed, $t<=u$ and $P'(u)<=0$ imply $u<=r$ since the derivative is strictly positive to the right of $r$. Then $(u-l)(u-t)(u-r)<=0$. In this case the factorization gives $g(u)<=m_3$. Since $g(0)$ is also a lower bound, we can use the larger value. Section 4 proves that this bound is at most $2R(d)$ below the target.

== 3.2#h(.45em)An example at the error limit

For Figure 2 the data give $a=3/2$, $b=37/32$ and $v=1/2$. At $u=5/8$ we obtain $P(u)=0$ and $P'(u)=-5/32$. Hence the second row gives
$ g(0)+R(d)=39/128+3/128=21/64. $
This is precisely halfway between the two possible third moments in Figure 2. The error is sharp on both triples.

To see the role of the outer entries, keep the same two sums and report $(0,1/2,3/4)$. This is compatible with $X$ and has the same reported median. Every compatible entry is now at most $7/8$. Since $P(7/8)=0$, the factorization at $7/8$ gives $-l t r>=0$. Thus the product is zero and the full data identify $m_3=39/128$ exactly. An estimator with only the median still has to allow both triples in Figure 2. Theorem 1 compares worst errors over all records.
#linebreak-section(4, [The endpoint error bound])
#set par(leading:6.85pt)

The difficult case is a short observation window with $0<=d<=1/4$. We first prove an estimate that uses both physical endpoints of the unit interval. The sum of the entries is unrestricted within its feasible range.

#lead([Lemma 2.])[
Suppose $0<=l<=t<=u<=r<=1$ and $P(z)-l t r=(z-l)(z-t)(z-r)$. Put $s=u-t$. Then
$ 0<=l t r-max(0,P(u))<=frac(s(1-s),4). $
]

#proof[
Write $E=l t r-max(0,P(u))$. Both lower estimates are valid by the ordering. They imply the two upper bounds
$ E<=l t r, quad E<=s(u-l)(r-u). $
If $u=0$ or $r=s$, then $t=0$ and $E=0$. Otherwise multiply the first inequality by $s(r-u)$ and the second by $t r$. These multipliers are nonnegative. Adding gives
$ (s(r-u)+t r)E <= s t r u(r-u). $
Since $s(r-u)+t r=u(r-s)$ and $u>0$, it follows that
$ (r-s)E<=s r t(r-u)<=frac(s r(r-s)^2,4). $
The last inequality uses $t+(r-u)=r-s$. Dividing by $r-s>0$ and using $r(r-s)<=1-s$ completes the proof.
]

The bound is sharp for each $0<=s<=1/2$. Take $l=s/2$, $t=(1-s)/2$, $r=1$ and $u=(1+s)/2$. These are the entries of $Y$ and the median of $X$ in Section 2 at $q=s$. Here $P(u)=0$ and $l t r=s(1-s)/4$.

== 4.1#h(.45em)Application to both endpoint branches

If $P'(u)<=0$, then $t<=u<=r$ as in Section 3 and $0<=s<=2d<=1/2$. The function $s(1-s)$ is increasing up to $1/2$. Lemma 2 gives
$ 0<=m_3-max(g(0),g(u))<=frac(2d(1-2d),4)=2R(d). $
Adding $R(d)$ to this lower bound therefore attains the desired accuracy.

When $P'(w)<=0$, reflect all entries by $x mapsto 1-x$. The first two power sums become $3-a$ and $3-2a+b$, and the third raw moment becomes $1-a+b-m_3$. The reflected median report is $1-v$ and its upper endpoint is $1-w$. The corresponding polynomial for the trial moment satisfies
$ g_"ref" (1-z)=1-a+b-g(z). $
Differentiating shows that the slope at $1-w$ equals the original slope at $w$. Applying the upper-endpoint argument to the reflected data and undoing the reflection yields the third row of Table 1.

The Lean implementation computes this reflected form directly. Its algebraic proof of Lemma 2 splits the inequalities according to the sign of $l(r-s)-s(r-u)$. Both calculations eliminate the unknown extreme entry $l$ before applying the same quadratic bound.

== 4.2#h(.45em)Why restrict the endpoint value?

Take $0<d<1/4$, $s=2d$, $(l,t,r)=(0,1/2-s,1)$ and $v=1/2-d$. Then $u=1/2$, $P'(u)=-1/4$ and $P(u)=-s/4$. Returning $g(u)+R(d)$ without the maximum in Table 1 incurs error $s/4-R(d)=R(d)+s^2/4$. The restriction to the known lower bound $g(0)$ is essential.
#linebreak-section(5, [Two positive slopes and the saturation regime])
#set par(leading:6.9pt)

What remains when the endpoint tests both fail? For $d<=1/4$ the two strict slope signs bound the entire interval on which the derivative is nonpositive. This gives an estimate from the two power sums alone on this branch.

== 5.1#h(.45em)Centering the cubic

Let $c=a/3$ and $D=c^2-e/3$. The centered formulas are
$ P'(z)=3((z-c)^2-D), quad P(z)-P(c)=(z-c)((z-c)^2-3D). $
In particular $P'(t)<=0$ gives $(t-c)^2<=D$. If $P'(w)>0$ and $P'(u)>0$, then
$ (w-c)^2>D, quad (u-c)^2>D. $
Since $w<=t<=u$, both $w$ and $u$ cannot be on the same side of $c$. The endpoint nearer $c$ has distance at most $d$. This proves $0<=D<=d^2$.

#lead([Lemma 3.])[
Under these conditions $abs(m_3-g(c))<=2d^3<=R(d)$.
]

#proof[
Set $z=abs(t-c)$. Since $z^2<=D<=d^2$, the centered formulas imply
$ abs(P(t)-P(c))=z(3D-z^2)<=z(3d^2-z^2)<=2d^3. $
For the last step use $2d^3-z(3d^2-z^2)=(d-z)^2(2d+z)$. Finally,
$ R(d)-2d^3=frac(d(1-4d)(1+2d),4)>=0. $
]

For example, let $l=t=r=v=1/2$ and $d=1/8$. Both endpoint slopes are $3/64>0$. The centered branch gives the exact answer $1/8$ even though the general guarantee allows an error of $3/128$.

The branch uses the median to select the formula. Its returned value $g(c)$ depends only on the exact sums. For $d=0$ both endpoint slopes cannot be positive on compatible inputs. The endpoint formula then returns the exact third moment.

== 5.2#h(.45em)A threshold for ignoring the median altogether

For $d>=1/4$, the shifted Chebyshev polynomial [1] suffices. Add a constant so its minimum is zero and put
$ H(x)=x(x-3/4)^2, quad 1/16-H(x)=(1-x)(x-1/4)^2. $
Thus $0<=H(x)<=1/16$ throughout $[0,1]$. Replacing the mean of $H$ by $1/32$ gives the estimate $1/32+b/2-frac(3a,16)$ with error at most $1/32$. It attains the lower bound in Section 2. This completes Theorem 1.

The constant $1/32$ centers the allowed mean of $H$. The two extreme triples in Section 2 at $q=1/2$ are $(0,3/4,3/4)$ and $(1/4,1/4,1)$. On the first triple every evaluation of $H$ is zero. On the second every evaluation equals $1/16$.

The saturation value is also the least uniform error with no noisy report at all. The pair at $q=1/2$ has matching sums and third moments differing by $1/16$. Hence observations of the median strictly improve on the sums alone exactly when $d<1/4$. For these smaller tolerances the reduction in worst error is
$ 1/32-R(d)=frac((1-4d)^2,32). $
#linebreak-section(6, [What a fixed linear correction costs])
#set par(leading:6.55pt)

A simpler way to combine data is to process the entire reading vector arbitrarily but give the exact sums fixed weights. In the notation of [2], fix a monic cubic $p(x)=x^3+c_2 x^2+c_1 x+c_0$ before receiving data and return
$ frac(F(V)-3c_0-c_1 a-c_2 b,3). $
The direct rule has $F(V)=sum_j p(v_j)$. In the larger linear-correction class $F$ is unrestricted as a function of the raw vector. In either case we can optimize over $p$.

Let $M(h)$ be the least modulus $omega_h (p)=max_(0<=x<=y<=1,y-x<=h)abs(p(y)-p(x))$ over monic cubics. By [2, Theorems 1 and 4], for $d>0$ the smallest uniform error in direct mode is $M(d)$ and that in the larger class is $frac(M(2d),2)$.

#lead([Theorem 4.])[
For $0<d<1/4$,
$ R(d)<frac(M(2d),2). $
At $d>=1/4$ the two errors coincide. Direct evaluation has strictly larger error than $R(d)$ for every $d>0$.
]

== 6.1#h(.45em)One step that proves a strict difference

#proof[
We recall the necessary part of the envelope condition in [2]. If $0<h<=1$ and a monic cubic has modulus at most $A$, put $D=A/h+h^2/4$. For $0<=s<=h$,
$ P_D (s)=s^3-frac(3s^2,2)+(3/4-D)s<=A. $
Indeed, decompose the cubic into $P_(D') (x)+c(x^2-x)+C$. The central step of length $h$ gives $D'<=D$. Averaging the two boundary increments of length $s$ yields $P_(D') (s)>=P_D (s)$.

For $0<h<1/2$ take $z=h(1-h)$ and try $A=z/4$. Here $D=(1-z)/4$ and $0<z<=h$. At the single boundary step $s=z$ the excess is
$ P_D (z)-A=z(1-z)(1/4-z)>0. $
Thus $M(h)>h(1-h)/4$ because [2] gives attainment. Substituting $h=2d$ proves the first claim. For $2d>=1/2$, [2] gives $M(2d)=1/16$.

To treat direct evaluation, recall that $M(h)>=h(1-h)/4$ for $h<=1$ by substituting $s=h/2$ in the envelope inequality. For $0<d<=1/4$ this gives $M(d)>=d(1-d)/4>R(d)$. For $d>=1/4$, inclusion of pairs gives $M(d)>=M(1/4)>=3/64>1/32$.
]

For $0<2d<=(9-2sqrt(6))/19$, the exact formula in [2] gives
$ frac(2R(d),M(2d))=frac(2,3(1-2d)). $
The relative reduction approaches one third as $d$ decreases to zero.

For example, at $d=1/8$ the fixed linear class has optimal error close to $0.026497$ by the rational bracket in [2, Section 7]. Theorem 1 gives $3/128=0.0234375$. This is about an $11.5%$ reduction in worst error. Both use the same exact lower sums. Only the second procedure can adjust its use of the sums to the observed median.
#linebreak-section(7, [The third moment with a full pressure history])
#set par(leading:6.85pt)

We now use the specific three-continuum shock train of [3, Section 8]. It has three unresolved tiles, each with opposed fronts. The model allows slip and uses a fluidized solid phase, shifted pressures and adiabatic exponent two. Write $p_j in [ell,H]$ for the effective pressure ratios, with $1<ell<H$. Use the normalization
$ x_j=frac(p_j-ell,H-ell), quad j=1,2,3. $

== 7.1#h(.45em)Which data are available?

The exact history contains the tile count, integrated phase mass, momentum, total energy and internal energy, pressure powers through degree two, and separate marginal statistics of the normal and shear velocities. The following two properties, proved for the stated history in the companion archive, are the only ones needed in this section.

+ The time-zero record recovers the normalized sums $S_1$ and $S_2$.
+ If two trains of length three have the same pressure sum and the same sum of squared pressures, their complete histories agree. This property uses separate velocity marginals and the prescribed geometry.

Additional data consist of either three raw normalized reports with individual error at most $d$, or one reported median within $d$ of the median of the normalized true values.

#lead([Theorem 5.])[
For each fixed nondegenerate pressure band and all $d>=0$, the least uniform error for the normalized third raw moment is $R(d)$ even for an arbitrary function of the complete history and all three raw reports. The rule of Section 3 attains this error with the history and just the scalar median report.
]

#proof[
For the upper bound recover the two sums and apply Theorem 1. For the lower bound take $X,Y,V$ from Section 2. In each true triple replace every entry $z$ by the physical pressure ratio $p=ell+(H-ell)z$. This gives two admissible trains. The transformed sums are
$ sum_j p_j=3ell+(H-ell)S_1, $
$ sum_j p_j^2=3ell^2+2ell(H-ell)S_1+(H-ell)^2 S_2. $
Both agree across the trains. The histories therefore agree as well. Undoing the normalization exactly recovers $X$ and $Y$, so $V$ remains admissible for both normalized lists. Their third moments differ by $2R(d)$, proving the claim.
]

At the band $[2,10]$ with $d=1/8$, the lower pair becomes $(2,7,9)$ and $(3,5,10)$. Each has pressure sum $18$ and sum of squares $134$. The common report in physical units is $(5/2,6,19/2)$. The individual absolute errors are at most one pressure-ratio unit. The two third moments in Section 2 refer to normalized coordinates.

== 7.2#h(.45em)Scope of the lower bound

The result fixes both the observation model and the target. Its proof works for the *normalized third moment*. It does not imply that two physical shock heats differ by any fixed multiple of that moment gap. In fact the heat formula involves a sum of reciprocals. Bounding it by a separate transfer from the cubic measurement is sufficient for the energy application below. Sharp recovery of heat from the given raw reports would require its own optimization.
#linebreak-section(8, [A six-component guarantee and a tolerance choice])
#set par(leading:6.45pt)

Take nonnegative time steps of total duration
$ 0<T<=1/(32(1+(ell+3)/(2(ell-1)))). $
For the trains in Section 7 write $G=sum_j p_j$ and $Q=sum_j (p_j-1)^2/(p_j+3)$. Let $U,W,Z$ be the internal-energy changes per projected tile under continuous time, backward Euler and its stopped predictor. In this convention the six entries
$ (4T(G-3-Q),4T Q,48T,3U-4T(G+9),3(W-U),3(Z-W)) $
sum to $3Z$. Their order is compression work, shock heat, drag heat, spatial error, time error and iteration error.

#lead([Corollary 6.])[
For $0<xi<1$, put $b_0=ell+3$ and $s=frac((H-ell)xi,4)$. If $R(d)<=xi^3/32$, there is one estimator using the history and one median report of tolerance $d$ with absolute error in every component at most
$ R_0 (xi)=frac(384 T s^3,b_0 (b_0+4s)(b_0+s)(b_0+3s)). $
The same guarantee holds using a full raw list by first computing its median.
]

#proof[
The transfer in [3, Section 8] requires an estimate of the normalized third moment with error at most $2(xi/4)^3=xi^3/32$. Theorem 5 gives such an estimate. Multiplication by $-3(H-ell)^3$ produces the signed power channel of the joint theorem. Substitution of the third-order factor $(b_0+s)(b_0+3s)$ gives the displayed target.
]

== 8.1#h(.45em)A strict separation at a dyadic tolerance

Take $[ell,H]=[2,10]$, one time step $T=1/128$ and $xi=11/12$. Then $s=11/6$ and
$ B=xi^3/32=1331/55296, quad R_0 (xi)=1331/318570. $
With $d_j=2^(-j)$, $j>=0$, the least exponent that meets the scalar allowance $B$ changes as follows.

#tight[
#table(columns:(1.5fr,1fr,1fr,1fr),align:(left,center,center,center),
[Access to sums],[$d=1/16$],[$d=1/8$],[Least $j$],
[Direct, fixed linear],[$675/32768$],[$147/4096$],[$4$],
[Raw rule, fixed linear],[$147/8192$],[$>27/1024$],[$4$],
[Theorem 1],[$7/512$],[$3/128$],[$3$],
)]
#caption([Table 2.])[The strict lower bound uses the fixed-step bound in [2] with $h=1/4$ above its first transition. All other entries in the two tolerance columns are exact. At $d=1/4$, Theorem 1 gives $1/32>B$.]

For each class the optimal error is nondecreasing in $d$. This proves the minimum exponents. In particular $3/128<B<27/1024$. The energy implication is sufficient. The program evaluates the moment estimate and the design allowance. The final estimator for all six entries is an existence result over the reals.

At this target, a designer can retain just the two exact sums and the reported median for the moment calculation. The energy step also uses the specified internal-energy history. The change from exponent four to three concerns admissible noise on the original normalized scale. It does not assign a hardware bit count or certify the pressure instruments.
#linebreak-section(9, [Exact computation and independent checks])
#set par(leading:6.7pt)

For every positive rational error allowance $B$, the predicate $R(2^(-j))<=B$ is decidable by rational comparisons. Since $R(d)$ is nondecreasing and tends to zero with $d$, the first passing exponent exists and all larger ones pass. The procedure in the archive finds this exponent. Theorems 1 and 5 show that it is least even against arbitrary estimators of the third moment using the stated history and all three reports.

== 9.1#h(.45em)Running the example

After setup, run #box[`python3 verify.py median --keep`] and start #box[`python3 run.py median`]. The following inputs use rational numbers and reproduce the target, the next coarser test, the scalar estimate, the same estimate from three unsorted reports, and the lower-bound pair.

`fraction 2 10 1/128 11/12` \
`probe 1/4 1331/55296` \
`single 1/8 3/2 37/32 1/2` \
`read 1/8 3/2 37/32 15/16 1/16 1/2` \
`witness 1/8`

The replies are

`ok 1331/318570 3 1/8 1331/55296 3/128 minimum` \
`ok false 1/32` \
`ok 1/2 21/64 3/128 63/64 9/128 upper` \
`ok 1/2 21/64 3/128 63/64 9/128 upper` \
`ok 1/4 3/2 37/32 39/128 45/128 0/1 5/8 7/8 1/8 3/8 1/1 1/16 1/2 15/16`

The design reply gives energy target, least exponent, tolerance, scalar allowance, actual worst error and verdict. The estimates show the reported median, third moment, its bound, third sum, its bound and the chosen branch. The last reply gives $q$, both lower sums, the two target values and the three lists of Section 2. The console checks basic ranges. It assumes a compatible triple and a valid error specification.

== 9.2#h(.45em)Two exhaustive finite checks

An independent rational test grouped all 47,905 nondecreasing triples on $lr({0,1/64,dots,1})$ by the first two sums. The 36,328 groups gave 13,726 distinct unordered pairs within groups. For each of 65 grid tolerances it measured the largest third-moment difference over pairs compatible with a common full report, then repeated the calculation for just the median. Both half-differences equaled $R(d)$ at every tolerance. For the full-report check each coordinate difference must be at most $2d$.

A second check used all sorted triples on the grid of step $1/10$ and every compatible median report on that lattice at eleven tolerances between zero and one. It tested 34,606 cases, including 1,519 with equality at positive radius. At a trial median $t$, the two remaining entries have sum $a-t$ and sum of squares $b-t^2$. The check reconstructs the third moment independently as
$ f(t)=frac(2t^3+3(a-t)(b-t^2)-(a-t)^3,6), quad f'(t)=frac(f(t+1)-f(t-1),2)-1. $
It uses these slopes to select branches and the endpoint values $f(0),f(1)$ to restrict the estimate.

A separate console comparison matched 1,697 exact replies including 70 positive-radius pairs attaining the bound on each side. These checks supplement the real-valued proof.
#linebreak-section(10, [Prior work, formal correspondence and limits])
#set par(leading:5.7pt)

Third moments under fixed lower moments and bounded support have a substantial history. Sharma et al. [4, Theorem 1] bound the third raw moment for distributions with at least three distinct values. Meer and Weeks [5] discuss extremal skewness for bounded distributions. Our data consist of three equally weighted entries, possibly repeated, and a measurement constraint on either the coordinates or their median.

The equal-power construction is related to the ideal Prouhet–Tarry–Escott problem [6, Section 2.1]. In its integer setting, matching lower power sums corresponds to two monic root polynomials differing by a constant. The identities in Section 3 are elementary instances of that algebra. The additional criterion here is the largest moment ambiguity consistent with the reporting tolerance. The common-report bound belongs to classical optimal recovery [7, Section 1].

Our proposed contribution for review is the exact radius under bounded reports, preservation of that radius with only a median, and the arithmetic rule that attains it. Theorem 4 compares this class with [2]. Searches on third moments, skewness, equal power sums, median constraints and optimal recovery have not established priority.

== 10.1#h(.45em)Formal correspondence

The following module names have prefix `Median`. The records list the full theorem names.

#tight[
#table(columns:(88pt,134pt,1fr),align:(left,left,left),
[Result],[Module suffix],[Lean entry points],
[Theorem 1],[`Optimum`, `Witness`],[`minimax`, `compressed_iff`, `lower_box`],
[Algorithm 1],[`Order`, `Rule`, `List`],[`compress`, `ordered_safe`, `given_median`],
[Lemma 2],[`Edge`, `Reflect`],[`product_interval`, `upper_safe`, `lower_safe`],
[Lemma 3],[`Middle`],[`window_spread`, `central_bound`],
[Theorem 4],[`Separation`],[`flexible_strict`, `direct_strict`],
[Theorem 5],[`Lift`, `History`],[`matched`, `history_minimax`],
[Corollary 6],[`Joint`, `Packet`, `Example`],[`six`, `selected_six`, `sample_six`],
[Section 9],[`Cast`, `Precision`, `Packet`],[`digital`, `globally_minimal`, `history_exponent`],
)
]

Checks use Lean 4.19.0 and pinned mathlib with trust level zero, warnings as errors, axiom inspection and kernel replay. The proof does not verify prose, plots, parsing, tests or physical calibration. Errors in the lower sums, general interface interactions and elastic solids remain outside the theorem. An AI coding assistant contributed to the proofs, implementation and writing. This working paper has not been peer reviewed.

== References

#tight[
#ref(1)[NIST Digital Library of Mathematical Functions. #link("https://dlmf.nist.gov/18.38#i")[§18.38(i)]. Minimax property of Chebyshev polynomials.]
#ref(2)[KASUMI Working Paper 07 (2026). #emph[The least oscillation of a monic cubic at every window width.] This collection.]
#ref(3)[KASUMI Working Paper 03 (2026). #emph[A sharp width threshold for the modulus of monic polynomials.] This collection.]
#ref(4)[R. Sharma, S. Devi, G. Kapoor, S. Ram and N. S. Barnett (2009). #link("https://www.researchtrend.net/ijtas/tas12/20%20R%20SHARMA.pdf")[A brief note on some bounds connecting lower order moments for random variables defined on a finite interval]. #emph[Int. J. Theor. Appl. Sci.] 1(2), 83–85.]
#ref(5)[D. J. Meer and E. R. Weeks (2024). #link("https://doi.org/10.1371/journal.pone.0297862")[Bounded distributions place limits on skewness and larger moments]. #emph[PLOS ONE] 19(2), e0297862.]
#ref(6)[P. Borwein, P. Lišonek and C. Percival (2003). #link("https://www.daemonology.net/papers/pte.pdf")[Computational investigations of the Prouhet–Tarry–Escott problem]. #emph[Math. Comp.] 72, 2063–2070. Corollary 2.]
#ref(7)[M. Ettehad and S. Foucart (2020). Instances of computational optimal recovery. Dealing with observation errors. #link("https://arxiv.org/pdf/2004.00192")[arXiv:2004.00192], Section 1.]
]
