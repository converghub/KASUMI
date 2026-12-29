
#import "style.typ": *
#show: paper.with(
  id:"WP 22",
  title:"How many readings determine drag heat?",
  short:"Optimal recovery in Euler mixtures",
  date:"29 December 2026",
)
#set par(leading:7.15pt,spacing:9.25pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#label[Abstract] \
For each catalogue of $n$ distinct positive rates, we construct a fixed network of linear drag and heat exchange. Affine filters of its calorimeter readings realize every finite linear estimation problem on the $n$-point probability simplex. Each state solves five coupled Euler balances per constituent in three-dimensional space. Exactly $n-1$ noiseless readings at arbitrary distinct positive times suffice to predict the heat at every other time. With one fewer reading, a single pair of solutions attains the largest possible target separation simultaneously for every linear target. We derive an exact formula on a rate grid and optimal affine rules under bounded errors. Lean checks the field equations, the indistinguishable pairs, the guarantees and their sharpness.

= 1#h(.65em)Two matches and a missed forecast

A simulation reports cumulative drag heat at $t=ln(4/3)$ and $ln 2$. The readings are $17/32$ and $23/28$. In the four-rate example below two solutions agree on both numbers, each initial speed and temperature, and the complete history of every constituent's total energy. At $T=ln 4$ they give $213/224$ and $215/224$. A prediction at their midpoint is optimal for these data.

#{
  set text(size:9.4pt)
  let X(s)=37pt+393pt*s
  let H(s)=1000*(1-s)*s*(s - 0.25)*(s - 0.5)/2.625
  let Y(q)=115pt - 7.9pt*q
  box(width:100%,height:157pt)[
    #place(top+left,dx:0pt,dy:0pt,head[Signed heat difference   ×  1000])
    #for q in (0,4,8,12) {
      place(top+left,dx:13pt,dy:Y(q) - 3pt,text(fill:grey,str(q)))
      place(top+left,line(start:(X(0),Y(q)),end:(X(1),Y(q)),stroke:if q==0 {.65pt+grey} else {.44pt+rule}))
    }
    #for (s,tag) in ((0,[0]),(.25,[1/4]),(.5,[1/2]),(.75,[3/4]),(1,[1])) {
      place(top+left,dx:X(s) - 6pt,dy:132pt,text(fill:grey,tag))
      if s > 0 and s < 1 {place(top+left,line(start:(X(s),Y(12)),end:(X(s),128pt),stroke:.45pt+rule))}
    }
    #for i in range(220) {
      let u=i/220
      let v=(i+1)/220
      place(top+left,line(start:(X(u),Y(H(u))),end:(X(v),Y(H(v))),stroke:1.55pt+teal))
    }
    #for s in (.25,.5,.75) {
      place(top+left,dx:X(s) - 3pt,dy:Y(H(s)) - 3pt,circle(radius:3pt,fill:if s==.75 {rust} else {white},stroke:1pt+if s==.75 {rust} else {teal}))
    }
    #place(top+left,dx:88pt,dy:90pt,text(fill:teal)[Reading 1])
    #place(top+left,dx:186pt,dy:90pt,text(fill:teal)[Reading 2])
    #place(top+left,dx:254pt,dy:24pt,text(fill:rust)[Forecast gap $1/112$])
    #place(top+left,dx:173pt,dy:145pt,text(fill:grey)[Time coordinate $1-e^(-t)$])
  ]
}
#caption[Figure 1.][The signed gap is $8/21 x(1-x)(3/4-x)(1/2-x)$ with $x=e^(-t)$. Its zeros include both readings. At the right endpoint time tends to infinity.]

#lead[The decision.][For a known catalogue and a specified tolerance, should we accept a forecast or acquire another sample? Theorem 4 gives a finite feasibility test. Failure supplies two physical flows ruling out that tolerance even for a nonlinear predictor.]

== What the predictor knows
The graph, constitutive parameters and frame are public. The observer also sees the tracer state, mixture momentum and spatial velocity differences throughout the experiment. The hidden information is the direction of each initial transverse velocity. Giving its sign would change the problem. The bounds describe uncertainty in observations within a specified class of flows.

#tbl((1fr,2.6fr),
  [*Rate count $n$*],[*$m$ noiseless samples at distinct positive times*],
  [$n <= m+1$],[Every linear target on the catalogue can be recovered exactly.],
  [$n=m+2$],[One pair gives sharp bounds for all linear targets at once.],
  [$n>m+2$],[A pair differs at all unsampled positive times.],
)

#linebreak-section(2)[Constituents and observations]

We work in nondimensional units on $RR^3$ for $t >= 0$. Index overlapping constituents by $d$ and use $e$ for a second constituent. Each has density $rho_d>0$, three-velocity $v_d$, positive effective pressure $P_d$, and constants $gamma_d > 1$, $L_d >= 0$, $q_d in RR$. Specific heat is one. Volume factors are fixed and absorbed into the state. Define physical pressure, internal and total energy per unit volume, temperature and specific entropy by
$ p_d = P_d - L_d, quad U_d=P_d/(gamma_d-1)+L_d+rho_d q_d, quad
  E_d=U_d+rho_d abs(v_d)^2/2, $
$ theta_d=P_d/((gamma_d-1)rho_d), quad s_d=ln P_d-gamma_d ln rho_d. $
Each phase obeys an isotropic stress law. Gas, liquid and dispersed isotropic solids can be represented by different parameters. There is no deformation tensor, mass transfer or free boundary.

== Forces and energy exchange
For a fixed symmetric array $k_(d e)>=0$ write $(cal(L) w)_d=sum_e k_(d e)(w_d-w_e)$. We use this same array for heat exchange. With $R=cal(L) v$, $J=cal(L) theta$ and $H_d=1/2 sum_e k_(d e) abs(v_d-v_e)^2$, the balance laws are
$ partial_t rho_d+nabla dot (rho_d v_d)&=0, \
  partial_t (rho_d v_d)+nabla dot (rho_d v_d ⊗ v_d + p_d I)&=-R_d, \
  partial_t E_d+nabla dot ((E_d+p_d)v_d)&=H_d-J_d-v_d dot R_d. $
The pairwise work identity $sum_d v_d dot R_d=sum_d H_d$ cancels the drag contribution to total mixture energy. The physical quantity to recover is
$ Q(x,t)=integral_0^t sum_d H_d (x,s) dif s. $
At positive temperatures the entropy current of each constituent has source $(H_d-J_d)/theta_d$. The sum is nonnegative since the exchange part is $sum_(d,e) k_(d e)(theta_d-theta_e)^2/(2 theta_d theta_e)$. The constructed solutions have strictly positive production at every finite time.

== The observation protocol
A rule receives a vector $y$ and the following exact auxiliary data, collectively $S$. Providing complete histories, even after a forecast time, makes the lower bound unusually strong.

#tbl((1.1fr,2.8fr),
  [*When*],[*Observed without error at all positions*],
  [Initial time],[Each $rho_d$, $P_d$, $theta_d$ and $abs(v_d)^2$.],
  [All times],[Each $E_d$, the full state of a designated tracer, and $sum_d rho_d v_d$.],
  [All times],[Each $v_d (x,t)-v_d (x',t)$ for arbitrary $x,x'$. This includes all spatial derivatives available by differentiation.],
)
#caption[Table 1.][Equality of $S$ is required within an adversarial pair. The value of $S$ may vary from pair to pair.]

An ordinary reading is $Q(0,t_j)$ up to absolute error $epsilon_j$. More generally we allow an affine combination of heat samples, followed by one error of size at most $epsilon_j$. In that protocol the rule sees the filter outputs. It has no access to the raw samples inside the filters. All schedules are fixed in advance.

== Scaling of the error
We normalize the initial energy of the transverse motion to one. A radius of $1/224$ then refers to a fraction of this initial energy. It is an absolute error. Dividing it by a very small heat signal need not give a useful relative bound.

#linebreak-section(3)[Why a spectrum appears]

#lead[Theorem 1. Local relaxation.][Let $m_d>0$ be constant masses and let $k$ be any fixed symmetric nonnegative array. For $m_d v'_d=-R_d$ in any finite velocity dimension, there exist rates $lambda_i >= 0$ depending only on masses and graph, and weights $w_i >= 0$ depending on the initial velocities, such that
$ Q(t) = K(0)-K(t)=sum_i w_i (1-e^(-2 lambda_i t)), quad sum_i w_i=K(0), $
where $K=sum_d m_d abs(v_d)^2/2$. No connectivity or eigenvalue simplicity is required.]

#proof[Set $D="diag"(m_d^(-1/2))$. The transformed velocity $D^(-1)v$ evolves by the symmetric operator $-D cal(L) D$. Its negative is positive semidefinite by the pairwise work identity. Project each transformed component onto an orthonormal basis of eigenvectors, solve each scalar equation and use Parseval's identity. Each $w_i$ is half the squared norm of one projected initial velocity. Differentiate $K$ and integrate to obtain the first equality. A zero rate contributes no heat.]

== Deriving the relaxation from the PDE
Use spatial coordinates $(x_1,x_2,x_3)$ and a constant $b$. Assume the density and velocity geometry
$ rho_d = 1, quad v_d (x,t) = (B(x_3), z_d (t),0), quad B(x_3) = b+sin x_3. $
The fields have three velocity components and solve equations on all three spatial coordinates. They have a single direction of spatial variation in velocity. The geometry is a restriction. Neither the transverse time evolution nor the pressure distribution has been specified.

#lead[Proposition 2. Rigidity.][Any classical solution in this geometry satisfies $z'=-cal(L) z$. The accumulated heat is uniform in space and equals
$ Q(t) = 1/2 sum_d z_d (0)^2 - 1/2 sum_d z_d (t)^2. $]

#proof[The time flux in the second momentum equation is $z_d$. Its differentiability follows from that balance law's coordinate derivatives. The other terms give
$ partial_(x_2) P_d (x,t) = -(cal(L) z)_d (t)-z'_d (t). $
For fixed time the right side is constant. A positive differentiable function on the whole real line with constant derivative must have derivative zero. Otherwise it takes a nonpositive value in one direction. This proves the ODE. The common first component is constant in time at each location and cancels from the energy drop in Theorem 1. Uniqueness of $z$ for a prescribed signed initial vector follows by projection onto the same eigenbasis.]

This step uses an unbounded line. In a bounded vessel a pressure gradient could drive a different transverse flow. Nor does the local spectral theorem by itself eliminate transport from a general Euler solution.

== Observable vorticity
The second component of $nabla times v_d$ is $cos x_3$, equal to one at the origin. This shear provides a common vortical background. It does not contain an interacting shock. The ambiguity here persists for constant linear resistance with a unique signed velocity evolution.

The subspace in the next section constrains only the initial transverse motion. Within the velocity geometry, the entire subsequent time law follows from momentum balance. This separation prevents an upper bound from assuming the calorimeter response it is meant to establish.


#linebreak-section(4)[A fixed graph and its initial states]

Let $I$ be a set of $n>=1$ modes with given $lambda_i>0$. Introduce a tracer $star$ and four constituents for each ordered pair $(i,j) in I^2$, labelled by $(i,j,s,tau)$ with $s,tau in {-1,+1}$. There are $N=4n^2+1$ constituents. Put $mu=min(1,min_i lambda_i)$. All pairs have background weight $mu/N$. In each block add
$ (lambda_i-mu)/2 " on edges flipping "s, quad
  (lambda_j-mu)/2 " on edges flipping "tau. $
The array is symmetric and strictly positive. The diagonal entries make no contribution. The graph is chosen once, before the observation times, the realization of the velocity field, the target and the noise bounds. The catalogue lists the rates used by the initial subspace. The graph can have other eigenvalues that play no role here.

#{
  set text(size:10pt)
  box(width:100%,height:141pt)[
    #let node(x,y,a)=place(top+left,dx:x - 19pt,dy:y - 9pt,box(width:38pt,height:18pt,fill:white,stroke:.65pt+ink,radius:4pt,align(center+horizon,a)))
    #for (x,y) in ((43,30),(43,109),(173,30),(173,109)){
      place(top+left,line(start:(108pt,69.5pt),end:(x*1pt,y*1pt),stroke:.6pt+rule))
    }
    #for y in (30pt,109pt){place(top+left,line(start:(43pt,y),end:(173pt,y),stroke:1.6pt+teal))}
    #for x in (43pt,173pt){place(top+left,line(start:(x,30pt),end:(x,109pt),stroke:1.6pt+rust))}
    #node(43pt,30pt,[$(+,+)$])
    #node(173pt,30pt,[$(-,+)$])
    #node(43pt,109pt,[$(+,-)$])
    #node(173pt,109pt,[$(-,-)$])
    #node(108pt,69.5pt,[$star$])
    #place(top+left,dx:241pt,dy:13pt,head[One ordered pair $(i,j)$])
    #place(top+left,dx:241pt,dy:39pt,text(fill:teal)[Horizontal edges transport the $s$ sign.])
    #place(top+left,dx:241pt,dy:61pt,text(fill:rust)[Vertical edges transport the $tau$ sign.])
    #place(top+left,dx:241pt,dy:85pt,box(width:193pt)[The tracer is shared by all blocks. Grey lines show a subset of the background edges.])
  ]
}
#caption[Figure 2.][A sign change across a horizontal edge doubles the horizontal mode, while the vertical mode cancels in that difference. The roles reverse on vertical edges.]

== Full initial subspace
For arbitrary real arrays $a,c$ set $z_star (0)=0$ and $z_(i j s tau) (0)=s a_(i j)+tau c_(i j)$. The mode energies are
$ w_i = 2 sum_j (a_(i j)^2+c_(j i)^2), quad sum_i w_i=1. $
This normalization fixes the transverse kinetic energy and permits superposition of both signs on every block. It is the only constraint on the two arrays.

The background Laplacian acts by $mu$ on zero-sum vectors. The horizontal correction adds $lambda_i-mu$ to the first sign mode and zero to the second. Thus by Proposition 2,
$ z_(i j s tau) (t) = s a_(i j) e^(-lambda_i t) + tau c_(i j) e^(-lambda_j t), quad z_star (t)=0. $
Summing squares over a block cancels the cross term. Every solution with this initial subspace and the stated geometry has
$ Q(t)=sum_i w_i psi_i (t), quad psi_i (t)=1-e^(-2 lambda_i t). $
The $n$ rates describe $2 n^2$ independent initial amplitudes before normalization. The number of required samples will scale with the number of distinct rates, even though the number of hidden amplitudes grows quadratically.

== Two classes with the same optimal radius
The larger class requires the pointwise balances, geometry and normalized initial subspace. In particular, it imposes no temperature profile. The smaller class also requires weak balance, strict entropy production, unit second curl component at the origin and a prescribed tracer Mach number there. Section 5 constructs all witnesses inside the smaller class. Section 6 bounds the error over the larger class.

#linebreak-section(5)[Identical auxiliary data for any pair]

#lead[Theorem 3. Simultaneous realization.][Fix the catalogue, graph and constituent parameters. For any two probability vectors $p,q$ on $I$ and any $M>=0$, there are two global solutions in the smaller class with identical $S$ and respective heat histories $sum_i p_i psi_i$ and $sum_i q_i psi_i$.]

#proof[First construct a solution for any permitted pair of arrays in Section 4. Put
$ theta_d (t)=2-z_d (t)^2/2, quad
  P_d (t)=(gamma_d-1)theta_d (t), quad
  b=M sqrt(2 gamma_star (gamma_star-1)). $
The squared transverse velocity of any constituent is bounded by twice the sum of squares of the two block amplitudes, hence by one. Thus $theta_d>=3/2$. At the origin the tracer has velocity $(b,0,0)$ and sound speed $sqrt(2 gamma_star (gamma_star-1))$, so its laboratory Mach number is $M$ for every time. This is a pointwise quantifier in a specified frame.

Spatial transport has zero divergence. Mass balance follows, and momentum reduces to Proposition 2. For each constituent,
$ E_d=2+L_d+q_d+B^2/2, quad
  H_d=v_d dot R_d - 1/2 (cal(L) abs(v)^2)_d. $
Because the exchange array equals the drag array and the temperature is chosen as above, $J_d=-1/2 (cal(L) abs(v)^2)_d$. The energy source vanishes separately at every vertex. Total energy can stay stationary in the presence of strictly positive drag heat.

The transverse energy $sum_i w_i e^(-2 lambda_i t)$ stays positive at finite times. At least one constituent therefore differs from the tracer and their edge is active. Section 2 gives strict total entropy production. The field and its flux derivatives are continuous. Integration by parts against compactly supported $C^1$ tests inside $t>0$ gives the weak balances for mass, three momenta, energy and entropy of every constituent.

For the pair of histories choose the same nonnegative matrix
$ W_(i j)=sqrt(p_i q_j/2). $
Use $(a,c)=(W,0)$ in the first experiment and $(0,W)$ in the second. The row sums of $2W_(i j)^2$ equal $p_i$ and the column sums equal $q_j$. Initial speeds and temperatures agree pointwise since $s^2=tau^2=1$. The tracer is identical, all transverse velocities sum to zero and every spatial velocity difference is determined by $B$. The energy formula supplies the remaining equality in Table 1.]

#tbl((1.85fr,1fr,1fr),
  [*One block with amplitude $W$*],[*First flow*],[*Second flow*],
  [Initial slips in vertex order],[$(+,+,-,-) W$],[$(+,-,+,-) W$],
  [Energy left at time $t$],[$2 W^2 e^(-2 lambda_i t)$],[$2 W^2 e^(-2 lambda_j t)$],
)
#caption[Sign pattern.][Order the vertices by $(s,tau)=(+,+),(+,-),(-,+),(-,-)$. The initial energy is $2W^2$ in each flow.]

== Identifiability with a unique forward evolution
The two experiments can start from different signed velocities. There is no conflict with uniqueness of the relaxation law. The product matrix converts two different modal energy distributions into a pair of admissible initial sign patterns that have the same magnitude at every labelled vertex. A common value of $S$ for *all* possible distributions is unnecessary.

#linebreak-section(6)[The smallest possible worst-case error]

Let $A$ be an $m times n$ real matrix, $f in RR^n$ and $epsilon_j>=0$. Suppose on the history with mode energies $p$ the ideal outputs are $A p$ and the scalar target is $f dot p$. We observe $abs(y_j-(A p)_j)<=epsilon_j$. Direct calorimetry uses $A_(j i)=psi_i (t_j)$ and $f_i=psi_i (T)$. A predictor may be any function of $(S,y)$.

#lead[Theorem 4. Two exact certificates.][For either class the smallest uniform absolute error equals
$ R_star &= 1/2 max_(p,q) abs(f dot (p-q)) \
    &= min_(a,b) (max_i abs(f_i-a-sum_j b_j A_(j i))+sum_j abs(b_j)epsilon_j). $
The maximum is over probabilities $p,q$ with $abs((A(p-q))_j)<=2 epsilon_j$. The minimum is over one scalar $a$ and a vector $b in RR^m$. Both extrema are attained. The affine rule $a+b dot y$ attains the minimum without using $S$.]

#proof[The feasible pairs form a nonempty compact set. For any such pair use Theorem 3 and the common reading $y=A(p+q)/2$. A single output cannot be closer than half the target separation to both targets. This proves the first expression is a lower bound. Averaging the per-mode residual against $p$ and applying the triangle inequality to the noise proves the second expression is an upper bound.

For equality suppose the pairwise half gap is at most $r>=0$. On the subspace of $(w,u)$ satisfying
$ sum_i w_i=0, quad (A w)_j=epsilon_j u_j, $
consider the functional $f dot w$. It is dominated by $r max(norm(w)_1,norm(u)_infinity)$. Indeed set $s=max(norm(w)_1,norm(u)_infinity)$. When $s>0$, scale the positive and negative parts of $w$ by $2/s$, padding both with the same missing mass. The resulting probabilities differ by $(2w)/s$ and their measurement gap is within the allowed double tolerance. When $s=0$ the functional vanishes.

Extend to a functional $c dot w + d dot u$ on the product space with the same domination. Testing a coordinate of maximal $abs(c_i)$ and the signs of $d$ gives $norm(c)_infinity+norm(d)_1<=r$. The difference from $f dot w$ vanishes on the constraint kernel. It factors through the constraints, yielding
$ c_i=f_i-a-sum_j b_j A_(j i), quad d_j=b_j epsilon_j. $
This gives the required upper certificate at the attained lower bound. No division by a sensor tolerance is needed.]

== What a failed tolerance means
If a proposed radius falls below $R_star$, the maximizing pair gives two possible PDE fields, the same auxiliary data and a common noisy reading. Even an estimator that knows the graph and the exact constitutive law must fail on at least one. This statement also covers zero tolerances, duplicate sensors and an empty observation list.

== How to check an answer
A proposed affine rule needs one residual test per rate. For a lower certificate, check nonnegativity and normalization of the two spectra, the double error bars and the target gap. If the rule attains half that gap, both certificates can be checked in $O(n(m+1))$ arithmetic operations. This count excludes discovery of the witnesses and the bit cost of rational arithmetic.


#linebreak-section(7)[The exact sampling threshold]

Assume distinct rates and distinct positive sample times. The rates are known. The unknowns relevant to the heat signal reduce to the modal energies. Consider first exact measurements of cumulative heat, before adding filters.

#lead[Theorem 5. Irregular samples.][For a positive target time $T$ outside the sample set, exact prediction is possible if and only if $m>=n-1$. If $m<=n-2$, two flows agree on $S$ and every sample but differ at *every* other positive time. At $m=n-2$ one such pair attains the worst possible diameter simultaneously for every linear functional of the modal energies.]

#proof[Suppose the real vector $w$ has zero sum and gives zero at all $m$ observations. Then
$ F(t) = sum_i w_i e^(-2 lambda_i t) $
vanishes at $0$ and at the sample times. A nontrivial sum of $n$ distinct real exponentials has fewer than $n$ distinct zeros. To see this, divide by one exponential and differentiate. The derivative has at most $n-1$ terms and a zero strictly between each consecutive pair of zeros. By induction its coefficients vanish if $F$ has at least $n$ zeros. The constant in the normalized sum then vanishes too.

Consequently, when $m>=n-1$ each $f$ is a linear combination of the all-ones vector and the rows of $A$. An affine rule in the heat samples recovers $f dot p$ exactly. When $m=n-2$, choose a nonzero vector $w$ annihilated by the augmented matrix. Scale it to $norm(w)_1=2$. Its positive and negative parts are probabilities $p,q$.

Appending any new positive time gives full column rank by the previous argument. Therefore $Q_p (T)-Q_q (T)$ cannot vanish at any unsampled positive $T$. The kernel before the extra sample is one-dimensional. Every difference of feasible probabilities is a multiple of $w$ with multiplier of magnitude at most one. The same $p,q$ therefore maximize all absolute linear target gaps. For more modes one can use any $m+2$ and pad with zeros. Apply Theorem 3 to lift the pair to actual flows.]

== From calibration samples to general inverse problems
#lead[Corollary 6. Universality.][Fix the graph and $n-1$ distinct positive calibration times. For every finite real matrix $A$ with $n$ columns and target $f$, one can build affine filters of those same calorimeter readings that realize the rows of $A$ and the target. The minimax risk with errors added to the filter outputs is exactly Theorem 4's value.]

In particular a linear estimation problem on a polytope with vertices $v_i$ reduces to this setting by writing the unknown as $sum_i p_i v_i$ and evaluating the observations and target on the vertices. The representation need not be unique. This corollary concerns information content. Closely spaced calibration times can amplify raw measurement error, so algebraic recoverability alone gives no conditioning guarantee.

== Why one extra sample can matter
At $n=m+2$ even a predictor specialized to a single new positive time has strictly positive worst-case error. Adding any other distinct positive sample kills the last ambiguous direction. In the absence of noise it then fixes *all* future linear targets, with no requirement that the additional sample be near the requested time. This is a statement about exact data at known rates. It does not estimate the rates themselves.

#linebreak-section(8)[A closed formula on a rate grid]

Take $n=m+2$ and $lambda_i=a+i h$ for $i=0,...,m+1$ with $a,h>0$. Write $x(t)=e^(-2 h t)$, $x_j=x(t_j)$ and $z=x(T)$. For a probability vector $p$ set $P(X)=sum_i p_i X^i$. Then $1-Q_p (t)=e^(-2a t) P(x(t))$.

#lead[Theorem 7. Exact radius at the threshold.][For distinct positive sampling times with noiseless measurements and every $T>=0$ the smallest uniform error in predicting the heat is
$ R(T)= (e^(-2a T)(1-z))/2 product_(j=1)^m abs((x_j-z)/(1+x_j)). $
It is zero at the samples and at time zero, and strictly positive at every other finite positive time.]

#proof[Start with two probability polynomials $P=1$ and $Q=X$. For each new node $u=x_j$ replace them simultaneously by
$ P'=(u P+X Q)/(1+u), quad Q'=(u Q+X P)/(1+u). $
Coefficients stay nonnegative and evaluation at one gives one. After $m$ updates their difference is
$ D(X)=(1-X) product_(j=1)^m (x_j-X)/(1+x_j), quad D(-1)=2. $
This pair matches all observations and gives twice the stated radius. For any other matching pair let $F$ denote the difference of its probability polynomials. The polynomial $2F-F(-1)D$ has degree at most $m+1$ and vanishes at $1,-1,x_1,...,x_m$. Hence it is zero. As $abs(F(-1))<=2$, the constructed pair attains the largest gap for every $z$.]

== An explicit estimator
Interpolate $P$ on $1,-1,x_1,...,x_m$. All values are given by the data except $P(-1)$, which lies in $[-1,1]$. Set it to zero. The omitted Lagrange basis function is $D/2$. Evaluating the resulting polynomial at $z$ and converting back to heat therefore attains the radius. For two readings at $x_1=3/4,x_2=1/2$, with $a=h=1/2$ and $z=1/4$, the rule becomes
$ hat(Q)=69/224 - 5/7 y_1 + 5/4 y_2. $
Its worst-case witnesses, ordered from lowest to highest rate, are
$ p=(0,13/21,0,8/21), quad q=(1/7,0,6/7,0). $
Use these weights in the square-root matrix of Section 5. A single fixed graph with 65 constituents now gives the two solutions of Figure 1.

== Sampling near a forecast
For fixed $z$ and a sample earlier than the forecast, $x_j>z$. The factor $(x_j-z)/(1+x_j)$ increases with $x_j$. Moving that sample later, while keeping the times distinct and before $T$, strictly improves the noiseless radius. With noise the coefficients of interpolation also matter. Section 9 optimizes both parts of the certificate. The product law assumes distinct positive sampling times. Two identical noiseless readings provide just one constraint, so substituting duplicate nodes into the formula would give an unjustified guarantee.

#linebreak-section(9)[An exact calculation with noisy data]

Keep the same four rates and times. The middle column below gives the best guarantee chosen before the measurements arrive. The right column fixes $y=(17/32,23/28)$ first. Each radius is half a range of possible heat values.

#tbl((1.15fr,1.28fr,1.49fr),
  [*Error per sample*],[*Uniform radius*],[*Radius at this reading*],
  [Zero],[$1/224$],[$1/224$],
  [$1/100$],[$49/2080$],[$1219/72800$],
)
#caption[Table 2.][The target is $Q(ln 4)$. The noisy conditional radius is about 29 percent smaller than the noisy uniform radius. Both permit the full auxiliary record in the worst case.]

== Before measurements
At noise level $1/100$ the optimal affine rule is
$ hat(Q)=11/32-7/13 y_1 + 57/52 y_2. $
The pair $p=(0,1,0,0)$ and $q=(397/975,0,458/975,8/65)$ can both report $(179/400,37/50)$. They give endpoint heats $15/16$ and $463/520$. Their difference is $49/1040$. Checking the four inequalities of Theorem 4 supplies the matching upper bound. Reusing the noiseless rule instead would give a larger uniform error of $1/224+(5/7+5/4)/100$.

== After measurements
Let $cal(P)_y$ be the probabilities satisfying the measurement bounds. Maximize and minimize $f dot p$ over $cal(P)_y$. Each attained endpoint comes with its own witness. For a candidate upper bound $U$ it suffices to exhibit $b$ with
$ f_i-U <= sum_j b_j (A_(j i)-y_j) - sum_j abs(b_j)epsilon_j quad "for every "i. $
Averaging against a feasible $p$ bounds the right side by zero. Replace $f_i-U$ by $L-f_i$ to check a lower bound $L$. Theorem 3 realizes the two witnesses with the same auxiliary data. Therefore the midpoint minimizes the error at this fixed $y$ in the worst case over admissible side records. For the noisy right-hand column in Table 2 one obtains
$ [L,U]=[13607/14560,5421/5600], quad "midpoint"=34627/36400. $

== A reading that falsifies the model
If the right side of the inequality is strictly positive at every vertex for one vector $b$, the measurement box contains no feasible prediction. At $y=(1/2,9/16)$ with errors $1/100$, the vector $(-9373/7533,1684/2511)$ gives minimum margin $1/256$. The program reports incompatibility. This diagnostic does not determine whether the failure originated in the measurements, the catalogue or the model assumptions.

== Numerical implementation
The linear programs use exact rational arithmetic. To obtain a feasible origin for the conditional program, allow mass $s=sum_i p_i<=1$ and require $abs((A p)_j-s y_j)<=s epsilon_j$. A positive-mass feasible point rescales to a probability. Maximizing $sum_i (1 plus.minus f_i)p_i$ in the two runs forces unit mass whenever feasible, since the finite-time heat responses lie in $[0,1)$.


#linebreak-section(10)[Using the two flows to check a solver]

The analytic solutions allow a direct source-term test. Use `examples/thermal_fields.py` to convert a feasible JSON certificate into a CSV file. Each row fixes an endpoint, a time, a height and a labelled constituent. The endpoint names refer to the ordering at the chosen forecast time. The order can reverse at other times.

== Computing the fields without a dense matrix
For this exporter $lambda_i=(i+1)/2$. All constituents use $gamma=7/5$, $L=q=0$ and unit density and heat capacity. A block with signs $(s,tau)$ has initial slips $s W_(i j)$ and $tau W_(i j)$ in the two flows. At coordinate $x=e^(-t)$, decay multiplies these values by $x^((i+1)/2)$ and $x^((j+1)/2)$ respectively.

Let the bar denote the mean over the $N$ vertices. Apply the uniform background of Section 4 by its moments. For example, its contributions to resistance along the transverse direction, heat and exchange are
$ R_(d,2)^0=mu(z_d-overline(z)), quad
  H_d^0=mu/2 (z_d^2-2z_d overline(z)+overline(z^2)), quad
  J_d^0=mu(theta_d-overline(theta)). $
Then add the two sign-flip corrections at each nontracer vertex. Computing one snapshot takes linear work in the vertex count, although every pair is coupled. Column `cumulative_mixture_heat` repeats a single mixture quantity on each row at a given position, time and endpoint. Do not sum it over the vertex labels.

== Numerical cross-check
The binary64 regression uses both endpoints of the first three cases in Section 9 and a one-mode case. Each is evaluated at the origin at $x=1,3/4,1/2,1/4$ for tracer Mach numbers $0,10^(-8),1,10,10^6$. A final 12-mode case at $M=3$ has 577 vertices. The test independently enumerates all pairs in the Mach-one cases and in the final case.

#tbl((2.45fr,1.18fr),
  [*Quantity compared over 81 pairs of snapshots*],[*Largest absolute discrepancy*],
  [Transverse momentum, $z'_d+R_(d,2)$],[$0$],
  [Energy, $J_d+z_d R_(d,2)-H_d$],[$1.95 times 10^(-16)$],
  [Kinetic drop vs. rational cumulative heat],[$2.23 times 10^(-16)$],
  [Sum of $H_d$ vs. rational heat derivative],[$4.45 times 10^(-16)$],
)
#caption[Table 3.][Observed maxima rounded upward to three significant digits on one host. Reproduce with `python3 examples/check_thermal_fields.py`. The rational derivative is $sum_i (i+1) w_i x^(i+1)$.]

== Reproducing the four-rate pair
From the research directory run the following commands. The CSV contains 1,040 vertex records, covering two solutions, four times and two heights.
#tight[
```sh
python3 examples/thermal.py --samples 3/4 1/2 --target 1/4 > pair.json
python3 examples/thermal_fields.py pair.json --mach 2 --heights 0 1 > fields.csv
```
]

These numbers test source evaluation and the supplied labels. The large Mach number stresses the imposed common velocity. It does not make the relative slip hypersonic. An all-Mach transport code would still need tests for fluxes, time stepping, pressure recovery, discontinuities and mesh error. The reference-free minimax results use the graph, observation model and admissible class. The numerical regression uses the analytic states as a separate check.

#linebreak-section(11)[Relation to prior work and verification]

Multi-velocity Euler mixtures with different constituent temperatures provide a precedent for the balance-law setting \[1\]. Laibe and Price \[2\] treat drag with several dust species, including a matrix relaxation problem. Inverse spectral constructions for weighted Laplacians are studied in \[3\]. Here the full graph spectrum need not be prescribed. The required eigenvectors carry two independent signs at the same vertices.

Bounded-error optimal recovery \[4\] and simultaneous extremizers in moment spaces \[5\] are established subjects. In particular, independence of an extremal representation from a target function has precedents under Chebyshev-system hypotheses. Our finite catalogue at one missing sample leaves a single direction of ambiguity. The transfer to Euler calorimetry requires realizing both extremizers on one graph while retaining every quantity in Table 1. We make no priority claim for the component arguments or for their combined formalization.

== Reproducibility
Use the #mono[research] directory in the KASUMI repository. The files listed below have prefix #mono[Thermal] under #mono[proofs/formal]. The article’s transitive closure contains 42 modules and 373 named source results. Lean 4.19.0 audited all dependencies and replayed 792 proof declarations including generated ones. The only reported axioms are propositional extensionality, classical choice and quotient soundness.

#tbl((1.7fr,2.2fr),
  [*Mathematical claim*],[*Modules and principal declarations*],
  [Relaxation and rigidity],[Operator, Rigidity · #mono[mass_spectral, forced]],
  [Strong and weak balances],[Flow, Weak · #mono[classical, entropy, weak]],
  [Fixed graph and witnesses],[Graph, Modes, Twins · #mono[design, representation, twins]],
  [Sharp risk and realization],[Dual, Risk, Recovery · #mono[duality, attained, saddle]],
  [Arbitrary times and targets],[Rolle, Threshold, Universal, Main · #mono[universal, threshold, simultaneous, physical]],
  [Grid and examples],[Grid, Universal · #mono[sharp, closed_form]],
)
#caption[Table 4.][The full map is in #mono[records/thermal/claims.tsv]. The examples are checked separately from these counts.]

Run #mono[python3 verify.py thermal --keep] and then #mono[python3 examples/replay_thermal.py]. The second command generates and checks four concrete Lean theorems, including the incompatible data case. The Python optimizer, the software translating data to theorem statements, plotting and model validity remain outside these proofs. Inspect the generated statements against the intended inputs.

== References
#tight[
#ref(1)[D. Madjarević, M. Pavić-Čolić and S. Simić. #link("https://doi.org/10.3390/sym13060955")[Shock structure and relaxation in the multi-component mixture of Euler fluids]. _Symmetry_ 13, 955 (2021).]
#ref(2)[G. Laibe and D. J. Price. #link("https://arxiv.org/abs/1407.3569")[Dust and gas mixtures with multiple grain species, a one-fluid approach]. arXiv 1407.3569 (2014).]
#ref(3)[K. Devriendt, R. Lambiotte and P. Van Mieghem. #link("https://arxiv.org/abs/1909.11282")[Constructing Laplacian matrices with Soules vectors]. arXiv 1909.11282 (2019).]
#ref(4)[M. Ettehad and S. Foucart. #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery, dealing with observation errors]. arXiv 2004.00192 (2020).]
#ref(5)[H. Dette and K. Schorning. #link("https://arxiv.org/abs/1306.4872")[Complete classes of designs for nonlinear regression models and principal representations of moment spaces]. _Annals of Statistics_ 41 (2013), Lemma 2.1.]
]
