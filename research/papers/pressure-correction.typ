#import "style.typ": *
#show: paper.with(
  id:"WP 11",
  title:"Certifying the sign of pressure work errors from stored face fluxes",
  short:"Signed work in a pressure correction",
  date:"27 December 2026",
)
#let tgrid(cols, ..cells) = tight(table(columns:cols, inset:(x:4.8pt,y:4.2pt), ..cells))
#let diag = math.op("diag")
#let ker = math.op("ker")
#let im = math.op("im")
#let rank = math.op("rank")

#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
A pressure solve can satisfy continuity exactly while the work computed from its saved fluxes errs in either direction. We characterize this ambiguity on a finite weighted graph, bound the signed error without a reference pressure, and allow storage to vary along a real interval. For rational data, we prove that a rational maximum always has a rational maximizer, even when the pressure matrix loses rank at the endpoints. This gives a terminating comparison with any rational threshold and a certificate of $2|V|+1$ rational numbers. Lean checks the algebra, the exact search and the certificate criterion. Separate three-dimensional grid experiments measure the cost of solving and checking one pressure step. Changing the Fourier implementation changed 31 of 111 certified signs. Direct integer differences of the stored energies let us infer all 111 new signs from the original enclosures.
]
#mini[Keywords #h(5pt) Pressure correction · A posteriori bounds · Krylov spaces · Rational search · Lean]

= 1#h(.65em)A missed sign change

Take two cells with one unit-conductance face. Let the predicted flux be $2$, the saved flux $1/2$, the saved pressure $(-2/3,2/3)$ and storage $2t I$ for $0<=t<=1$. The exact pressure can be taken as $(-1,1)/(1+t)$. The error in the recorded drop of quadratic energy, defined in §5, is
$ F(t)=15/8-(8t)/9-2/(1+t). $
Both endpoints suggest the drop is underestimated. Halfway along the path it is overestimated.

#let signedplot = {
  let x(t) = 34pt + 278pt*t
  let y(v) = 60pt - 380pt*v
  let f(t) = 15/8-8*t/9-2/(1+t)
  let c(t) = (x(t),y(f(t)))
  set text(size:9pt)
  box(width:100%,height:128pt)[
    #for (t,tag) in ((0,[0]),(.5,[$1/2$]),(1,[1])) {
      place(top+left,line(start:(x(t),19pt),end:(x(t),111pt),stroke:.39pt+rule))
      place(top+left,dx:x(t)-3pt,dy:115pt,text(fill:grey,tag))
    }
    #place(top+left,line(start:(x(0),y(0)),end:(x(1),y(0)),stroke:.65pt+grey))
    #place(top+left,dx:0pt,dy:56pt,text(fill:grey,[$F=0$]))
    #place(top+left,dx:322pt,dy:114pt,text(fill:grey,[$t$]))
    #place(top+left,curve(curve.move(c(0)),..range(1,121).map(j=>curve.line(c(j/120))),stroke:1.55pt+teal))
    #for (t,col) in ((0,rust),(.5,teal),(1,rust)) {
      place(top+left,dx:x(t)-2.6pt,dy:y(f(t))-2.6pt,circle(radius:2.6pt,fill:col))
    }
    #place(top+left,dx:46pt,dy:95pt,text(fill:rust,[−1/8]))
    #place(top+left,dx:161pt,dy:8pt,text(fill:teal,[7/72]))
    #place(top+left,dx:272pt,dy:74pt,text(fill:rust,[−1/72]))
    #place(top+left,dx:334pt,dy:25pt,box(width:103pt)[
      #set par(justify:false,leading:4.3pt)
      #head[Fixed saved state] \
      Only storage changes. Each point compares the same stored fields to its own exact discrete correction.
    ])
  ]
}
#signedplot
#caption([Figure 1.])[The maximum lies at $t=1/2$. The pressure there is exact, but the saved flux differs from its constitutive value. The sign describes a work error. Assigning that energy to heat requires an additional physical law.]

#lead([Decision problem.])[
Fix a finite graph, positive face weights, predicted and saved fluxes, and a saved pressure. Interpolate nonnegative diagonal storage between two endpoints. If the input and threshold $tau$ are rational, can we determine whether the maximum signed error on the *real* interval is below, equal to or above $tau$?

Sections 7–10 give a finite algorithm. A verifier can check the answer from two pressure vectors and one parameter, without replaying the search.
]

Two questions motivate the construction. At a single coefficient value, how can a residual test distinguish an error in the solve from a discrepancy between the stored fields? Over a continuum of coefficients, how can the test terminate when the exact maximum equals the threshold? The first question admits estimates at any iterate. The second uses exact arithmetic on the fixed graph.

#linebreak-section(2,[Which part of a flow step is covered?])

A collocated scheme stores velocity and pressure at cell centers. The pressure difference used to correct a face must remain visible to the discrete continuity check. A centered derivative on an even periodic line annihilates alternating pressure values. Direct nearest-neighbor face differences detect them. This distinction motivates the cell-boundary treatment in C-ISMAC [1] and the velocity–pressure corrections of C-HSMAC [2, 3].

#slot([Prior results.])[
Ushijima, Okuyama and Nezu [3, §2.4, Eqs. 27–33] already relate the pressure residual to the updated divergence and tighten the inner tolerance. Motonishi and Ushijima [4, 5] study preconditioned BiCGSTAB. The reported factor of up to 15 in [5] concerns their own pressure computation on a $128^3$ grid with 16 threads. We have no matching run of their code.
]

== A frozen split step

Let $G$ take head minus tail on each oriented face, $B=G^T$, $W$ diagonal with positive face weights, $S$ diagonal with nonnegative cell storage. Write $C=W G$, $A=B C+S$. For a linear predictor $M$, interpolation $I$, cell pressure operator $K$, old velocity $v$, old pressure $p_0$ and known forcing $g$, consider
$
  M delta &=g-K p_0, quad & w &=v+delta+K p_0, \
  f^o &=I w-C p_0, quad & A phi &=B f^o-S p_0, \
  p &=p_0+phi, quad & f^c &=f^o-C phi .
$
The updated cell velocity is $v+delta-K phi$. The added storage generalizes the pressure equation. The incompressible constraint corresponds to $S=0$.

#lead([Proposition 1.])[
The split equations are equivalent in both directions to
$ M w = M(v+K p_0)+g-K p_0, quad A p=B I w. $
The velocities become $w-K p$ and $f^c=I w-C p$. At any increment, including a partially converged one,
$ B f^c-S p=B f^o-S p_0-A phi=B I w-A p. $
]

#proof[Substitute $p=p_0+phi$ and expand the linear maps. Conversely use $delta=w-v-K p_0$ and $phi=p-p_0$. The calculation allows a nonsymmetric $M$ and requires no commutation of $I K$ with $C$.]

The grid benchmarks start with the prescribed predictor flux $u=I w$. They time the pressure stage only. MICS additionally handles geometry and fluid forces [6]. The compressible method of Aoki et al. [7] evolves further conservation laws. A storage parameter alone provides neither of these capabilities.

== Including predictor error

Let $z$ be the exact predictor in the fused system, $a$ a solution of $A a=B I z$, and $q$ a solution of $A q=B I w$ for the computed $w$. Write $R=W^(-1)$ and $norm(x)_H^2=x^T H x$, allowing seminorms. Expansion and $A(q-a)=B I (w-z)$ give the identity
$
 norm(I w-C p-(I z-C a))_R^2 + norm(a-p)_S^2 + norm(q-a)_A^2
 = norm(I(w-z))_R^2+norm(q-p)_A^2 .
$
A row bound can replace the predictor term. Suppose $M=diag(m)-N$ with $m_i>sum_j |N_(i j)|$. If $eta>=0$ and the absolute predictor residual plus $|N|eta$ is bounded componentwise by $diag(m) eta$, then $|w-z|<=eta$. Indeed, a positive maximum of $|w-z|-eta$ would contradict that row's strict margin. Hence $norm(I(w-z))_R<=norm(|I|eta)_R$, with absolute values taken entrywise. Section 4 controls the other term. Here $f^c$ is reconstructed algebraically. A separate storage discrepancy enters next.

#linebreak-section(3,[Finite termination and its hypotheses])

Let $V$ be the finite set of cells, $E$ the finite set of oriented faces. The model permits several components, isolated cells, parallel edges and loops. The flux predictor $u$ and pressure equation are
$ b=B u, quad A=B W G+S, quad A q=b, quad f_*=u-C q. $
Here $B$ is the negative divergence for the adopted orientation. For any pressure $x$,
$ x^T A x=sum_(e in E) w_e (G x)_e^2+sum_(i in V) s_i x_i^2. $
A null vector is constant on each connected component and zero on any component with positive storage somewhere. Thus $b$ annihilates $ker A$. Symmetry gives $b in im A$. All solutions give the same $C q$, $S q$ and $f_*$. The pressure is unique precisely when every component contains a positive storage entry.

== The grade of the actual residual

For any initial pressure $p$, put $e=b-A p$, $cal(K)_0={0}$ and
$
 cal(K)_n=op("span"){e,A e,...,A^(n-1)e} quad (n>=1), quad
 k=dim (union_(n>=0) cal(K)_n).
$
Since $e in im A$, we have $k<=rank A<=|V|$. If all storage vanishes and $V$ is nonempty, $k<=|V|-1$. For a zero initial residual, $k=0$.

#lead([Theorem 2.])[
In exact arithmetic, ordinary conjugate gradients (CG) started at $p$, with a solved state held fixed, solves the equation after $n$ steps if and only if $n>=k$. For any loss $L$ with $L(0)=0$ and $L(r)>0$ for $r!=0$, the same criterion is equivalent to the conjunction of two statements. The minimum of $L(e-A x)$ over $x in cal(K)_n$ exists, and every minimizer solves $A(p+x)=b$.
]

#proof[Restrict $A$ to its range. This subspace is invariant and the restriction is positive definite. The first $k$ powers applied to $e$ are independent. A dependence would make the preceding span invariant and force all later powers into it. Thus a solution with $x in cal(K)_n$ and $n<k$ would give an impossible dependence. At $n=k$ the restriction to $cal(K)_k$ is invertible, so a zero residual is attainable. This proves the assertion for minimizers, including losses for which no minimizer need exist at earlier steps.

For CG let $r_0=e$, $d_0=e$. While $r_i!=0$, the standard recurrence is
$
 alpha_i &= (r_i^T r_i)/(d_i^T A d_i), quad
 x_(i+1)=x_i+alpha_i d_i, quad r_(i+1)=r_i-alpha_i A d_i, \
 beta_i &= (r_(i+1)^T r_(i+1))/(r_i^T r_i), quad d_(i+1)=r_(i+1)+beta_i d_i ,
$
with $x_0=0$ and pressure $p+x_i$. Suppose the earlier directions span $cal(K)_i$, are pairwise $A$-orthogonal and $r_i$ is orthogonal to that span. Then $d_i$ adds a nonzero orthogonal component and has positive curvature. For $j<i-1$, $A d_j$ belongs to $cal(K)_i$, so $d_i^T A d_j=0$. For $j=i-1$, use $A d_j=(r_j-r_i)/alpha_j$. The choice of $beta_j$ cancels the contribution $-r_i^T r_i/alpha_j$. Finally $r_i^T d_i=r_i^T r_i$, so $alpha_i$ makes the new residual orthogonal to all directions used. This proves the induction. At step $k$ the residual is orthogonal to $cal(K)_k$ and belongs to it, forcing it to vanish. All increments stay in the range, so the initial gauge does not affect the argument.]

The recurrence goes back to Hestenes and Stiefel [8]. Singular consistent CG and exact grade results have precedents [9, 10]. This statement does not extend the iteration count to arbitrary preconditioners, restarts, finite arithmetic or an arbitrary nonsymmetric predictor. Our reduced interface system in §11 uses restarted iterations.

#linebreak-section(4,[Bounds from independently stored fields])

Let $p,f$ be the actual pressure and face flux recovered from storage. Define three residuals by
$
 d=f-u+C p, quad r=B f-S p, quad e=b-A p=r-B d.
$
The vector $d$ tests the face update, $r$ tests continuity with storage, and $e$ tests the pressure equation. Even a fully recomputed $r$ can miss the term $B d$. A pair $(h,a)$ is admissible if $r=B h+S a$. One universal, possibly loose pair is $(f,-p)$.

#lead([Theorem 3.])[
For every admissible pair and any solution $q$, put $P=norm(d-h)_R^2+norm(a)_S^2$. Then
$ norm(q-p)_A^2+norm(f-h-f_*)_R^2+norm(p+a-q)_S^2=P. $
For every test pressure $v$ we have
$ V(v)=2v^T e-norm(v)_A^2 <= norm(q-p)_A^2 <= P. $
All inputs to $V(v)$ and $P$ are available without $q$.
]

#proof[Use the product seminorm with weights $(R,S)$. Put $D x=(C x,x)$, $X=(h-d,a)$ and $Z=D(q-p)$. Then
$ ⟨ X,D x ⟩=x^T (B(h-d)+S a)=x^T e=⟨ Z,D x ⟩. $
Consequently $X-Z$ is orthogonal to every $D x$. Expanding $norm(X)^2$ gives the first identity. Completing the square gives $norm(q-p)_A^2-V(v)=norm(q-p-v)_A^2$.]

== Two direct bounds for the saved flux

The same orthogonality gives the hypercircle equality
$ 4 norm(Z-(X+D v)/2)^2=norm(X-D v)^2=P-V(v). $
For $y=f-f_*=d+C(q-p)$, projection onto its face coordinates yields
$ norm(y-(d+h+C v)/2)_R <= sqrt(P-V(v))/2. $
Alternatively expand the equality at $v=0$ to obtain
$
 norm(y)_R^2+norm(y-d-h)_R^2+2 norm(q-p-a/2)_S^2
 =norm(d)_R^2+norm(h)_R^2+norm(a)_S^2/2.
$
Dropping the last two terms on the left gives a bound from three sums of squares. Both estimates remain valid at zero storage. They address the saved flux, which can differ from the one reconstructed from $p$.

== Reusing two admissible pairs

If their squared costs are bounded by $U_0,U_1$ and their squared product distance is at least $L$, their convex mixture with weight $beta in [0,1]$ costs at most
$ P_beta=(1-beta)U_0+beta U_1-beta(1-beta)L. $
This follows by expanding the square. For $L>0$ minimize at $(U_0+L-U_1)/(2L)$ clipped to the unit interval. For $L=0$ use the better endpoint. The minimum improves strictly on both bounds exactly when $|U_0-U_1|<L$. Section 6 constructs the pair from integer rows.

Prager and Synge [11] gave the classical geometric argument. Anjam and Pauly [12] treat mixed approximations. Xu and Zikatanov [13] derive graph hypercircle bounds. Hu, Wu and Zikatanov [14] use a spanning tree and its cycle space. The two saved arrays here require separate accounting of constitutive and continuity defects.

#linebreak-section(5,[What continuity cannot tell us])

Define the pressure potential, the measured work and their signed difference by
$
 Phi(x) &= b^T x - norm(x)_A^2/2, \
 hat(Phi) &= (norm(u)_R^2-norm(f)_R^2-norm(p)_S^2)/2, quad F=hat(Phi)-Phi(q).
$
For an exact solution $q$, $Phi(q)=b^T q/2$ is the drop obtained from $(q,f_*)$. Positive $F$ means the recorded drop is too large. Neither its sign nor the sign of a numerical dissipation term determines how much thermal energy enters each material.

#lead([Theorem 4.])[
Put $ell=-f^T R d$ and $Gamma=norm(q-p)_A^2/2$. Then
$ F=ell+norm(d)_R^2/2-Gamma. $
If $norm(d)_R^2<=D_2$, $2 Gamma<=U$ and $Gamma>=g$, then
$ ell-U/2 <= F <= ell+D_2/2-g. $
In particular $d=0$ forces $F<=0$. A positive lower bound certifies an overestimate even if the two nonnegative corrections have not been evaluated exactly.
]

#proof[Complete the square to find $Phi(q)-Phi(p)=Gamma$. Replacing $u-C p=f-d$ by $f$ changes the apparent drop by $-f^T R d+norm(d)_R^2/2$. Add these identities and bound the two squares.]

== The whole range at fixed divergence

Let $a$ be the $R$-orthogonal projection of $u$ on $ker B$, and $H=norm(a)_R$. Decompose $d=d_0+z$, with $d_0 in im C$ and $B z=0$. The decomposition is orthogonal because $R C=G$, and the two subspaces together span the face space. Put $f_0=u-C p+d_0$. For fixed $p$, every flux with the same divergence as $f$ and squared defect at most $norm(d_0)_R^2+h^2$ has the form $f_0+z'$ with $B z'=0$ and $norm(z')_R<=h$, where $h>=0$.

#slot([Theorem 5.])[
If the cycle space is nontrivial, the attainable changes in $hat(Phi)$ from $f_0$ form exactly
$ [-H h-h^2/2, H c-c^2/2], quad c=min(H,h). $
Otherwise the change is always zero. For $p=q$ and $B f=S p$, errors of both signs within every positive defect radius are possible exactly when $u in.not im C$.
]

#proof[The change is $-a^T R z'-norm(z')_R^2/2$. At fixed radius the extremes occur along and opposite $a$ when $H>0$. The maximum over the ball uses radius $c$, the minimum radius $h$. A segment between the extremizers fills the interval. If $H=0$, use a unit circulation to realize each nonpositive value in the displayed range. For exact pressure and continuity $d_0=0$ and the baseline is exact. The positive end is strictly positive for $h>0$ exactly when $H>0$.]

== A circulation that the pressure solve cannot see

Orient a triangle cyclically. Set $W=I$, $S=0$ and $u=(1,1,1)$. With $p=q=0$ we have $b=0$ and $f_*=u$. Store $f=(1+lambda)u$. Both continuity and the pressure equation are exact for every $lambda$. Yet
$ d=lambda u, quad F=-3lambda-3lambda^2/2. $
Thus the two choices $lambda=plus.minus 2^(-20)$ give opposite signs with the same zero residuals. If the predictor has no circulation, the linear term along every such perturbation vanishes and the remaining energy change is nonpositive.

#linebreak-section(6,[Checking a stored solution with integers])

For a Cartesian mesh with at most six incident faces per cell, let
$ w_(i j)=2/(rho_i+rho_j), quad 0<rho_min<=rho_i<=rho_max. $
Here $rho_min$ and $rho_max$ denote bounds on density. If $|d_e|<=delta$, then $norm(e)_infinity<=norm(r)_infinity+6delta$. To avoid subtracting large energies, accumulate
$ ell=-sum_(e:i arrow.r j) f_e ((rho_i+rho_j)(f_e-u_e)/2+(p_j-p_i)). $
The density denominator has disappeared. For binary input floats, the terms are dyadic.

== Reconstructing a feasible pair

The grid experiment uses $L=2^96$ with $L p,L f,L u$ exactly representable as signed 128-bit integers. Truncate $L s_i p_i$ toward zero to obtain $a_i$. Let $Q=sum_i a_i$, $K=max(1,|{i:s_i>0}|)$, $m=K n_y n_z$, and $xi_i=L(B f)_i-a_i$. Verify an integer face array $H$ by
$ (B H)_i=m xi_i+n_y n_z Q bold(1)_(s_i>0). $
Set $h=H/(m L)$. For positive storage take $L s_i (p_i+t_i)=a_i-Q/K$, and elsewhere $t_i=0$. Then $r=B h+S t$ exactly. The admissible pair $(h,t)$ has cost $P$ from §4. If $S$ is positive everywhere the second pair $(0,S^(-1)r)$ is admissible. Its difference from the first pair has squared norm
$ norm(h)_R^2 + sum_i (B h)_i^2/s_i. $
The subtraction in $P_beta$ requires a lower bound on that distance. Partial transfer requires care on zero-storage cells. The timed code keeps the original pair whenever any storage is zero.

== A computable lower bound on the pressure loss

Let $epsilon=1$ if any product was truncated with a nonzero remainder, otherwise zero. Put $omega=epsilon+6 L delta$, so $|xi_i-L e_i|<=omega$. For a set $T$ of pairwise nonadjacent cells, tests supported on $T$ have diagonal energy. Maximizing $V(v)/2$ there, and using $A_(i i)<=12/rho_i+s_i$, gives
$
 Gamma >= (sum_(i in T) rho_i max(0,|xi_i|-omega)^2)/(2 L^2 (12+rho_max s_max)).
$
An isolated zero diagonal contributes zero. The code uses the weaker numerator with $xi_i^2-2 omega |xi_i|$ and combines it with a single-row bound and zero. The implementation uses two parity classes only for even transverse periods.

The bound also holds on either sign group of $xi_i$. Use tests proportional to $rho_i op("sgn")(xi_i) max(0,|xi_i|-omega)$. Adjacent tests contribute a nonpositive cross term in the energy. The better group gives at least half the full sum, even on odd cycles.

== Accumulation and rejection

With three or fewer integer density labels, sums are grouped by the pair of labels on a face. For general binary64 densities in $[2^(-12),10^12]$, the code forms $2^64(rho_i+rho_j)$ by first scaling each density. Division for the jump is truncated toward zero and a nonzero remainder adds one unit to the absolute bound. Upper accumulation uses 36 leading bits for magnitudes, 24 for density weights, and 48 for the corresponding grouped integer magnitudes. Signed linear terms use separate positive and negative sums. Unsupported scales, arithmetic overflow, nonfinite entries and inconsistent wall fluxes trigger rejection.

#slot([Verification boundary.])[
The Lean theorem #mono[no_reference] takes the row identity, bounds on products, weights, defect, aggregate sums and support hypotheses as inputs. In particular complete transfer needs $B h=0$ where storage vanishes. The integer implementation, its overflow checks, binary conversion and rounding remain separate tests.
]

#linebreak-section(7,[One pressure for a storage interval])

Fix the graph, $W,u,p,f$, and let $S_t=S_0+t D$, where $D=S_1-S_0$, $S_0,S_1>=0$ and $0<=t<=1$. The individual entries of $D$ can have mixed signs. Write $A_t=B C+S_t$ and choose any solution $q_t$ of $A_t q_t=b$. Define
$
 E_t (z) &= (norm(u-C z)_R^2+norm(z)_(S_t)^2-norm(f)_R^2-norm(p)_(S_t)^2)/2, \
 F(t)&=min_z E_t (z)=E_t (q_t), quad J=max_(t in [0,1]) F(t).
$
The identity $E_t (z)-F(t)=norm(z-q_t)_(A_t)^2/2$ follows by expansion. Each $E_t (z)$ is affine in $t$, with slope $m(z)=(z^T D z-p^T D p)/2$. Their infimum is concave and upper semicontinuous, so a maximizer exists. In particular $F(t)>=min(F(0),F(1))$. The opposite inequality with a maximum fails in Figure 1.

#lead([Theorem 6.])[
A point $x in [0,1]$ maximizes $F$ if and only if there is a pressure $z$ with
$ A_x z=b, quad -x m(z)<=0, quad (1-x)m(z)<=0. $
Both extrema in the following minimax identity are attained,
$ J=min_z max{E_0 (z),E_1 (z)}. $
Two distinct maximizing parameters imply that $F$ is constant on the entire interval.
]

#proof[A pressure meeting the three tests supplies an affine upper bound touching $F$ at $x$ and maximal there. This proves sufficiency and gives the minimizing pressure. The reverse minimax inequality follows by bounding $F(t)$ above by $E_t (y)$ for every $y$.

For necessity choose a solution $z$ with $D z in im A_x$. In the interior the kernel is the common kernel of the endpoint matrices, so every solution works. At $x=0$, subtract on each unanchored component the mean of $z$ weighted by the opposite storage $S_1$. Leave it unchanged if that total weight is zero. This makes $D z$ orthogonal to the kernel while preserving the equation. Reverse the roles at $x=1$.

Choose $v$ with $A_x v=D z$. Near $x$ on the interval we have $A_t>=A_x/2$ in quadratic form. For $y=q_t-z$, the equation $A_t y=(x-t) A_x v$ and Cauchy–Schwarz give
$ norm(y)_(A_t)^2 <= 2(t-x)^2 norm(v)_(A_x)^2. $
The affine upper bound therefore misses $F(t)$ by at most a quadratic term. A positive slope into the interval would contradict maximality. This proves the sign tests. If two points maximize $F$, the upper line for one must touch at the other and be horizontal. Its pressure solves both equations, and affinity extends the same solution and value to every parameter.]

The minimax principle has a general antecedent in Sion [15]. The constructive issue here is choosing a pressure at a change of rank. With one face, $w=1$, $u=2$, $f=0$, $S_t=diag(0,t)$ and $p=(-1/2,1/2)$, we have $F(t)=-t/8$. At zero the mean-zero solution $(-1,1)$ gives slope $3/8$. The adjusted solution $(-2,0)$ gives $-1/8$ and certifies the maximum.

== Energy and work vary differently

Even if $W,S,u$ all vary affinely between two systems on the same oriented graph, the energy error for fixed $p$ satisfies the following identity, with each norm taken at its indicated coefficient,
$
 norm(p-q_t)_(A_t)^2+(1-t)norm(q_t-q_0)_(A_0)^2+t norm(q_t-q_1)_(A_1)^2 \
 = (1-t)norm(p-q_0)_(A_0)^2+t norm(p-q_1)_(A_1)^2.
$
It follows by expansion using $A_t q_t=(1-t)b_0+t b_1$. Endpoint bounds therefore control the pressure error along the segment. For work, fixing $W,u,p,f$ makes $ell+norm(d)_R^2/2$ constant, so the negative pressure loss in §5 reverses the curvature. This distinction explains the failure of the endpoint maximum in §1.

#linebreak-section(8,[Why rational contact can be detected])

From here to §10 all graph data are rational. The parameter still ranges over the real interval. Rational inputs do not require a rational peak. With one unit face, $u=1$, $f=0$, $S_t=t I$ and $p=(1/2,0)$ we obtain
$ F(t)=1/2-1/(2+t)-t/8, quad x=2 sqrt(2)-2, quad J=3/4-sqrt(2)/2. $
Here $x$ is the unique maximizer. The following result distinguishes such an irrational maximum from an exact contact with a rational threshold. No irreducibility assumption on the graph or strict positivity assumption on storage is needed.

#lead([Theorem 7.])[
The maximum $J$ is rational if and only if a rational maximizing parameter exists. For a nonconstant objective its unique maximizer is irrational exactly when $J$ is irrational.
]

#proof[A rational parameter admits a rational solution by §3, so its value is rational. Suppose $J=tau$ is rational at an irrational $x$. Then $0<x<1$. Set
$ L=A_x, quad h=p^T D p, quad c=norm(u)_R^2-norm(f)_R^2-norm(p)_(S_0)^2-2tau. $
The pressure $z$ obtained by exact CG from zero satisfies
$ L z=b, quad b^T z=c-x h, quad z^T D z=h. $
The last equality follows from the interior slope test. Choose $y=alpha+"i" beta != x$ with the same vanishing polynomials over the rationals as $x$. For algebraic $x$ choose another root of its minimal polynomial. For transcendental $x$ use $-x$. This substitution preserves all rational operations and zero tests. Thus the same finite CG expressions give a vector $U+"i" V$ at $y$, including the branch that fixes a zero residual. Transposing without complex conjugation transports the three equalities to
$
 L U+(alpha-x) D U-beta D V &= b, quad L V+(alpha-x) D V+beta D U=0, \
 b^T U &= c-alpha h, quad b^T V=-beta h, quad U^T D U-V^T D V=h.
$
Multiply the first vector equation by $V^T$ and subtract the second multiplied by $U^T$. Symmetry gives $beta(U^T D U+V^T D V-h)=0$. If $beta=0$, the substitution was real and $V=0$. Thus $U^T D U+V^T D V=h$ in either case. Testing the vector equations with $U$ and $V$ respectively and adding now gives
$ norm(U-z)_L^2 + norm(V)_L^2 = b^T z-b^T U-(alpha-x)h=0. $
Positive semidefiniteness forces $L U=b$ and $L V=0$. Since $y!=x$, the transported equations force $D(U+"i" V)=0$. Transfer back to obtain $D z=0$ and hence $h=0$. The same $z$ solves every pressure system with the same value. The endpoints are rational maximizers.]

#slot([Restriction.])[
A one-parameter rational matrix inequality alone cannot justify the result. The quadratic form $a^2+2t a b+b^2/2+t c^2+c d+t d^2/2$ is nonnegative for all real $a,b,c,d$ precisely at $t=sqrt(2)/2$, by the two block determinants. Related work on matrix pencils, degenerate semidefinite programs and rational points appears in [16–20].
]

== Relation to semidefinite feasibility

In the notation of the proof, $F(t)>=tau$ if and only if the symmetric bordered matrix with upper block $A_t$, border $b$ and final entry $c-t h$ is positive semidefinite. This follows by minimizing its quadratic form over the pressure coordinates and using $b in im A_t$ even at the endpoints. The general symbolic algorithms in [17, 19] permit much richer feasible sets. Here the fixed right-hand side, a stationary contact and the positive semidefinite pressure block jointly force the rational witness. A public analysis of singleton pencils [20] also uses complex substitution and positivity. Its setting concerns the fields of the feasible parameters of general rational pencils.

#linebreak-section(9,[A terminating comparison with a rational threshold])

Maintain a closed interval $[l,r]$ of width $2^(-n)$ containing a maximizer. Start at $[0,1]$ and depth zero. A probe at a rational $t in [l,r]$ solves the pressure equation, adjusts the gauge at a singular endpoint as in §7 and returns $L=F(t)$ and $d=m(q_t)$. Then
$ L<=J<=U=L+max{(l-t)d,(r-t)d}. $
Return less if $U<tau$, greater if $L>tau$ and equality if $L=U=tau$.

#enum(
  [Probe the midpoint. If unresolved, probe a continued-fraction candidate at every depth in the baseline algorithm, or only when $n+1$ is a square in the scheduled version. Apply the same stopping tests to either probe.],
  [If unresolved, keep the right half for positive *midpoint* slope, the left half for negative slope. A zero slope would already have stopped. The upper line excludes a maximizer strictly on the discarded side. Increase the depth by one.]
)

#slot([Rational candidate.])[
For $l=0$ try zero. Otherwise invert to $[1/r,1/l]$. In the transformed interval return its smallest integer if present. If none is present, subtract the common integer part, invert and recurse. Undo the transformations on return. Limit this recursion to $n$ steps, returning the current lower endpoint if exhausted.
]

#lead([Theorem 8.])[
Both algorithms determine the true order of $J$ and $tau$ in finitely many rational probes. Let $M$ be the larger absolute slope given by ordinary exact CG at the two endpoints. The scheduled counts obey
#tgrid((1fr,auto),
  [Sufficient condition at depth $n$], [At most],
  [$M/2^(n+1)<|J-tau|$], [$n+1+floor(sqrt(n+1))$],
  [Maximizer $a/b$ with $a,b$ natural, $b>0$, $(a+b)^2<2^n$], [$n+3 floor(sqrt(n))+2$],
)
The baseline uses at most $2(n+1)$ probes under either condition. The algorithm needs neither $M$ nor a denominator bound.
]

#proof[Slopes of supporting upper lines decrease with increasing contact parameter, by evaluating each line at the other contact. The midpoint gap is at most $M/2^(n+1)$. A strict gap therefore settles the comparison. Equality implies a rational maximizer by Theorem 7.

When the interval contains $a/b$ and $(a+b)^2<2^n$, the candidate denominator is at most $b$. Indeed, a continued-fraction step $p=k d+e$ with $k>=1$ and $0<=e<d$ gives $2(d+e)^2<=(p+d)^2$. Induction on depth bounds numerator and denominator of the transformed candidate by those of the transformed target. Undoing the initial inversion gives the claim. Two distinct such fractions differ by at least $1/b^2$, greater than the interval width. The candidate thus hits the maximizer, where the adapted slope test closes the gap. Through depth $n$ there are at most $floor(sqrt(n+1))$ extra probes. The next eligible depth at or beyond $n$ is $(floor(sqrt(n))+1)^2-1$, giving the second bound.]

== What a probe count measures

For a rational maximizer with denominator $b$, take the smallest $n$ with $2^n>(a+b)^2$. The resulting upper bound has leading term $2 log_2 b$ and remainder $O(sqrt(log b)+1)$. A comparison-only search for a rational number, as studied by Weyers and Vinodchandran [21], receives different information. Our oracle returns the exact value and the slope, and a maximizer may be irrational.

For a strict decision the bound depends on the unknown gap. This is a termination proof and a conditional count. It does not bound bit complexity by the input length. A single probe can cost up to $|V|$ exact CG steps using component adjustment, in addition to graph setup and arithmetic on growing integers.

#linebreak-section(10,[A certificate independent of the search])

A report based on a short remaining interval is inconvenient to verify. Its validity appears to depend on every preceding decision about which half to discard. Instead transmit a parameter $t$ and two pressures $z,y$. They play different roles. The parameter and $z$ give a feasible value. The vector $y$ must control the whole storage interval, including the parts already discarded.

#lead([Theorem 9.])[
For rational input a comparison label is correct if and only if it has a passing certificate $(t,z,y)$ of $2|V|+1$ rationals. The verifier checks $0<=t<=1$ and $A_t z=b$. It then computes
$ L=E_t (z), quad H=max{E_0 (y), E_1 (y)}. $
Accept #mono[lt] for $H<tau$, #mono[gt] for $L>tau$, and #mono[eq] for $L=tau$ and $H<=tau$. Every report returned by either search admits such a certificate.
]

#proof[Soundness follows from $L=F(t)<=J$ and $F(s)<=E_s (y)<=H$ for every real $s in [0,1]$.

To prove completeness, start with the final window and its sample $t$. Recompute the sampled pressure $z$ with slope $d$. The maximum of its supporting line in the window is $U$. If $d=0$, or its maximizing end in the direction of $d$ is already an endpoint of $[0,1]$, set $y=z$.

Otherwise write $c$ for that end of the window. It was created by a previous midpoint cut. Its exact pressure $v$ has slope $d_c$ of opposite sign. Set
$ theta=d/(d-d_c), quad y=(1-theta)z+theta v. $
The two affine upper lines have a constant weighted average since their slopes cancel. At $c$, $E_c (z)=U$ and $E_c (v)=F(c)<=U$. Convexity in the pressure gives
$ E_s (y)<=(1-theta)E_s (z)+theta E_s (v)<=U quad (0<=s<=1). $
Thus the certificate never loses the terminal upper bound. Producing it costs one or two additional pressure evaluations. Theorem 8 supplies a terminal report for every rational threshold.]

== A check by hand

For a single face $0 arrow.r 1$, take $w=u=1$, $f=0$, $S_t=t I$ and $p=(3/7,3/7)$. The threshold is $1/98$. A passing equality certificate consists of
$ t=1/3, quad z=(-3/7,3/7), quad y=z. $
Both endpoint quadratics equal $1/98$. At $t$ the pressure equation gives $(-1,1)$ as required. The stored pressure and $z$ have equal squared component magnitudes and different pressure differences. The example illustrates why the pressure vectors in a certificate must be distinguished from the pressure in the input.

A direct check needs a pass over faces and cells and no root isolation or pressure solve. The count excludes input, label and threshold. Rational bit lengths need not be small. Bind the packet to the intended input before interpreting acceptance.

== What remains valid with an inexact pressure?

If §4 gives $norm(z-q_t)_(A_t)^2<=2epsilon_t$, then $E_t (z)-epsilon_t<=F(t)$. Any pressure gives a global upper line. Midpoint bisection can still discard a half if its upper bound is retained. At the midpoint the upper line is at most $E_t (z)$ throughout the discarded half. Taking the largest sampled lower bound and retaining every discarded upper bound, the gap after $n$ cuts and one final midpoint probe at $t$ is at most
$ max { max_("earlier probes " s) epsilon_s, epsilon_t+frac(abs(m(z)),2^(n+1)) }. $
The empty maximum here is taken as zero. This can establish strict inequalities before convergence. Without an exact witness it may stay inconclusive at equality.

#linebreak-section(11,[Reducing a three-dimensional pressure step])

The next results concern a binary64 solver for one fixed storage field. The exact peak search is a separate algorithm. Use unit grid spacing, impermeable walls in $x$ and periodicity in $y,z$. Density and storage may vary in a strip of width $w$. Outside it they depend only on the layer. The strip end planes have prescribed coefficients. The code requires $4<=n_x<=4096$, transverse powers of two from 4 to 2,048, at most 32 million cells, $w>=2$ and at least one exterior plane on each side. These limits concern the grid code.

#let strip-chart = {
  let f(i) = 217pt+12pt*calc.sin(i*.38)+6pt*calc.sin(i*.91)
  set text(size:9.2pt)
  box(width:100%,height:76pt)[
    #place(top+left,dx:5pt,dy:17pt,rect(width:439pt,height:38pt,fill:tint))
    #place(top+left,dx:267pt,dy:17pt,rect(width:177pt,height:38pt,fill:rgb("#f8e9e3")))
    #for k in range(0,18) {
      let yy=18pt+k*2pt
      place(top+left,line(start:(171pt,yy),end:(f(k),yy),stroke:1.95pt+rgb("#b4dbd3")))
      place(top+left,line(start:(f(k),yy),end:(267pt,yy),stroke:1.95pt+rgb("#e9bca6")))
    }
    #for xx in (5pt,171pt,267pt,444pt) {
      place(top+left,line(start:(xx,15pt),end:(xx,57pt),stroke:.64pt+ink))
    }
    #place(top+left,dx:42pt,dy:31pt,text(fill:teal,[Layer sweep $arrow.r$]))
    #place(top+left,dx:309pt,dy:31pt,text(fill:rust,[$arrow.l$ Layer sweep]))
    #place(top+left,dx:6pt,dy:3pt,[Wall])
    #place(top+left,dx:196pt,dy:3pt,[Strip $w$])
    #place(top+left,dx:424pt,dy:3pt,[Wall])
    #place(top+left,dx:137pt,dy:62pt,text(fill:grey,[Boundary responses act on the two strip ends]))
  ]
}
#strip-chart
#caption([Figure 2.])[An axial slice. Only the strip interior changes with a new density pattern. Both exterior solutions are recovered on the original grid after the strip solve.]

== Eliminate the two exteriors

A transverse Fourier mode has eigenvalue
$ lambda=4sin^2(pi k_y/n_y)+4sin^2(pi k_z/n_z). $
On either side, sweep from the wall toward the strip. Write $kappa_j$ for transverse conductance, $beta_j$ for conductance toward the next plane and $s_j$ for layer storage. Starting with $d_(-1)=0$, compute
$
 a_j &= kappa_j lambda+s_j+d_(j-1), quad h_j=1/(a_j+beta_j), \
 d_j &= beta_j a_j h_j, quad v_j=h_j (hat(b)_j+beta_(j-1)v_(j-1)).
$
Omit the previous load on the first layer. Gaussian elimination adds the final $d_j$ to the strip boundary and $beta_j v_j$ to its load. Back substitution gives $hat(p)_j=v_j+beta_j h_j hat(p)_(j+1)$. This keeps the full exterior boundary response. Its pivots and the Fourier plans can be reused while the exterior is unchanged. Each right-hand side needs its own sweep.

== Compress changes inside the strip

For $p_i=rho_i v_i$ the harmonic weight gives the identity
$ w_(i j)(p_j-p_i)=v_j-v_i+zeta_(i j)(v_i+v_j), quad zeta_(i j)=(rho_j-rho_i)/(rho_i+rho_j). $
Choose a reference with density 1 on the left and contrast $C_r$ on the right. Let $tau_i$ be the reference product of storage and density. Write $v_i=U_i q_i$ with $U_i=(6+tau_i)/(6+s_i rho_i)$. On fixed end planes $U_i=1$. For the condensed physical matrix $P$ this gives
$ P diag(rho U)=P_0+D T, $
where $P_0$ uses unit interior conductance, diagonal addition $tau$ and the correspondingly scaled exterior responses. A density jump contributes a column $e_j-e_i$ of $D$ and a row $zeta_(i j)(U_i q_i+U_j q_j)$ of $T q$. At a changed internal storage product the diagonal is matched exactly. The remaining column is the sum of the six neighboring coordinate vectors with row $(1-U_i)q_i$.

For invertible $P_0$, load $g$ and $y=T q$, the reduced equation is
$ (I+T P_0^(-1) D)y=T P_0^(-1) g. $
Apply it through scatter, a layered solve and gather. At zero storage only density-jump faces contribute unknowns and the null mode requires the treatment in §12. This construction builds on fast Poisson and capacitance methods [22–24]. FFT solves inside an augmented GMRES system for elliptic interfaces also appear in [25].

#linebreak-section(12,[Separating the mean and choosing a solver])

In #mono[strip_dc] set $p=diag(rho U) q+c bold(1)$. Let $ell^T$ average the first strip plane. For invertible $P_0$ take $H=(I-bold(1)ell^T)P_0^(-1)$ and $z=P_0 bold(1)$. Define $Pi=I-z bold(1)^T/(bold(1)^T z)$. Since $Pi z=0$, the normalized action satisfies
$ Pi P_0 H=Pi. $
The stronger equality $P_0 H=Pi$ can fail. With $P_0=mat(2,-1;-1,2)$ and $ell=e_1$, $P_0 H e_1=(1/3,-2/3)^T$ but $Pi e_1=(1/2,-1/2)^T$. For a singular base use the last plane indicator for $z$, impose compatibility by $Pi$ and remove the first-plane mean from the solution. This gives $P_0 H=Pi$ in that case.

Let $chi=P bold(1)$ and $eta=(P_0+D T)^T bold(1)$. For condensed load $g$, set
$
 v=H(g-D y), quad h=H chi, quad c=(bold(1)^T g-eta^T v)/(bold(1)^T chi-eta^T h), quad q=v-c h.
$
For zero storage take $c=0$. Then $bold(1)^T g=0$, since eliminating the exterior preserves the zero sum of the full load. Otherwise reject a nonfinite denominator or one of magnitude at most $10^(-12) bold(1)^T chi$. The scalar equation makes $bold(1)^T (P p-g)=0$. Thus $Pi$ fixes the residual. Substituting $q=H(g-D y-c chi)$ and applying the projected identity gives
$ P p-g=Pi(P_0 q+D T q+c chi-g)=Pi D(T q-y). $
Always restore the exterior and check every physical row.

#tight[
On five $6 times 4 times 4$ rational grids with four strip planes, all 320 basis columns satisfied the projected identity. Omitting its left projection failed on 192 columns. All 35 trial fields agreed with dense elimination after recovery. Omitting the final projection of $D(T q-y)$ gave incorrect residuals in 21 trials.
]

== The rule applied before each solve

Put $N=w n_y n_z$. Count density jumps $F$, transverse jumps $F_t$ and changed storage products $C_s$ in the strip. Let $a=max_i s_i rho_i$ there. Call the strip sparse in this table if $5(F+C_s)<=3N$, $2F_t<=N$ and no density decreases in the positive $x$ direction. Apply the first matching row. A grid is coarsenable if halving all eligible even axes of length at least four can reach at most 96 cells.

#tgrid((1fr,100pt),
  [Test in order], [Method],
  [$0<a<=10^(-9)$], [#mono[strip_dc]],
  [Density and storage equal the reference everywhere inside], [#mono[strip]],
  [Sparse and $a<=0.2$], [#mono[strip_dc]],
  [$3w>=2 n_x$ and full grid coarsenable], [#mono[mg]],
  [Sparse, only the two end densities, $w<=8$ and $a>=1$], [#mono[strip_lift]],
  [Strip with two extra planes coarsenable], [#mono[strip_mg]],
  [Full grid coarsenable], [#mono[mg]],
  [Otherwise, $a<=0.2$ or another density present], [#mono[strip_dc]],
  [All remaining inputs], [#mono[strip_lift]],
)

#tight[
The #mono[strip] solver uses layered preconditioning. The #mono[strip_lift] variant extends both materials across the strip and transfers residuals to the doubled domain. The full-grid and strip multigrid methods (#mono[mg], #mono[strip_mg]) use geometric V-cycles. All four run preconditioned CG. The #mono[strip_dc] branch runs GMRES restarted every 20 steps. Each solve is capped at 3,000 inner iterations across all restarts. There is no retry. The implementation is a heuristic for this geometry, with no general convergence or optimality guarantee.
]

== The multigrid comparators

The hierarchy uses resistance-weighted interpolation, restriction by half its transpose along each coarsened axis, and two weighted Jacobi passes (0.56 and 1.4), reversed after the coarse correction. The coarsest solve separates the constant mode and uses a Cholesky factorization. Coefficients and coarse factors are updated each frame. In #mono[strip_mg] the auxiliary planes supply an approximate boundary response $d(0)+alpha lambda/(lambda+mu)$ only inside the preconditioner. The matrix action retains the exact layered response of §11. The actual grid kernels are outside the formal results in Table 9.

#linebreak-section(13,[How much time does checking add?])

The archived experiment used an Apple M4 Max, macOS 27.2.1 (arm64), Apple clang 21, Python 3.12.14, NumPy 2.5.5 and SciPy 1.18.1. Fourier transforms used vDSP. Native pressure work ran with one thread for FFT and BLAS. Generation and checking of integer evidence used up to eight workers. We report wall time with concurrent host activity. Input synthesis, compilation, disk output and archival hashing are outside the measured step.

The selector used 17 development cases with 85 frames, ranging from $40 times 32 times 32$ to $96 times 128 times 128$ and end-density ratios from 1 to 10,000. Eight additional cases with 26 frames exercised an oblique front, bubbles, alternating density, continuous density, localized and small storage, transitions and a wide strip. These smaller grids use a different forcing generator. The thresholds in §12 were fixed before these additional tests. Each frame is a prescribed pressure input. No frame is a time update of its predecessor.

Every policy incurs the feature scan for density labels. Policies have independent plans and buffers. Within each frame a seeded permutation selects timing order. We charge the first plan setup and memory allocation to that policy when it is first needed. For the chosen policy this required 17 setups on development frames and 10 on additional frames. In the five-frame transition test the sequence was #mono[strip], #mono[strip_mg], #mono[strip], #mono[strip_dc], #mono[strip_mg]. Two of the five calls therefore reused an earlier setup.

#tgrid((1fr,auto,auto,auto,auto,auto),
  [Comparator], [Pairs], [Chosen ms], [Other ms], [Ratio], [Wins],
  [Full MG], [85], [3,516.91], [16,363.30], [4.653], [80],
  [Strip MG], [85], [3,516.91], [4,285.66], [1.219], [64],
  [Fixed #mono[strip_dc]], [85], [3,516.91], [8,907.18], [2.533], [55],
  [One worker], [85], [3,516.91], [6,840.76], [1.945], [85],
  [Earlier checker], [75], [3,415.02], [6,148.68], [1.800], [75],
  [Strip MG, additional], [26], [78.99], [82.75], [1.048], [18],
  [One worker, additional], [26], [78.99], [100.08], [1.267], [22],
)
#caption([Table 1.])[Archived paired totals. Ratio is comparator time divided by selected time for the same frames. Wins count strictly shorter selected times. Totals include setup when needed, full recovery, the physical residual, integer evidence and a separate NumPy recomputation. The earlier checker lacks work and blending and cannot process ten development frames with noninteger density.]

== A 1,572,864-cell moving interface

For #mono[wave0] ($96 times 128 times 128$, width 6, contrast 1,000 and zero storage), all three rows below use the same pressure method. Each column is the median of seven observations in milliseconds, including the initial setup frame. Individual column medians need not add.

#tgrid((1fr,auto,auto,auto,auto,auto,auto),
  [Check], [Pressure], [Generate], [Verify], [Certified], [Total], [CPU],
  [Earlier serial], [50.88], [18.24], [127.58], [196.69], [215.01], [214.58],
  [New, one worker], [50.44], [23.65], [133.85], [208.96], [227.56], [226.97],
  [New, eight workers], [50.79], [5.24], [22.85], [79.76], [98.65], [250.71],
)
#caption([Table 2.])[Certified time ends after integer checking. Total includes NumPy. CPU is process time. Serial work increased. The wall-time reduction came largely from parallel checking at higher CPU cost.]

#slot([Reversals.])[
For a wide strip with storage $0.01$, #mono[broad2] took 76.44 ms against 53.73 ms for strip MG, by median frame. The additional #mono[wide] case took 6.60 against 5.93 ms. On development frames the ratio of pressure-stage totals alone was 6.779 against full MG and 1.377 against strip MG. Neither ratio compares to an implementation of C-HSMAC.

The fixed #mono[strip_dc] ratio is sensitive to slow frames. On #mono[broad2] this branch sometimes takes over 1,000 iterations while full MG uses fewer than 20. The median of all 85 paired total-time ratios against fixed #mono[strip_dc] was 1.021, much smaller than the ratio of sums in Table 1. The corresponding medians were 3.213 for full MG and 1.147 for strip MG.
]

#linebreak-section(14,[Do the timing gains persist?])

We recompiled the native kernels and timed five further runs of the complete 578-row experiment on the same host under concurrent load. The first used the original seed 59,138 and four more used 59,139 through 59,142. Only the permutation of policies within a frame changed. Every numerical field, method and fingerprint matched the archived table for all 2,890 measurements. Table 3 excludes the archive. For the selector, total wall times ranged from 5.252 to 7.442 seconds across the 85 development frames and from 135.06 to 280.35 milliseconds across the 26 additional frames.

#tgrid((1fr,auto,auto,auto,auto,auto),
  [Comparator], [Total], [Range], [Pressure], [CPU], [Wins],
  [Full MG], [3.926], [3.849–4.927], [6.899], [2.646], [5/5],
  [Strip MG], [1.184], [1.158–1.313], [1.418], [1.106], [5/5],
  [Fixed #mono[strip_dc]], [2.252], [2.081–2.481], [3.377], [1.706], [5/5],
  [One worker], [1.615], [1.501–1.873], [1.030], [0.893], [5/5],
  [Earlier checker], [1.512], [1.455–1.784], [1.019], [0.854], [5/5],
  [Strip MG, additional], [1.037], [0.955–1.062], [1.161], [1.031], [3/5],
  [One worker, additional], [0.709], [0.467–1.080], [1.035], [0.725], [1/5],
)
#caption([Table 3.])[Median of the five comparator-to-selected ratios of sums for total wall time, pressure wall time and total process CPU time. Range and wins refer to total wall time, with the same pairings as Table 1.]

#let timing-series = (
  ("wave0", 1.25319, 1.18725, 1.51293, 5),
  ("wave6", 1.33670, 1.20423, 1.43903, 5),
  ("three0", 1.33501, 1.13715, 1.46742, 5),
  ("three6", 1.09098, 0.99719, 1.20833, 4),
  ("moderate", 1.05873, 0.73475, 1.16247, 4),
  ("broad0", 1.63082, 1.20090, 1.81329, 5),
  ("broad2", 0.76704, 0.75038, 1.17899, 1),
  ("uniform", 1.27786, 1.03769, 2.39735, 5),
  ("flat", 1.16233, 0.88019, 1.32293, 4),
  ("ratio10", 1.23929, 0.89244, 1.43557, 4),
  ("ratio10000", 0.95732, 0.53171, 1.25832, 2),
  ("stiff", 0.94807, 0.82378, 1.47561, 2),
  ("diffuse", 0.91491, 0.83864, 1.13250, 2),
  ("rough", 0.93326, 0.78011, 1.06779, 1),
  ("layered", 1.05573, 0.65579, 1.52875, 3),
  ("tiny", 1.09816, 0.77171, 1.33404, 4),
  ("balance", 0.96111, 0.47683, 1.14149, 1),
  ("bubble", 1.04983, 0.75983, 1.15262, 3),
  ("oblique", 0.93276, 0.51143, 3.63613, 2),
  ("checker", 0.91889, 0.68858, 1.11698, 1),
  ("mist", 0.94023, 0.41940, 1.29140, 2),
  ("point", 1.30203, 1.06036, 2.14752, 5),
  ("transitions", 1.19955, 0.29095, 1.22731, 4),
  ("tiny_rect", 1.23224, 0.92463, 1.65923, 3),
  ("wide", 1.08285, 0.93030, 1.67965, 4),
)
#let timing-plot = {
  let x(v) = 223pt+71pt*calc.log(v,base:2)
  let y(i) = 26pt+10.6pt*i+if i>=17 {8pt} else {0pt}
  set text(size:9.1pt)
  box(width:100%,height:301pt)[
    #place(top+left,dx:1pt,dy:2pt,head[Case])
    #place(top+left,dx:383pt,dy:2pt,head[Ratio])
    #place(top+left,dx:424pt,dy:2pt,head[Wins])
    #for (a,v) in ((.25,[0.25]),(.5,[0.5]),(1,[1]),(2,[2]),(4,[4])) {
      place(top+left,dx:x(a)-10pt,dy:2pt,box(width:20pt,align(center,head(v))))
      place(top+left,line(start:(x(a),14pt),end:(x(a),294pt),stroke:if a==1 {.73pt+grey} else {.4pt+rule}))
    }
    #place(top+left,line(start:(0pt,y(16)+9.3pt),end:(449pt,y(16)+9.3pt),stroke:.38pt+rule))
    #for (i,row) in timing-series.enumerate() {
      let (name,m,l,h,w) = row
      let tint = if m>1 {teal} else {rust}
      place(top+left,dx:1pt,dy:y(i)-3pt,mono(name))
      place(top+left,line(start:(x(l),y(i)),end:(x(h),y(i)),stroke:.8pt+grey))
      place(top+left,dx:x(m)-2.3pt,dy:y(i)-2.3pt,circle(radius:2.3pt,fill:tint))
      let rd=calc.round(m*100)
      let mm=str(int(calc.floor(rd/100)))+"."+str(calc.rem(int(rd),100)+100).slice(1)
      place(top+left,dx:386pt,dy:y(i)-3pt,text(fill:tint,mm))
      place(top+left,dx:429pt,dy:y(i)-3pt,text(fill:grey,str(w)+"/5"))
    }
  ]
}
#timing-plot
#caption([Figure 3.])[Strip MG time divided by chosen time for each case, summed over its frames. Dots are medians on a logarithmic scale. Lines show the observed range. The lower block is the additional set. Values to the right of unity favor the selected solver.]

Eight workers reduced total wall time in all five development runs. On the additional frames they won only once against a single worker. The smaller grids leave less work per thread. Host load and scheduling were uncontrolled, so the ranges describe these runs and offer no confidence interval for new machines or geometries.


#linebreak-section(15,[Accuracy and rejected solves])

For each run we required convergence within 3,000 iterations, recovery of the full fields, a C++ check of $norm(r)_infinity$, an independent integer upper bound on $norm(r)_infinity+6 norm(d)_infinity$, and separate NumPy checks of $norm(r)_infinity,norm(d)_infinity,norm(e)_infinity$. The three acceptance checks used $10^(-9)$. The internal row target was $5 dot 10^(-10)$. The integer test uses the saved fields. A small residual in the condensed system alone cannot pass.

#tgrid((1fr,auto,auto,auto,auto,auto),
  [Frames], [Row], [Before], [Pressure], [Flux], [Signs $+ \/ -$],
  [85 development], [$4.964 dot 10^(-10)$], [$4.586 dot 10^(-7)$], [$1.813 dot 10^(-7)$], [$1.813 dot 10^(-7)$], [56 / 29],
  [26 additional], [$4.666 dot 10^(-10)$], [$1.789 dot 10^(-7)$], [$1.385 dot 10^(-7)$], [$1.385 dot 10^(-7)$], [8 / 18],
)
#caption([Table 4.])[Outward rounded maxima over chosen solves. Row bounds the pressure residual in maximum norm. The next two columns bound $norm(p-q)_A$ before and after blending. The last bound is on $norm(f-f_*)_R$. Signs refer to the work error of §5.]

All 578 attempted policy–frame pairs passed, including fixed methods. The selector used #mono[strip_dc] 49 times, #mono[strip_mg] 29, #mono[strip_lift] 13, #mono[strip] 12 and #mono[mg] eight. The 85 development frames took 1,968 iterations and the 26 additional frames 469. The largest count for a chosen solve was 40. The earlier first-choice rule already passed all 85 development frames in 2,441 iterations. A step of one method can cost more than a step of another.

== Earlier failures with the same budget

An earlier comparison recorded 694 individual attempts on the development inputs. We retained all 662 successes and reproduced all 32 failures at iteration 3,000. The following remedies are separate diagnostic runs on the original inputs. The selector never retries.

#tgrid((1fr,auto,auto,auto),
  [Failed branch and input], [Count], [Residual range], [Remedy and steps],
  [Layered PCG, #mono[broad2]], [10], [$6.46 dot 10^(-9)$ to $3.42 dot 10^(-8)$], [MG, 15–19],
  [Layered PCG, #mono[diffuse]], [10], [$1.08 dot 10^(-6)$ to $1.58 dot 10^(-5)$], [MG, 13–14],
  [Jump or scaled, #mono[tiny]], [12], [0.106 to 1.175], [Separate mean, 31–34],
)
#caption([Table 5.])[Full and strip variants combined. Ranges enclose the observed final continuity residuals. The last row used storage $10^(-16)$. Changing only storage to zero also gave convergence in 31–34 steps. These controls suggest mechanisms but do not establish a unique cause.]

== How much does an improved bound change the answer?

For 65 inputs with positive storage everywhere, we computed both endpoints independently on the same arrays. Blending beat the better endpoint on 60 and tied on five. On #mono[stiff] frame 3 the reduction was a factor of 162.74 from the first endpoint and only about 1.000019 from the better endpoint.

The timed flux bound adds $min{norm(d)_R,(1-beta)norm(h)_R}$, bounded from above, to the pressure bound. In a separate pass with exact fractions, we also considered the centered and split bounds of §4. Write $P(U,V,L,x)=(1-x)U+x V-x(1-x)L$ for the pressure bound of §4 at mixing parameter $x$. With $D_2,H_2,T_2$ upper bounds on the squared norms of $d,h,t$, two bounds on $norm(f-f_*)_R$ are
$
 & (sqrt(D_2)+(1-x)sqrt(H_2)+sqrt(P(U,V,L,x)))/2, \
 & sqrt(P(D_2+H_2+T_2/2,(D_2+V)/2,H_2+max(0,L-H_2)/2,x)).
$
In the second line the face term is $(1-x)^2 H_2$. The squared distance between storage parts is at least $max(0,L-H_2)$. For the first line bisect the minimum of $(1-x)H+sqrt(P)$ using a rational $H>=sqrt(H_2)$. A trial $T$ is a lower bound exactly when $P-(T-(1-x)H)^2>=0$ wherever $(1-x)H<=T$. We used 80 bisections and minimized the second quadratic directly.

We retained the best bound, including the old one. All 578 bounds decreased. For the chosen 111 the median ratio was 0.999551 and the smallest 0.500009. The improvement was usually small. No saved reference value on 43 small calibration rows exceeded the new bound.


#linebreak-section(16,[One input and two Fourier implementations])

Recompilation with vDSP reproduced all 111 selected states, integer arrays and accumulators bit for bit. Replacing vDSP by the supplied radix-two FFT changed the iteration total from 2,437 to 2,436. Both implementations passed the same acceptance tests on every frame. Thirty-one signs changed.

#tgrid((1fr,auto,auto,auto),
  [Native sign], [Portable positive], [Portable negative], [Total],
  [Positive], [50], [14], [64],
  [Negative], [17], [30], [47],
  [Total], [67], [44], [111],
)
#caption([Table 6.])[Paired signs on identical inputs. Both checks used the same integer implementation. An error sign is a property of the actual stored state and its specified discrete problem.]

== An independent check of the change in work

The comparison admits an additional test that does not involve the solver residuals. Consider two stored pairs $(p_1,f_1)$ and $(p_2,f_2)$ for exactly the same $u,W,S$. Then the exact work cancels, leaving
$
 Delta &= F_2-F_1 \
 &= ((f_1-f_2)^T R (f_1+f_2)+(p_1-p_2)^T S (p_1+p_2))/2.
$
This follows directly from the definition of $hat(Phi)$ in §5. If $I_1$ and $I_2$ enclose the two errors, the respective refined enclosures are
$ I'_1=I_1 ∩ (I_2-Delta), quad I'_2=I'_1+Delta. $
Disjointness after translation would contradict at least one bound, one input binding or the computed difference. Conversely the exact difference and a single sign-resolving interval for $F_1$ need not determine the sign of $F_2$. The translated interval might cross zero.

We reran both implementations and matched the input, state and evidence fingerprints. A separate Python sum used arbitrary precision integers. We scaled $rho$ by $2^64$, $S$ by $2^128$ and $u,p_i,f_i$ by $2^96$. Each lift was checked for finiteness, integrality and exact recovery of the binary64 value. After lifting, we used #box[$R_(e e)=(rho_i+rho_j)/2$] and differences of squares. This extra pass lies outside Tables 1–3.

#lead([A sign reversal on a large grid.])[
For #mono[wave0] frame 1 the native interval lies in $[-2.502270,-2.502269] dot 10^(-11)$ and the portable interval lies in $[2.315313,2.315314] dot 10^(-11)$. The measured work changed by approximately $4.81758 dot 10^(-11)$. The predictor energy $norm(u)_R^2/2$ was about $2.46221 dot 10^8$. Thus the shift was about $1.96 dot 10^(-19)$ of this energy.
]

Across 37,297,792 cell occurrences, every translated interval intersected its partner. The intersection strictly reduced 70 native widths and 75 portable widths. Even without the portable intervals, translating the native intervals by the computed differences resolved all 111 portable signs correctly. For the 31 reversals, $frac(2 abs(Delta),norm(u)_R^2)$ ranged from #box[$2.59 dot 10^(-21)$] to #box[$3.38 dot 10^(-18)$], with median #box[$5.64 dot 10^(-19)$].

== Controls on the certificates

On six small grids, exact elimination checked the pressure, flux and work inequalities for 22 certificates. Separate tests covered 36 stress fields, including odd periods, and 51 rejected inputs, including flipped witness bits, relaxed tolerances and an increased iteration budget. In an additional control a circulation added to an integer witness preserved admissibility and increased the bound, as the change in its norm permits. Address and undefined-behavior sanitizers ran on 12 grids, three modes and two density paths. All 36 forged witnesses in that test were rejected.

This is a sensitivity test of a finite computation. It supplies no evidence of a change in physical heat generation. The signed work and its numerical size both matter when deciding whether a change is physically relevant.


#linebreak-section(17,[Testing exact decisions on the real interval])

We used the Lean executable on 35 specified cases and 72 generated graphs with four thresholds each. With seed 20261227, each graph had one to seven vertices and up to twice as many edges as vertices. Three thresholds per graph were values at $0,1,1/2$. The fourth was sampled independently. Cases included disconnected graphs, zero storage, mixed storage slopes, isolated vertices, loops and parallel faces. Seven further malformed or inadmissible inputs were refused.

== Independent order test

An independent rational program evaluated endpoint values by Gaussian elimination, pinning one pressure per unanchored component. For the open interval, pin only components unanchored at both endpoints. The reduced pressure matrix $tilde(A)_t$ is then positive definite. The determinant of the reduced bordered matrix from §8 equals
$ 2 det(tilde(A)_t)(F(t)-tau). $
For a reduced pressure matrix of order $m$ the polynomial has degree at most $m+1$. The program interpolated it exactly and checked it at $2/5$. After treating a zero polynomial and removing endpoint factors, Sturm sequences count the distinct real interior roots. Repeating on the gcd with the derivative and taking alternating counts gives the number of roots of odd multiplicity. Such a root implies a positive region. With no sign change, a nonpositive polynomial can still touch zero at a root of even multiplicity. Endpoint values were always checked separately.

Both searches matched all 323 orders, with 60 below, 91 equal and 172 above. Both implementations generated 323 packets, checked by Lean and independently with rational arithmetic. The global upper bound was strictly tighter than the terminal one in 15 baseline and 14 scheduled cases. The independent verifier rejected nine altered reports. Each packet route rejected six altered packets and identified four malformed inputs.

#tgrid((1fr,auto,auto,auto),
  [Location of exact contact], [Baseline], [Scheduled], [Bound],
  [$1/3$], [8], [6], [13],
  [$35/97$], [28], [20], [26],
  [$1/1009$], [34], [30], [34],
  [$1/(2^32+15)$], [128], [72], [91],
  [$(10^39+1)/(3 dot 10^39+7)$], [526], [306], [314],
  [All 323 inputs], [2,624], [1,838], [—],
)
#caption([Table 7.])[Pressure probes, excluding packet construction. Bound uses the smallest contact depth satisfying Theorem 8. The last contact took 288 scheduled cuts against 262 baseline cuts, yet fewer probes.]

#slot([Beyond floating-point resolution.])[
With $J$ from §8, choose $h=floor(10^90 sqrt(2))$. The two thresholds $3/4-(h+j)/(2 dot 10^90)$ for $j=0,1$ round to the same binary64 number. Scheduled exact comparison returned below and above in 161 and 157 probes respectively.
]

== Fifteen analytic three-dimensional decisions

On even periodic grids of side $n=2,4,6$, let $v_(i j k)=(-1)^(i+j+k)$, $u=G v$, $W=I$, $S_t=12t I$, $f=0$ and $p=v/(1+a)$, respectively $a=1/3,2/7,1/2$. The single eigenvalue 12 gives
$ F(t)=6 n^3 (t/(1+t)-t/(1+a)^2). $
The largest case has 216 cells, 648 faces and $J=144$. Two heterogeneous boxes of sides two and three used $p=S_a^(-1) B f$ and $u=f+C p$, giving $J=0$ at $a=2/5,1/3$. All five examples passed at $J$ and $J plus.minus 2^(-70)$. Their sizes and known structure limit any conclusion about scalability.


#linebreak-section(18,[Two ways to reduce exact arithmetic costs])

== Avoid the auxiliary block system

A direct gauge adjustment at an endpoint $g$, with opposite endpoint $k$, solves
$ T^2 x=T (b,b)^T, quad T=mat(A_k,A_g; A_g,0). $
The component construction in §7 gives a pressure $z$ satisfying $A_g z=b$ with $A_k z-b in im A_g$. Thus $(b,b)^T in im T$. As $T$ is symmetric, $T x-(b,b)^T$ lies in both its range and its kernel and must vanish. The first block of $x$ is an adapted pressure. This costs up to $2|V|$ steps of exact CG.

Instead take one ordinary solve, at most $|V|$ steps, and subtract the appropriate weighted means. Both adapted pressures have the same work and slope. Indeed, their difference belongs to $ker A_g$ and vanishes on any component with positive storage at either endpoint. Common null components affect neither quantity. Hence every reading, window and final baseline report agrees.

For the same 323 valid and seven invalid lines, the block and component programs took 158.324 s and 5.722 s in the archive and 190.267 s and 8.695 s in a replay. Their outputs were byte-identical. The scheduled variant used only the 323 valid inputs, taking 5.681 s and 7.954 s. These are single wall-time batches including startup on arm64 Darwin 27.2.0, Python 3.9.6 and Lean 4.19.0 with other jobs running. Fewer probes need not reduce elapsed time proportionally.

== Share denominators over a vector

A separate exact algorithm clears denominators in $A$ and the initial residual $r_0=b-A p_0$ by positive integers $M,L$. Let $overline(A)=M A$, initialize $X=0$, $s=1$, $R_c=D=L r_0$ and stop at $R_c=0$. For a nonsolved state put $c=D^T overline(A) D$, $j=R_c^T D$ and update
$
 s'=(c s)/a, quad X'=(c X+j D)/a, quad R'_c=s' L r_0-overline(A) X', \
 D'=(s' j R'_c+s ((R'_c)^T R'_c)D)/b'.
$
Here $a$ divides $c s$ and all entries of $c X+j D$, and $b'$ divides every direction numerator. Both are positive. The implementation takes greatest common divisors and omits the direction update on termination.

#slot([Theorem 10.])[
These integer states decode to exact ordinary CG, with
$ p=p_0+M X/(L s), quad r=R_c/(L s), quad d=(R_c^T R_c)D/(L s j) $
before termination. The finite grade criterion is unchanged.
]

#proof[Initially $r=d=r_0$. Substitution gives $alpha d=M j D/(L s c)$, yielding $X'$ and $s'$. Recomputing $r'$ gives $R'_c$. Clearing denominators in $r'+beta d$ gives the direction numerator up to positive scale. Since $(r')^T d'=(r')^T r'$, the next decoding restores that scale. All required divisions are exact.]

#tgrid((1fr,auto,auto,auto,auto,auto,auto),
  [Graph, $t$], [Steps], [Bits], [Fraction ms], [Integer ms], [Ratio], [Replay],
  [Plain, $1/2$], [5], [24], [5.70], [1.00], [5.30], [2.86],
  [Mixed, $0$], [17], [3,503], [305.73], [38.12], [7.98], [9.92],
  [Mixed, $1/2$], [27], [10,090], [2,666.44], [455.01], [5.88], [7.40],
  [Tiny, $7/16$], [27], [16,398], [7,062.44], [941.73], [8.00], [6.35],
  [Swap, $9/16$], [27], [12,233], [2,922.08], [441.12], [6.44], [7.73],
)
#caption([Table 8.])[Separate Python study, 48 cells for Plain and 27 otherwise. Times are original wall medians. Ratios are medians over four alternating pairs. Bits count stored state, excluding intermediate products. Python 3.12.14 ran under concurrent load on arm64 Darwin 27.2.0. Timing includes integer setup and the final residual check. In one Plain replay the integer version lost, taking 22.78 ms against 4.70 ms. We matched 96 partial solves and four zero-residual cases. Rational-fraction hardware for CG was studied in [26].]


#linebreak-section(19,[Scope and reproducibility])

For the pressure stage, continuity certifies one part of the calculation. The saved face defect determines whether the residual is also a pressure residual. A circulation makes this distinction consequential even at an exact pressure. A practical implementation should retain the flux that actually entered its energy ledger. Reconstructing it later from pressure silently drops the signed defect term of Theorem 4.

The variable-density splitting of Dodd and Ferrante [27] uses a constant-coefficient Poisson solve. Our comparison keeps the frozen variable-coefficient operator in the final residual and exploits exterior layers. Ham and Iaccarino [28] analyze energy effects of collocated pressure reconstruction. Our sign concerns the difference of quadratic drops on one fixed graph. The present measurements compare neither program with our code. They also cannot establish priority or a speed advantage over C-ISMAC or C-HSMAC.

#lead([Boundary of the result.])[
Any nonnegative storage is allowed in the graph theory. A pressure storage parameter by itself does not specify a Mach number. Reconstructing physical heating in a three-phase shock–vortex interaction would require the conservation laws, equations of state, interface and shock laws, transport, viscous and thermal terms, and time integration. The estimates here control a discrete algebraic error. They give no bound on that model error or on the error to a continuum solution.
]

== Guide to the formal results

#tgrid((108pt,1fr),
 [Claim], [Selected files in #mono[proofs/formal], omitting the extension],
 [Proposition 1], [#mono[FaceFusion] and #mono[FluxBound] in the supplement],
 [Theorem 2], [#mono[PressureWorkSolver], #mono[PressureWorkCG]],
 [Theorem 3], [#mono[PressureWorkErrors], #mono[PressureWorkCircle]],
 [Theorems 4 and 5], [#mono[PressureWorkSigned], #mono[PressureWorkEnvelope]],
 [Section 6], [#mono[PressureWorkScaled], #mono[PressureWorkMain]],
 [Theorem 6], [#mono[PressureWorkMinimax], #mono[PressureWorkRigid]],
 [Theorem 7], [#mono[PressureExactRational], #mono[PressureExactIrrational]],
 [Theorem 8], [#mono[PressureExact], #mono[PressureExactScheduled]],
 [Theorem 9], [#mono[PressureExactCertificate], #mono[PressureExactDual]],
 [Theorem 10], [#mono[PressureWorkEncodedRun], #mono[PressureWorkIntegerCG]],
)
#caption([Table 9.])[The main roots are #mono[PressureWorkMain], #mono[PressureExactObstruction], #mono[PressureExactScheduled] and #mono[NumericInput]. The separate predictor root is #mono[FaceFusion]. The two #mono[claims.tsv] files map the claims to 136 and 21 declarations respectively.]

#tight[
Lean 4.19.0 and the pinned mathlib revision in the records were used. The main closure spans 168 local modules and the supplement six. Each audit checked theorem dependencies, permitting only propositional extensionality, classical choice and quotient soundness, and replayed the theorem proofs in the kernel. The audits do not verify the I/O driver, binary64 arithmetic, integer implementation or interpretation of a measured time. The translated intervals of §16 are a direct calculation from the definition, tested separately.
]

== Reproducing the experiments

The companion directory #mono[examples/pressure-correction] contains the raw comparisons, scripts and input specifications. Run #mono[check.py] for the archived tables. The documented Lean runner emits or checks the rational certificates. The native grid replay requires the recorded software and hardware paths for bitwise matching. The sensitivity test and timing repeats have separate drivers. The manuscript and proof development used AI assistance and await independent review.


#pagebreak()
= References

#let bibitem(no, body) = block(above: 5pt, below: 5pt, width: 100%,
  grid(columns:(25pt,1fr), [#head("[" + str(no) + "]")], [#body]))

== Collocated prediction and pressure updates

#bibitem(1,[S. Ushijima, M. Takemura and I. Nezu. #link("https://doi.org/10.2208/journalam.5.133")[Implicit computational method for incompressible flows with collocated grid system]. _Journal of Applied Mechanics_, JSCE 5 (2002), 133–140.])

#bibitem(2,[S. Ushijima and I. Nezu. #link("https://doi.org/10.2208/jscej.2002.698_11")[Computational method for free-surface flows on collocated grid with moving curvilinear coordinates]. _Doboku Gakkai Ronbunshu_ 698 (2002), 11–19.])

#bibitem(3,[S. Ushijima, Y. Okuyama and I. Nezu. #link("https://doi.org/10.2208/journalam.6.185")[Implicit computational algorithm for 3D incompressible flows with collocated grid system and its parallelization]. _Journal of Applied Mechanics_, JSCE 6 (2003), 185–192.])

#bibitem(4,[R. Motonishi and S. Ushijima. #link("https://doi.org/10.2208/jscejj.22-15029")[Preconditioning for pressure computations in numerical predictions of density currents]. _Japanese Journal of JSCE_ 79(15) (2023), 22-15029.])

#bibitem(5,[R. Motonishi and S. Ushijima. #link("https://doi.org/10.2208/jscejj.23-15020")[Pressure computations of incompressible density flow on collocated grid using 3D multigrid preconditioning]. _Japanese Journal of JSCE_ 80(15) (2024), 23-15020.])

#bibitem(6,[S. Ushijima and N. Kuroda. #link("https://www.jstage.jst.go.jp/article/journalam1998/11/0/11_0_769/_pdf")[Numerical prediction of shielding effects on fluid-forces acting on complicated-shaped object]. _Journal of Applied Mechanics_, JSCE 11 (2008), 769–778.])

#bibitem(7,[K. Aoki, S. Ushijima, N. Miyagi and D. Toriu. #link("https://doi.org/10.2208/jscejam.70.I_289")[Parallel 3D computational method for compressible fluids with high and low Mach numbers]. _Journal of Japan Society of Civil Engineers_, Series A2 70(2) (2014), I_289–I_296.])

#slot([Comparison with the published stages.])[
Reference [1] places the known pressure at the cell boundary in the predictor. Reference [2] uses repeated velocity and pressure corrections on moving curvilinear coordinates. Reference [3] combines the two stages with fifth-order QSI transport and parallel domain decomposition. Proposition 1 isolates the linear changes of variables at frozen coefficients. The present tests use none of the moving geometry, transport schemes or parallel domain partitions of those papers.

References [4, 5] investigate two iteration counts. A preconditioner can change both an inner pressure solve and the number of outer corrections. Their results motivate reporting the physical divergence after recovery. The benchmark in §§11–16 starts at a prescribed face field, solves a single frozen pressure equation and ends at that recovery check. Its iteration column counts only inner steps. Comparing total time steps would require fixing both outer algorithms as well.
]

== Krylov spaces and exact solves

#bibitem(8,[M. R. Hestenes and E. Stiefel. #link("https://doi.org/10.6028/jres.049.044")[Methods of conjugate gradients for solving linear systems]. _Journal of Research of the National Bureau of Standards_ 49(6) (1952), 409–436.])

#bibitem(9,[K. Hayami. #link("https://arxiv.org/abs/1809.00793")[Convergence of the conjugate gradient method on singular systems]. NII Technical Report 2018-001E. arXiv 1809.00793, revised 2020.])

#bibitem(10,[NLA-lib. #link("https://nla-lib.org/explore/algorithms/conjugate-gradient/analyses/exact/")[Exact CG]. Online mathematical exposition and Lean theorem index for the positive definite case.])

== Geometric error identities and graph estimates

#bibitem(11,[W. Prager and J. L. Synge. #link("https://doi.org/10.1090/qam/25902")[Approximations in elasticity based on the concept of function space]. _Quarterly of Applied Mathematics_ 5(3) (1947), 241–269.])

#bibitem(12,[I. Anjam and D. Pauly. #link("https://arxiv.org/abs/1403.2560")[Functional a posteriori error equalities for conforming mixed approximations of elliptic problems]. arXiv 1403.2560 (2014).])

#bibitem(13,[W. Xu and L. T. Zikatanov. #link("https://arxiv.org/abs/1705.00123")[Adaptive aggregation on graphs]. arXiv 1705.00123 (2017).])

#bibitem(14,[X. Hu, K. Wu and L. T. Zikatanov. #link("https://arxiv.org/abs/2007.00189")[A posteriori error estimates for solving graph Laplacians]. arXiv 2007.00189, revised 2021.])


#pagebreak()
= References continued

== Minimax, matrix pencils and rational search

#bibitem(15,[M. Sion. #link("https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf")[On general minimax theorems]. _Pacific Journal of Mathematics_ 8(1) (1958), 171–176.])

#bibitem(16,[V.-B. Nguyen and T. N. Nguyen. #link("https://arxiv.org/abs/2302.14352")[Positive semidefinite interval of matrix pencil and its applications for the generalized trust region subproblems]. arXiv 2302.14352 (2023).])

#bibitem(17,[D. Henrion, S. Naldi and M. Safey El Din. #link("https://arxiv.org/abs/1802.02834")[Exact algorithms for semidefinite programs with degenerate feasible set]. arXiv 1802.02834, revised 2020.])

#bibitem(18,[V. Kolmogorov, S. Naldi and J. Zapata. #link("https://arxiv.org/abs/2405.13625")[Certifying solutions of degenerate semidefinite programs]. arXiv 2405.13625, revised 2025.])

#bibitem(19,[M. Safey El Din and L. Zhi. #link("https://arxiv.org/abs/0910.2973")[Computing rational points in convex semi-algebraic sets and SOS decompositions]. arXiv 0910.2973 (2009).])

#bibitem(20,[SECQUOIA, agent-swarm-research. #link("https://github.com/SECQUOIA/agent-swarm-research/blob/main/minlp-notes/research-20260927/one-parameter-spectrahedral-fields-review.md")[Independent review of one-variable rational singleton spectrahedra]. Public repository note, 28 September 2026. Nonrefereed.])

#bibitem(21,[C. Weyers and N. V. Vinodchandran. #link("https://doi.org/10.4230/LIPIcs.MFCS.2026.35")[Fast rational search via Stern–Brocot tree]. _MFCS 2026_, LIPIcs 386 (2026), article 35, 1–17.])

#slot([Two distinctions about rationality.])[
The feasible set in [16] can reduce to one point. References [17–19] address degenerate feasibility or rational points more generally, where even nonempty sets may lack rational points. Theorem 7 supplies the missing existence property for contact in the specific pressure family. Reference [20] is a public technical comparison and provides no evidence of priority.

The unknown in [21] is rational from the outset. Its comparison queries use bounded numerators and denominators in the problem specification. Our probe solves a linear system to obtain two rational numbers at a chosen parameter, and strict decisions may occur at an irrational peak. A bound on calls alone is consequently insufficient for comparing computational cost.
]

== Fast elliptic solvers, arithmetic and energy

#bibitem(22,[P. Costa. #link("https://doi.org/10.1016/j.camwa.2018.07.034")[A FFT-based finite-difference solver for massively-parallel direct numerical simulations of turbulent flows]. _Computers & Mathematics with Applications_ 76 (2018), 1853–1862.])

#bibitem(23,[P. Costa. #link("https://doi.org/10.1016/j.cpc.2021.108194")[A FFT-accelerated multi-block finite-difference solver for massively parallel simulations of incompressible flows]. _Computer Physics Communications_ 271 (2022), 108194.])

#bibitem(24,[D. P. O'Leary and O. Widlund. #link("https://www.cs.umd.edu/users/oleary/reprints/j04.pdf")[Capacitance matrix methods for the Helmholtz equation on general three-dimensional regions]. _Mathematics of Computation_ 33(147) (1979), 849–879.])

#bibitem(25,[J. Chen, Y. Wang, W. Wang and Z. Tan. #link("https://doi.org/10.1016/j.amc.2024.129086")[A FFT-based DDSIIM solver for elliptic interface problems with discontinuous coefficients on arbitrary domains and its error analysis]. _Applied Mathematics and Computation_ 487 (2025), 129086.])

#bibitem(26,[O. Maslennikow, V. Lepekha and A. Sergyienko. #link("https://kanyevsky.kpi.ua/wp-content/uploads/2017/12/PPAM5_Serg.pdf")[FPGA implementation of the conjugate gradient method]. _Lecture Notes in Computer Science_ 3911 (2006), 526–533.])

#bibitem(27,[M. S. Dodd and A. Ferrante. #link("https://doi.org/10.1016/j.jcp.2014.05.024")[A fast pressure-correction method for incompressible two-fluid flows]. _Journal of Computational Physics_ 273 (2014), 416–434.])

#bibitem(28,[F. Ham and G. Iaccarino. #link("https://web.stanford.edu/group/ctr/ResBriefs/2004/ham_iaccarino.pdf")[Energy conservation in collocated discretization schemes on unstructured meshes]. _Annual Research Briefs_, Center for Turbulence Research (2004).])


#slot([What the FFT comparison isolates.])[
References [22–25] establish a long history of combining fast inverses with geometry or interface corrections. The reduction in §11 uses a constant axial layout outside a strip, harmonic conductances and changed storage products. It leaves a net balance for the constant pressure mode. The implementations in §16 use the same transform sizes, packing and normalization. They differ in Fourier arithmetic. The experiment concerns the effect of that change on stored fields. It establishes no new complexity bound for the FFT.
]
