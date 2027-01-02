#import "_guide_style.typ": *
#show: paper.with(
  id:"WP 18",
  title:"Local tests for rounded impulses between moving spheroids and a staggered fluid",
  short:"Impulse exchange with fixed masses and geometry",
  date:"27 December 2026",
)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4pt),..body))
#abstract[
A simultaneous impulse exchange can increase kinetic energy after rounding even when every proposed impulse satisfies a strict dissipation test. A closed three-cell example reverses the sign without a single rounding tie. We derive an independent test for retaining all destinations of one marker or dropping them together. A variance identity gives the exact excess over the retained lower bound. For unrounded exchange we bound the common Krylov grade for exact slip removal and finite resistance, and obtain a sharp velocity-error estimate from the residual. The analysis fixes the geometry, cell masses and body inertias for one exchange. It allows any finite number of overlapping interpolation stencils. We give Lean proofs and separate rational tests, including a three-dimensional reversal with 48 positive weights.
]

#mini[Keywords #h(4pt) Staggered grid · Energy balance · Rounding · Conjugate gradients · Lean]

= 1#h(.65em)What is being tested?

Suppose a fluid cell and a rigid body exchange momentum in parallel with many other bodies. The body samples the old velocity, then returns impulses through the same interpolation stencil. The linear work is easy to assign to individual samples. The quadratic cost of changing a shared face velocity depends on every impulse sent to that face.

#lead[Decision.][After rounding the contributions destined for several cells, can a marker decide whether to take the entire exchange without knowing the other markers’ final decisions?]

We study a finite, inertial exchange law. Velocities and masses may vary between cells. Fixed outer faces have zero normal velocity. The fluid still occupies the volume sampled by a body. A point inside a spheroid is an integration point for its kinetic energy, with no prescribed surface traction. Neither a displaced-fluid correction nor a heat partition is implicit in our kinetic balance.

== Relation to prior work

Constrained collections of points and iterative mobility solves are familiar from rigid multiblob methods \[1\]. Adjoint interpolation and spreading play a central role in immersed-boundary energy balance \[2\]. We use these ideas on a finite staggered graph. Our question concerns a lower bound that survives independent rounding of marker-to-cell contributions, together with a test of the part that a finite-resistance solver leaves unresolved. We make no priority claim for cubature, adjoint transfer or shifted Krylov spaces.

#drawing[#grid(columns:(1fr,24pt,1fr,24pt,1fr),align:horizon,
  block(inset:8pt,radius:4pt,width:100%,height:64pt,fill:tint)[#head[1\. Sample] \ #mini[Interpolate the old fluid velocity at six points per spheroid.]],
  align(center)[$arrow.r$],
  block(inset:8pt,radius:4pt,width:100%,height:64pt,fill:tint)[#head[2\. Round] \ #mini[Split each impulse over up to eight cells. Round each scalar.]],
  align(center)[$arrow.r$],
  block(inset:8pt,radius:4pt,width:100%,height:64pt,fill:tint)[#head[3\. Test] \ #mini[Accept or drop all cells of that marker on both sides.]],
)]
#caption[Figure 1.][An acceptance decision precedes every velocity update. The load used by the test still includes the rejected markers.]

#linebreak-section(2)[The cost of an arbitrary impulse]

Use twice kinetic energy $K$ throughout. For a uniform spheroid of mass $M$, equatorial and polar radii $a,c$ and unit symmetry axis $n$, write $S=a I+(c-a)n n^top$. Six equally weighted offsets and their velocities are
$ r_q = plus.minus sqrt(3\/5) S e_j, quad mu_q=M/6, quad
  s_q = v + omega times r_q, quad j=1,2,3. $
The offsets have zero first moment and second moment $(M/5)S^2$. Their sum integrates every quadratic and odd part under the normalized spherical-coordinate rule transported by $S$. In particular they reproduce $M abs(v)^2 + omega dot I_b omega$ with the spheroid inertia $I_b$.

For arbitrary marker impulses $J_q$, the linear and angular impulses on each body are $sum_q J_q$ and $sum_q r_q times J_q$. Let $Delta s_q$ denote its resulting marker velocity increment. In the mass inner product the rigid increments are the orthogonal projection of $J_q / mu_q$ onto the space of rigid motions. The excess cost from ignoring that projection is
$ R(J) = sum_q mu_q abs(Delta s_q-J_q/mu_q)^2. $

== Fluid and wall reactions

Cell $i$ has mass $m_i>0$. The nonnegative coefficients $h_(i f)$ sum to one in each coordinate direction. A face has a positive mass $M_f$, coordinate vector $e_f$ and signed scalar velocity $u_f$. Use nonnegative marker weights with $sum_i w_(i q)=1$. Define
$ U_i=sum_f h_(i f) u_f e_f, quad M_f=sum_i h_(i f)m_i, quad
  delta_q=sum_i w_(i q) U_i-s_q, $
$ P_i=sum_q w_(i q) J_q, quad p_f=sum_i h_(i f) P_i dot e_f. $
Each free velocity changes by $-p_f/M_f$. Fixed faces instead book wall impulse $-p_f e_f$. Total linear momentum including this account is preserved. If face-to-cell displacements are parallel to their normals, the remaining angular impulse including walls is
$ sum_q (X_q - sum_i w_(i q) x_i) times J_q, $
where $X_q$ and $x_i$ are the marker and cell positions. The expression diagnoses a loss of linear position reproduction near a clamped boundary.

== The identity behind the test

Write $V(a,y)= (sum a_k) sum a_k abs(y_k)^2-abs(sum a_k y_k)^2$. This equals $sum_(k<l) a_k a_l abs(y_k-y_l)^2$. No division by total load is needed. The same identity handles vector and scalar responses, including an empty stencil. In Section 3 it is applied twice, once at the cell and once at the face.

#linebreak-section(3)[Shared loads and independent decisions]

Set $beta_(i q)=w_(i q) mu_q$, $sigma_i=sum_q beta_(i q)$ and $D_q=1+sum_i w_(i q) sigma_i/m_i$. Define the face excess from all cell deposits $P$ by
$ F(P)=sum_f V((h_(i f)m_i)_i, (P_i dot e_f \/ m_i)_i)/M_f
  + sum_(f " fixed") p_f^2/M_f. $
Write $cal(L)$ for the decrease in $K$. In an unrounded transfer put $C(J)=sum_i V((beta_(i q))_q,(J_q \/ mu_q)_q)/m_i$.
#lead[Theorem 1.][Every simultaneous impulse satisfies
$ cal(L) = sum_q (2 delta_q dot J_q - D_q abs(J_q)^2/mu_q) + R(J)+C(J)+F(P). $]

#proof[Adjoint transfer pairs the linear work with the slip. The body cost is $sum_q abs(J_q)^2/mu_q-R(J)$. Adding $F$ to the free-face cost gives $sum_i abs(P_i)^2/m_i$. Adding $C$ to the latter gives $sum_q (D_q-1) abs(J_q)^2/mu_q$. These equalities follow by expanding the two variances.]

Consequently $J_q=theta mu_q delta_q/d_q$, $d_q>=D_q$, guarantees a decrease of at least $sum_q mu_q theta (2-theta) abs(delta_q)^2/d_q$. For $d=D$ the choice $theta=1$ maximizes the separable lower bound over all impulses. The interval $0<=theta<=2$ is sharp for this class. In one cell with free faces, uniform fluid velocity and stationary bodies, the nonnegative excesses vanish.

== A column of rounded contributions

Let $A_(i q)$ be the actual rounded impulse. Require zero where $beta_(i q)=0$ and interpret a zero-over-zero cost as zero. Compute $hat(sigma)_i >= sigma_i$ *once before any rejection*. Use the same retained contributions for both partners.
#lead[Theorem 2.][Keep column $q$ precisely when
$ G_q = 2 sum_i (U_i-s_q) dot A_(i q) -
  sum_i (1+hat(sigma)_i/m_i) abs(A_(i q))^2/beta_(i q) >= 0. $
The simultaneous decrease is at least $sum_q max(0,G_q)$. This maximizes the separable guarantee among all column subsets.]

#proof[Apply the variance identity across cells at each marker and across markers at each cell to the retained array. Both variances are nonnegative. The remaining excesses are $R$, $F$ and the nonnegative load slack from $hat(sigma)-sigma$. Zeroing a column removes its own summand and changes none of the other tests.]

#linebreak-section(4)[A sign change without a rounding tie]

Choose an impulse lattice with spacing $1/L$, $L=2^22$, and set $theta=1$. Use a spheroid of mass $3/4$ aligned with the $x$ axis. The scaled radii $sqrt(3\/5) a$ and $sqrt(3\/5) c$ are $3/8$ and $1/32$. Cell centers are at integer coordinates. Outer faces are fixed. The $x$ faces between the first two cell columns carry speed $96/L$. All other speeds vanish.

== Three closed cells

Take a $3 times 1 times 1$ grid with masses $(3/16,3/16,9/16)$ and the body at $(7/4,0,0)$. This is a reduced geometry. All six points have $d_q=D_q=2$. In the stationary case the nominal lower bound, scaled by $L^2$, is $1737/32$. After componentwise nearest rounding the impulses come exclusively from a stationary cell. The linear work vanishes. The quadratic costs on the body and the fluid are $48$ and $24$ in these units.

#tbl((2.7fr,1.7fr,1fr,1fr,1fr),
  [Configuration], [Ideal decrease], [Rounded], [Dropped], [Kept],
  [Three cells, at rest], [$4348797/65536$], [$-72$], [6 of 6], [0],
  [Three cells, $v_x=-11/L$], [$15879261/65536$], [60], [1 of 6], [60],
  [Interior of $4^3$ cells], [92.72453], [$-66$], [6 of 6], [0],
)
#caption[Table 1.][Changes in twice kinetic energy, scaled by $L^2$. A negative decrease means the system gained energy. The first row has a Lean proof. All three are checked by exact rational arithmetic.]

== An interior case in three dimensions

Place the stationary body at $(7/4,257/128,257/128)$ in a $4^3$ grid of unit masses. All 48 interpolation weights are positive. Each of the 144 scalar entries is more than $1/17$ of a tick from a rounding boundary. Each marker receives $(1/L,0,0)$ from the same cell $(2,2,2)$. Two free faces contribute 18 units of cost, and the body adds 48. The angular impulse defect is $(0,3/64,-3/64)/L$. No position was clamped.

#drawing(height:92pt)[
  #place(dx:122pt,dy:0pt,mini[Energy gain])
  #place(dx:276pt,dy:0pt,mini[Energy loss])
  #place(dx:227pt,dy:15pt,line(end:(0pt,71pt),stroke:.65pt+grey))
  #for (i,name,a,b) in ((0,"Closed cells",66.36,72),(1,"Interior",92.72,66)) {
    let y=21pt+i*37pt
    place(dx:0pt,dy:y+4pt,head(name))
    place(dx:227pt,dy:y,rect(width:a*1.54pt,height:10pt,fill:teal))
    place(dx:231pt+a*1.54pt,dy:y - 1pt,mini(str(a)))
    place(dx:227pt - b*1.54pt,dy:y+11pt,rect(width:b*1.54pt,height:10pt,fill:rust))
  }
]
#caption[Figure 2.][Unrounded transfer (green) versus the same transfer rounded independently by destination (orange). The vertical line marks zero. Both guarded updates stop there.]

== Price of a local guarantee

Change only the rigid speed in the three-cell example to $-21/(2L)$. Enumerating all 64 subsets, the local rule gives the largest lower bound $13/25$ and realizes 19. Taking all six gives 54. The best actual decrease is 55. Thus the guarantee has a measurable cost even before considering floating-point evaluation of the test.

#linebreak-section(5)[One Krylov space for two exchange laws]

Return to unrounded transfer. Let $T J$ be the reduction in marker slip. It is the sum of the body increment and the interpolated loss of face velocity. Adjointness gives $Q(J)=J^top T J$, equal to the mass and inertia norm squared of all velocity increments. Thus $T$ is symmetric positive semidefinite. Its nullspace consists exactly of impulses causing no velocity change. A fixed wall has zero velocity, so a null impulse does no linear work. The original slip $delta$ is therefore orthogonal to this nullspace.

Let $P=op("diag")(mu_q/d_q)$ on each component, $H=P^(-1)$, $A=P T$ and $b=P delta$. Then $A$ is self-adjoint in the $H$ inner product. Theorem 1 gives $0<=Q(J)<=norm(J)_H^2$ when $d>=D$. Consider
$ (A+t I)J=b. $
At $t=0$ a solution removes slip. Even if the impulse is nonunique, all solutions deliver the same velocities. At $t>0$ the impulse is unique, with remaining slip $delta'$ satisfying $P delta'=t J$. This specifies a model of finite resistance.

#lead[Theorem 3.][In exact arithmetic from zero, every shift $t>=0$ has the same Krylov grade $g$. Weighted conjugate gradients terminate after $g$ updates, where
$ g <= op("rank")(A) <= min(18 N_b,6 N_b+N_f). $
Here $N_b$ counts bodies and $N_f$ counts free scalar faces.]

#proof[Consistency places $b$ in the range of $A$. That range is invariant and the restriction to it is positive definite. The first $k$ powers of either operator span the same space by expanding the shift and its inverse substitution \[3\]. The polynomial degree at which the spaces stabilize gives the exact solution step. Finally the map factors through six velocities per rigid body and the free face velocities.]

For $J_1=P delta$ and $a=J_1^top delta>0$ the first step is $a J_1/(Q(J_1)+t a)$. With zero shift this is the exact line maximum of the decrease. If $b=0$, zero steps suffice. The rank bound makes no promise for restarted solvers or floating-point iteration.

== A residual in velocity units

For $t>0$, write $e=J^star-J$, $r=b-(A+t I)J$ and $R_2=norm(r)_H^2$. The error in the delivered velocity satisfies
$ Q(e) <= R_2/c(t), quad c(t)=cases(4t & 0<t<=1, (1+t)^2 & t>=1). $

#lead[Sharp velocity bound.][This estimate uses an arbitrary candidate impulse and a residual. The unshifted problem is excluded. As $t$ decreases to zero the denominator decreases to zero, even when the computed velocities remain bounded.]

#linebreak-section(6)[Sharpness, stored data and reproduction]

#proof[For $t<=1$ the slack $R_2-4t Q(e)$ is $norm((A-t I)e)_H^2$. For $t>=1$ the slack $R_2-(1+t)^2 Q(e)$ is
$ norm((A-I)e)_H^2 + (t^2-1)(norm(e)_H^2-Q(e)). $
Both are nonnegative. In the one-cell uniform mode with body-to-fluid mass ratio $k>0$, choosing $d=(1+k)/min(t,1)$ attains equality. This proves sharpness over the class allowing $d>=D$.]

Suppose the actual written velocities differ from the ideal application of the candidate $J$ by a squared mass and inertia norm $E$. For any $p>0$ their squared error relative to the exact resistance update is bounded by
$ (1+p) E + (1+1/p) R_2/c(t). $
All inputs can be obtained without computing $J^star$. The error in evaluating $E$ and $R_2$ must itself be enclosed for a rigorous floating-point implementation. The marker acceptance test concerns impulses before writing the updated velocities. It does not certify the signs of rounded energy differences after that write.

== Checks and limits

Two rigid bodies with two free faces give 36 impulse unknowns and rank 14. Exact elimination and weighted CG agree on the velocities. All four shifts $0,1/4,1,3$ terminate at step 12. For $t=1$ the first-step velocity error squared is 0.00316998 against a bound of 0.00332301. After convergence and quantization, the measured error and bound are $2.90448273 times 10^(-12)$ and $2.90448342 times 10^(-12)$. Decimals summarize exact fractions.

#tight[
#slot[Evidence.][From `research`, run `python3 verify.py marker-rule`. The root `GrainExchangeMain` exposes the proposal, guarded, solver and implicit results. Its 104 modules contain 1,134 named theorems. Audit and kernel replay agree on 2,180 proof declarations. The numerical checks run from `examples/marker-rule/cascade_grain_exchange.py`. Model statements, source mappings, records and the separate scope of the GPU code are given in `records/marker-rule`. AI assistance was used in analysis, implementation, proofs and writing.]
]

#tight[#slot[Scope.][The graph represents one inertial exchange. The proof does not identify the stencil with a resolved surface, or include a subsequent pressure correction, contact, gravity, translation or rotation of the body. The exact examples use no time integration.]]

== References
#tight[
#ref(1)[F. Balboa Usabiaga et al. (2016). Hydrodynamics of suspensions of passive and active rigid particles. #link("https://arxiv.org/abs/1602.02170")[arXiv 1602.02170].]
#ref(2)[Y. Bao et al. (2017). An immersed boundary method with divergence-free velocity interpolation and force spreading. #link("https://arxiv.org/abs/1701.07169")[arXiv 1701.07169].]
#ref(3)[B. Jegerlehner (1996). Krylov space solvers for shifted linear systems. #link("https://arxiv.org/abs/hep-lat/9612014")[hep-lat/9612014].]
]
