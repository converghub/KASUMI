#import "style.typ": *
#show: paper.with(
  id:"WP 16",
  title:"Joint error bounds for stored velocity and kinetic energy on a wall grid",
  short:"Two residual flows and one projection",
  date:"27 December 2026",
)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4pt),..body))
#block(inset:(x:0pt,y:3pt))[
#label[Abstract] \
The velocity written by a pressure solver can have less kinetic energy than the exact projection of the same input. Residual size alone gives little guidance about this sign. We use two flows with prescribed integer divergences to enclose both the kinetic energy error and the squared velocity error. Their joint region retains the fact that the same unknown orthogonal projection acts on both flows. It supplies all linear contrasts after the check, with sharp directional width in a projector-only relaxation. We also split the change into five terms and ask how much of this split survives ambiguity in the order of floating-point operations. A Lean proof connects incidence checks and an integer square root to the bounds. In 13 three-dimensional wall snapshots, four contrasts that separate intervals leave undecided are certified without additional pressure iterations. The thirteen final reports cover 70,318,947 open faces.
]
#mini[Keywords #h(5pt) Equilibrated flux · Projection · Rounding · Error ellipse · A posteriori verification]

= 1#h(.65em)Two different questions about a saved field

Suppose a fluid solver reads a predicted face field $u$, estimates pressure and writes a corrected field $v$. The actual change $E(v)-E(u)$ is computable directly. A negative change does not determine how much more or less energy survives than would survive an exact solve. Even the equation $G^top v=0$ cannot answer that question. Rounding may have changed a component parallel to the space of divergence-free velocities.

#lead[Two targets.][Let $P$ be orthogonal projection onto that space for the face mass inner product. Put $E(w)=norm(w)^2/2$. We seek simultaneous bounds for
$ K=E(v)-E(P u), quad D=norm(v-P u)^2. $
In the Lean interface `kinetic` is $2K$, whereas `distanceSq` is $D$.]

At 27,648 fixed spheres, the computed pressure alone leaves a positive excess of about $2.47 times 10^(-5)$ in grid units. After writing the velocities the error is about $-0.01027$. The velocity error remains nonzero in both cases. We will locate the change of sign without a reference pressure. The comparison holds for one projection of the supplied field. Moving boundaries, thermodynamic heating and accumulated trajectory error require other balances.

#slot[Method.][The two flows live on the same open faces. One balances the divergence remaining in a candidate projection. The other balances a combination involving the written field. Rotating the combination in the analysis requires no new grid work. On a graph with $n$ cells and $m$ open faces, a forest traversal and the replay use $O(n+m)$ scalar operations for a fixed number of loads, before accounting for integer bit lengths.]

The proof is independent of how a pressure was proposed. The reconstruction may stop at an arbitrary iterate. A proposal that fails the integer checks provides no certificate.

#linebreak-section(2)[A pressure correction with a checkable witness]

Choose an orientation for each open face of a finite graph, counting it once. Define $(G p)_(i j) = p_j-p_i$, $B=G^top$ and $J=W G$ with $W$ positive diagonal. Use $chevron.l u,v chevron.r=u^top W^(-1)v$. In particular
$ chevron.l u,J p chevron.r = (B u)^top p, quad ker B = (im J)^perp . $
Here $P$ projects onto $ker B$ and $Q=I-P$ onto the pressure corrections. The system $B J p_* = B u$ is consistent since $B J$ is symmetric with nullspace $ker G$. Any two solutions give the same correction $J p_* = Q u$. Each connected component can have its own gauge, including isolated cells. We use the finite-graph result in WP 11 \[1\].

#lead[Theorem 1 · Two characterizations.][For a trial pressure $a$ write $c_0=u-J a$. Its squared error with respect to the exact projected field satisfies
$ norm(c_0 - P u)^2 = min_(B h=B c_0) norm(h)^2
  = max_t (2 t^top B c_0 - norm(J t)^2). $
For any $t$, set $L=2 t^top B c_0 - norm(J t)^2$. A flow $h$ with $B h=B(c_0-J t)$ certifies the inclusion
$ norm(c_0-P u)^2 in [max(0,L), L+norm(h)^2]. $]

#proof[The minimum-norm member with the given divergence is $Q c_0=c_0-P u$. All other members differ by a vector orthogonal to that one. The difference between its squared norm and the dual objective is $norm(Q c_0-J t)^2$. This vanishes for $t=p_*-a$. In the interval statement, $Q c_0-J t=Q h$, whose squared norm is at most $norm(h)^2$.]

== Routing on a disconnected pressure grid

Take any spanning tree in each fluid component. For an integer load $B c$, accumulate the load of each subtree and put that amount on the edge entering it, adjusting signs for orientation. Every interior balance then holds. The root balance follows from componentwise cancellation. This constructs a flow for every such load. A checker can ignore the traversal and simply recompute every incident sum. There is no mesh regularity constant.

The use of complementary fields follows a long tradition of energy identities and equilibrated flux reconstruction \[2,3\]. We exploit a discrete setting where an integer balance can be checked without tolerance. The new question here is how much information about a _pair_ of outputs one can retain from two such reconstructions.

== Why a pressure residual alone misses a term

Put $v=c_0+r$. Even with the original exact right-hand side,
$ 2K=norm(c_0-P u)^2+2 chevron.l c_0,r chevron.r +norm(r)^2. $
The last two terms are known if $u,a,v$ are saved. The first is nonnegative. A residual bound narrow enough to isolate its magnitude may certify the sign. The related quantity $D$ involves the additional cross term $chevron.l P u,r chevron.r$. It cannot in general be recovered from $K$ alone. This motivates a second residual flow.

#linebreak-section(3)[Two loads, one orthogonal projection]

For the second load use $z=2v-u$. In addition to the saved pressure $a$, allow trial pressures $p$ and $t$ for $u$ and $v$. Set $c=u-J p$ and $c_z=z-J (2t-p)$. Obtain any flows $h,k$ with $B h=B c$ and $B k=B c_z$. Compute
$ A=norm(h)^2, quad R=norm(k)^2, quad C=chevron.l h,k chevron.r, $
$ S=norm(v)^2-norm(c)^2, quad F=norm(v)^2-chevron.l c,c_z chevron.r. $
The executable uses the name `B` for the scalar $R$. Here $B$ denotes the incidence operator throughout.

#lead[Theorem 2 · Joint region.][Let $x=2K-S$ and $y=D-F$. Then
$ x=norm(Q h)^2, quad y=chevron.l Q h,Q k chevron.r, $
$ 0<=x<=A, quad (2y-C)^2<=A R, quad
  (A y-C x)^2<= x(A-x)(A R-C^2). $]

#proof[We have $P c=P u$ and $P c_z=P z=2 P v-P u$. The incidence checks give $Q c=Q h$ and $Q c_z=Q k$. Split the two inner products in $S,F$ orthogonally to get the identities. Apply Cauchy–Schwarz to $(2 Q-I)h$ and $k$ for the middle bound. The reflection preserves length. For the last inequality subtract the components parallel to $h$ from $Q h$ and $k$ and apply Cauchy–Schwarz again. For $A=0$ the identities give $x=y=0$ directly.]

== A report using integers only

Choose $T>=sqrt(A R)$ by rounding the square root upward on the integer lattice. With $L_*=max(0,norm(c)^2-A)/2$ and $H_*=min(norm(c)^2,norm(u)^2)/2$ the certified intervals are
$ E(P u) &in [L_*,H_*], \
  K &in [E(v)-H_*,E(v)-L_*], \
  D &in [max(0,F+(C-T)/2),F+(C+T)/2]. $
An upper bound on the velocity error is the square root of the last upper endpoint. Nothing is divided by $A$. The middle inequality of Theorem 2 remains essential at $A=0$. If $C^2=A R$ with $A>0$, the last one reduces the ellipse to a line segment.

#slot[One pressure proposal.][It is enough to take $t=0$ and $k=2(v-c)+h$. Indeed $B k=2B v-B c=B c_z$. A second trial often reduces $R$. If $l$ routes the residual of $v-J t$, set $k=2l-h$. Both choices leave the interval for $K$ unchanged.]

#linebreak-section(4)[Widths in every direction]

The axis-aligned intervals obscure cancellations between $K$ and $D$. Consider a contrast $2 alpha K+beta D$. The coefficients can be chosen after checking the two loads. The same integers suffice.

#lead[Theorem 3 · Support and sharpness.][The contrast lies in an interval with centre and full width
$ m &= alpha (S+A/2)+beta (F+C/2), \
  w &= sqrt(A(alpha^2 A+2 alpha beta C+beta^2 R)). $
In the relaxation that fixes the face inner product, $h$ and $k$ and allows _any_ orthogonal projection in the expressions for $x,y$, this width is necessary. If a unit vector orthogonal to both $h$ and $k$ exists, every point of the joint region of Theorem 2 is attained in the relaxation.]

#proof[Set $d=alpha h+beta k$. The contrast minus its centre is $chevron.l (2 Q-I)h,d chevron.r /2$. The norm of the reflected vector is $sqrt(A)$. Thus twice the absolute deviation is bounded by $sqrt(A) norm(d)$. For nonzero $h,d$ set $r=plus.minus sqrt(A)d/norm(d)$. The projection onto the line through $h+r$ satisfies $(2 Q-I)h=r$. Use the zero projector if $h+r=0$. This realizes both endpoints without an extra dimension. If either vector is zero the width vanishes.

For the entire region seek $b$ with $chevron.l b,h chevron.r=x$, $chevron.l b,k chevron.r=y$ and $norm(b)^2=x$. For $A R>C^2$ the squared norm of the least such vector subject to the two linear equations is
$ (R x^2-2 C x y + A y^2)/(A R-C^2). $
By the ellipse inequality this is at most $x$. In the collinear case with $A>0$ take $(x/A)h$, using $A y=C x$. If $A=0$, take zero. In every case add the needed length along the spare orthogonal direction. Projection onto the line through $b$ then sends $h$ to $b$ and realizes $(x,y)$. Use the zero projector for $b=0$.]

== Interpreting the relaxation

A fixed pressure graph determines its own projection. The sharpness statement discards this information and treats only the common orthogonal action as known. It applies before intersecting with additional side conditions such as $D>=0$. It makes no optimality claim about choice of tree, pressure proposal or a fixed CFD instance.

For $D$ alone the full width before clipping is $sqrt(A R)$, compared with $(A+R)/2$ from treating the sum and difference directions separately. Equality requires $A=R$. For $D-2K$ the width is $sqrt(A) norm(k-h)$, which can vanish even when both marginal intervals have positive length.

#linebreak-section(5)[Five changes and a four-face obstruction]

Let $c_0=u-J a$ use the saved pressure exactly. Denote two intermediate fields by $c_1,c_2$. They can be arbitrary vectors for the following identity.

#lead[Theorem 4 · Linked changes.][The total kinetic change satisfies
$ E(v)-E(u) &= -norm(Q u)^2 / 2 + norm(c_0-P u)^2 / 2 \
  &quad + E(c_1)-E(c_0) + E(c_2)-E(c_1) \
  &quad + E(v)-E(c_2). $
The first two terms have exactly known sum $E(c_0)-E(u)$. Their individual intervals and all three intermediate excesses can use the same unknown $E(P u) in [L_*,H_*]$.]

#proof[The orthogonal decomposition $c_0 = P u + Q c_0$ gives $E(c_0)-E(P u)=norm(Q c_0)^2/2$. Apply the same decomposition to $u$ and telescope the remaining differences.]

== What the five entries mean on the wall grid

Here $W=I$. For an oriented face from $i$ to $j$, let $r_b$ denote rounding to nearest with ties to even in binary format $b$. The candidate evaluation order is
$ c_0=u+a_i-a_j, quad c_1=u+r_32 (a_i-a_j), \
  c_2=r_32 (c_1), quad v=r_16 (c_2). $
The addition in $c_1$ is exact. The first two terms of Theorem 4 measure ideal projection loss and pressure approximation. The last three measure rounding the pressure difference, rounding the addition and writing the face. They need not have the same sign. These are changes to kinetic energy in grid units. There is no implication that any one becomes thermodynamic heat.

== Exact divergence is inconclusive

On a four-cycle orient all edges around the loop. Set $u=(1+4w,1,1,1)$ and $a=(e,3w,2w,w)$. Then $P u=(1+w) bold(1)$ and $c_0=P u+(e,0,0,-e)$. The pressure contribution to $K$ is $e^2$.

For $abs(e)<=1/16384$ nearest binary16 rounding of $c_0$ writes 1 everywhere for $w=1/4096$ and $1025/1024$ everywhere for $w=3/4096$. The midpoint between the two outputs is $1+2/4096$. The perturbation cannot put any component across it. Both saved vectors have zero divergence and $D>0$, yet $K$ is negative in the first example and positive in the second. This includes $e=0$. The small-grid test additionally checks both intermediate binary32 operations for $e=0$ and $1/16384$.

#linebreak-section(6)[Evidence from saved values]

A stored value can be compatible with more than one arithmetic ordering. In addition to the difference-first order, try adding $u$ to $a_i$ first or subtracting $a_j$ from $u$ first. Round each binary operation to binary32 before the binary16 write. Reject any candidate on a face where it misses the saved result.

#lead[Proposition 5 · What is identifiable.][If each axis uses one fixed order and exactly one candidate survives all faces of that axis, the order on it is identified within this model. If each face may choose independently, exact lower and upper pre-write energies are the sums of the respective per-face extrema over the surviving choices.]

#proof[One disagreeing face excludes an axis-wide rule. In the independent case every admissible sum lies between the sums of the extrema. Selecting a minimizer or a maximizer for every finite set of candidates attains either end.]

#slot[Limit of interpretation.][The model assumes nearest-even arithmetic and prescribed formats. A match cannot reveal compiler instructions, hidden precision or GPU register contents. Bounds on the saved $K,D$ and on $E(v)-E(c_0)$ remain valid independently of this interpretation.]

== A replay that avoids a second pressure solve

+ Decode binary16 face values as integers times $2^(-24)$. Rescale to units of $2^(-48)$. A CPU multigrid preconditioned conjugate gradient iteration proposes one or two pressures on that lattice. It starts from the stored pressure for $u$ and from zero for $v$. The original binary32 pressure $a$ remains separate.
+ Route both loads by component. Recompute both incidence equalities on the fine graph. A binary32 right-hand side is checked against permitted evaluation orders, but the load used in the proof is reconstructed from velocities. A rounded load may violate compatibility even on a four-cell graph.
+ Accumulate integer quadratic forms in units of $2^(-96)$. Use an upward integer square root for the cross bound, with width rounding below one lattice unit. Stored binary32 stage values are decoded separately using mantissas and exponents. The independent implementation sums squares directly on the $2^(-149)$ lattice.
+ Reject overflow, failed incidence, inconsistent geometry and mismatched snapshot or proposal fingerprints. The native implementation restricts each axis to 4,096 cells and the total grid to $2^24$ cells. Absolute magnitudes of the face fields and trial pressures must be below 512.

The theorem `q48_snapshot` uses $2^101 dot 2^(-149)=2^(-48)$ to pass between lattices. It assumes integer vectors for the stage values. Correct extraction of those integers, I/O, Metal execution and the checker programs remain outside the Lean kernel.

#linebreak-section(7)[Thirteen wall snapshots]

On the fixed-wall solver of WP 15 \[4\] we recorded the mask, predicted and saved velocities, pressure and right-hand side. Three cases use $96 times 64 times 48$ cells and ten use $192 times 128 times 96$. They include a quiescent control, a partition that splits the fluid into two components, two vane orientations, a pipe and a packed bed. All saved right-hand sides match the reconstructed loads exactly in these data.

#align(center)[#tbl((1.3fr,.7fr,.85fr,.65fr,.92fr,1fr,1fr),
  [Proposals],[Positive],[Negative],[Zero],[Unknown],[$K$ width],[$D$ width],
  [One, 0],[5],[3],[1],[4],[0.332],[0.665],
  [One, 4],[5],[7],[1],[0],[$5.613 dot 10^(-6)$],[$4.735 dot 10^(-4)$],
  [Two, 4],[5],[7],[1],[0],[$5.613 dot 10^(-6)$],[$4.029 dot 10^(-5)$],
  [Two, 16],[5],[7],[1],[0],[$4.829 dot 10^(-21)$],[$2.759 dot 10^(-20)$],
)]
#caption[Table 1.][Signs of $K$ and maximum interval widths rounded upward. The iteration count is a cap per proposed load. At zero iterations the first proposal still uses the saved pressure. Four iterations with a second load reduce the $D$ width by factors from 11.75 to 2,077.37 relative to four iterations with one load across nonzero inputs. Work increases.]

== The packed bed

At tick 240 there are 2,138,112 fluid cells and 6,027,264 open faces. The five entries of the actual change under the difference-first interpretation are shown below. The saved sign follows from the output field alone.

#align(center)[#tbl((1.22fr,.8fr,1fr),
 [Change],[Value],[Information used],
 [Ideal projection],[$-35.88102078951$],[Bound on $E(P u)$],
 [Pressure approximation],[$+2.4703661 dot 10^(-5)$],[Same bound],
 [Pressure difference],[$+3.8489319 dot 10^(-8)$],[First rounding],
 [Velocity addition],[$+5.8691852 dot 10^(-7)$],[Second rounding],
 [Binary16 write],[$-0.010299271$],[Last rounding],
 [Total],[$-35.89129473164$],[Two stored fields],
)]
#caption[Table 2.][Rounded for display. Exact endpoints are rational in `claims.json`. The first two rows share one uncertainty. Treating them as independent overstates the uncertainty of the total.]

The following outer bounds use two proposed loads with at most 16 iterations each:
$ -0.0102739421287865853428 &<= K <= -0.0102739421287865853413, \
 0.0005769013159550747628 &<= D <= 0.0005769013159550747689. $
This gives $norm(v-P u)<=0.024018770076$, or a root mean square error below $9.784 times 10^(-6)$ per open face. Dividing by a certified lower bound on $norm(P u)$ gives relative error at most 0.000216194950. These grid-norm values carry no density or cell volume factor. The smooth-volume error of the eight-voxel spheres lies outside this estimate.

#linebreak-section(8)[A contrast that gains a sign]

The signed contrast associated with the ideal direction is $D-2K=-2 chevron.l P u,v-c_0 chevron.r$, since $c_0-P u$ is a gradient. With no additional iterations, separate interval subtraction loses four signs. Theorem 3 proves them using the same proposals.

#let chart(tag,a,b,c,s,f,l,u) = {
  let q=140pt
  let x(z)=(z - l)/(u - l)*q
  let y(z)=q - x(z)
  let t=calc.sqrt(a*b - c*c)
  let points=range(181).map(n=>{
     let phi=n*2deg
     (x(s+a/2*(1+calc.cos(phi))),y(f+c/2*(1+calc.cos(phi))+t/2*calc.sin(phi)))
  })
  block(width:163pt,height:178pt)[
    #place(top+left,dx:14pt,dy:11pt,rect(width:q,height:q,stroke:.45pt+rule))
    #place(top+left,dx:14pt,dy:11pt,line(start:(0pt,q),end:(q,0pt),stroke:.75pt+rust))
    #place(top+left,dx:14pt,dy:11pt,polygon(..points,stroke:.85pt+teal,fill:tint))
    #place(top+left,dx:0pt,dy:6pt,mini[$D$])
    #place(top+left,dx:146pt,dy:153pt,mini[$2 K$])
    #place(top+left,dx:14pt,dy:153pt,mini(str(l)))
    #place(top+left,dx:17pt,dy:1pt,mini(str(u)))
    #place(top+center,dy:166pt,mini[#tag])
  ]
}
#align(center)[#grid(columns:(auto,auto),gutter:20pt,
   chart("Packed bed",.04957882,.05168977,.04957869,-.02059729,.00052780,-.025,.055),
   chart("Pipe",.03630182,.03836958,.03630350,.01416173,.00051610,-.005,.055))]
#caption[Figure 1.][Equal scales on each pair of axes. Teal is the relaxed region before clipping. Rust is $D=2K$. In each panel the two coordinate intervals overlap but the entire ellipse lies on one side. Coefficients are rounded for plotting only.]

#align(center)[#tbl((1fr,1.35fr,1.35fr),
  [Input],[Separate subtraction],[Joint bound],
  [Reflected vane],[$[-0.458,+0.492]$],[$[+0.0042,+0.0301]$],
  [Packed bed],[$[-0.029,+0.072]$],[$[+0.0160,+0.0263]$],
  [Pipe],[$[-0.051,+0.024]$],[$[-0.0180,-0.0093]$],
  [Ring],[$[-0.0031,+0.000034]$],[$[-0.0024,-0.00075]$],
)]
#caption[Table 3.][Outward display intervals for $D-2K$ with one initial proposal. The exact rational endpoints and the squared widths appear in `contrasts.json`.]

== Robustness to the order of arithmetic

All 72 alternate axis choices across the twelve nonzero samples disagree with at least one saved face. The packed bed nevertheless has 2,138,198 faces admitting different pre-write values when choices vary independently. Its pre-write sign becomes undecided. In both vane orientations the lower bounds stay positive, above 0.001524 and 0.002195 respectively. Both saved signs are negative. In the small partition, under the uniform difference-first order, the signs at $c_0,c_1,c_2,v$ are $+,+,-,+$.

#linebreak-section(9)[Verification, cost and limits]

#slot[Reasoning.][The Lean 4.19.0 closure includes 38 modules and 359 named theorems with prerequisites, including 141 in twenty `WallLedger` modules. Kernel replay checked 619 theorem declarations including generated ones. The formal hypotheses concern exact integers, balances and inequalities. The CPU checks address how those inputs arise from files. Their results leave the compiler and the flow model outside the formal guarantee.]

#slot[Independent tests.][A rational elimination oracle on 314 grids including all 256 masks of a two-by-two-by-two block checks 1,256 trials, 6,280 intervals, 3,768 intermediate stages, 5,024 linear contrasts and 314 order reports. Twenty negative tests cover invalid input, overflow and tampering. A separate rounding comparison on 2,310,473 finite pairs includes all finite binary16 encodings, neighbourhoods of midpoints and random samples. It does not enumerate all binary32 inputs.]

#slot[Production-size replay.][Independent Python integer arithmetic rechecked the thirteen inputs at all four proposal settings without a reference solution. The ten larger grids each use a 37,748,768 byte two-load proposal. Median CPU elapsed time on an Apple M4 Max was 0.731 s for proposing and checking at the 16-iteration cap and 0.363 s for rechecking without iteration, including file I/O, hashes and rational postprocessing. These observations exclude independent replay and order enumeration. They concern offline analysis of one step.]

#slot[Reproduction.][Use `records/wall-ledger` for exact endpoints and checksums, `examples/wall-ledger` for the checker and `kasumi-vector` for the GPU generator. The recorded measurements are a fixed cohort. A different GPU or compiler may generate different observations. Running the checks on those files gives a new cohort. The paper and the Lean declarations can be built without any of the large trial fields.]

#slot[Open issue.][A stronger graph-specific reconstruction could reduce the width further. Connecting this bound to irreversible heating would require control of the other stages, a thermodynamic model and a bound on how the solution changes between inputs.]

== References
#tight[
#ref(1)[KASUMI. _Certifying the sign of pressure work errors from stored face fluxes_. Working paper 11, `proofs/formal/PressureWorkRange.lean`. Finite pressure graphs and work comparisons.]
#ref(2)[W. Prager and J. L. Synge. #link("https://doi.org/10.1090/qam/25902")[Approximations in elasticity based on the concept of function space]. Quarterly of Applied Mathematics 5 (1947), 241–269.]
#ref(3)[I. Smears and M. Vohralík. #link("https://arxiv.org/abs/1812.06678")[Simple and robust equilibrated flux a posteriori estimates for singularly perturbed reaction-diffusion problems]. arXiv 1812.06678 (2018).]
#ref(4)[KASUMI. _Which copy blocks a face? A sharp guard for repeated walls_. Working paper 15. Static wall geometry, open faces and generator checks.]
]
