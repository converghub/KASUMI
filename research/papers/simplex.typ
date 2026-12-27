#import "style.typ": *
#show: paper.with(
  id:"WP 20",
  title:"From curved face fluxes to bounds on transport, reaction and backflow",
  short:"Divergence repair on quadratic simplices",
  date:"28 December 2026",
)
#set par(leading:6.05pt,spacing:7.6pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4.5pt),..body))
#label[Abstract] \
How much can a better pressure solve change the amount of fluid entering through an outlet? A bound on net discharge alone leaves this question open. We study a frozen quadratic velocity on curved triangles and tetrahedra. One weighted graph solve selects the face rates. A geometry-independent local solve removes all remaining divergence without changing any normal trace. We give finite tests for the resulting advection form, velocity and frozen weak reaction. For inward flux we combine integer subdivision on the outlet with one pressure error estimate shared by all open faces. The construction allows recirculation strictly inside a face. Lean proofs cover the real-arithmetic results and the integer inequalities. In four archived meshes a separate implementation and rational checks isolate how little the pressure solve can change a failed backflow test.

= 1#h(.65em)The discrete question

Let $d in {2,3}$. A finite mesh supplies positions and predicted velocities at the vertices and edge midpoints of each simplex. Positions are dyadic. A common face has matching nodes, matching velocities and opposite outward orientations. Give each face one nonnegative mobility, shared by both sides. Each cell has a path through faces of positive mobility to an open boundary. Zero mobility prescribes a fixed rate. The pressure in this paper is the multiplier that corrects face transport. The predictor, geometry and mobilities remain fixed.

#lead[Theorem 1. Exact reconstruction.][Under these conditions and the orientation test of Section 2 there is a unique pair of graph pressure and gauged polynomial potentials in the construction of Section 3. The resulting velocity has zero physical divergence at every point of each element. Opposing normal flux densities cancel pointwise. For conforming piecewise quadratics, the assembled skew form with exterior boundary terms equals the advective volume integral.]

#proof[Sections 2–4 establish the three steps. The assembled statements are `certified2` and `certified3` in `SimplexMain`. Uniqueness refers to the stipulated representation. Other solenoidal fields can share the same face data.]

== What an approximate solve must supply
Section 5 resolves a divergence residual into three contributions. In Section 6 a trial pressure and a feasible flow locate the exact rates on a sphere. We use that identity for velocity and signed reaction. Sections 7 and 8 give a nonlinear application to inward flow. The pressure solve may stop early. The size of the enclosure decides what conclusion remains possible.

#lead[A practical decision.][In one archived planar channel the allowed inward rate is $0.001$ of the prescribed inflow. Exact pressure correction at the frozen data gives a ratio in $[0.1003078409476476, 0.1003078409476509]$. Increasing the pressure iteration count alone cannot recover the target. A change in geometry, boundary conditions or the predictor poses a different question.]

#caption[Scope.][All comparisons use the same discrete input. They do not bound meshing error, changes to the predictor during nonlinear iteration, shocks, phase transfer or error relative to an experiment. Sections 9 and 10 separate executable checks from the formal results.]

#linebreak-section(2)[Checking a curved element with integers]

Take the reference unit simplex $K$, with vertices $z_0=0$ and $z_i=e_i$ for $1 <= i <= d$. Write $lambda_i$ for its barycentric coordinates and $n_f=-nabla lambda_f$ for the oriented area vector on the face opposite $z_f$. The face integral uses the unit simplex of dimension $d-1$ as parameter domain. Thus $n_0$ is a vector of ones. A unit normal in its place would give the wrong rate.

Interpolate position $F$ and velocity $u$ with the vertex functions $lambda_i (2 lambda_i-1)$ and the edge functions $4 lambda_i lambda_j$ for $i<j$. Each column of $J=D F$ is affine. Clear dyadic denominators with $s=2^k$ so that $s J(z_i)$ has integer entries. For each ordered word $w$ of length $d$ in the vertex labels, take the determinant $D_w$ whose column $i$ is column $i$ of $s J(z_(w_i))$. Let $O(w)$ be the set of distinct reorderings of $w$. Define
$ G_w = (d!)/(abs(O(w))) sum_(a in O(w)) D_a ,
  quad lambda_w = product_(i=1)^d lambda_(w_i). $

#lead[Proposition 1. One chart per accepted cell.][Choose a sign $sigma in {-1,1}$ and integers $L,U$ with $0<L <= sigma G_w <= U$ for each sorted representative. Then
$ L/(s^d d!) <= Z(x) := sigma det J(x) <= U/(s^d d!) $
on the closed cell. The map $F$ is injective and admits a differentiable inverse on a neighbourhood of its image.]

#proof[Multilinearity gives $det J=sum_w lambda_w G_w/(s^d d!)$ because the products are constant on each orbit. Orbit sizes divide $d!$, and the nonnegative weights sum to one. Compactness and continuity give nonsingularity on a convex open enlargement. For a quadratic, $F(y)-F(x)=J((x+y)/2)(y-x)$ holds exactly. Midpoint nonsingularity gives injectivity there. Local inverse functions therefore agree on overlaps.]

== Two ways to misclassify an element
There are six sorted representatives in the plane and twenty in space. Positivity at finitely many prescribed points is insufficient. For every such set in the triangle, `hidden_fold` constructs a quadratic map with positive sampled Jacobians and a negative interior determinant. Choose $a$ in $(0,1/2)$ different from all sampled abscissae. Take $0<h<1/2$ smaller than their distances to $a$. For
$ F(x,y)=((x-a)^2/2-h y, (x-a)y-h x) $
the determinant $(x-a)^2+h(y-h)$ is positive at all probes, yet at $(a,h/2)$ it equals $-h^2/2$.

An independent test uses $F=((x-3/8)^2/2+2^(-20) y, (x-3/8)y)$. This map passes 34 samples from the cell, faces and interpolation lattice. At $(3/8,1/4)$ the determinant is $-1/4194304$. The integer test refuses the map.

Conversely, a positive determinant need not pass the unsplit test. For
$ F(x,y)=((x-1/2)^2/2-y/8, (x-1/2)y+x/8) $
the determinant is $(x-1/2)^2+(y+1/8)/8 >= 1/64$. The test is inconclusive by `strictly_conservative`. The proof concerns one element at a time. Intersection of distant cells requires a separate check.

#linebreak-section(3)[One graph and one local polynomial operator]

Define $A=sigma "adj"(J)$ and $v=A u$. In dimensions two and three the columns of $A$ are divergence-free by cancellation of mixed derivatives. Thus
$ p = "div" v = sum_(i,a) A_(i a) partial_i u_a in bb(P)_d ,
  quad v in bb(P)_(d+1)^d . $
Here $bb(P)_m$ denotes total degree at most $m$. If the physical field $U$ satisfies $U compose F=u$, then $p(x)=Z(x) ("div" U)(F(x))$. Integrate $n_f^top v$ on each face to obtain the rates $r$. In cell formulas rates are outward. In graph formulas a shared face has one oriented value.

== Pressure determines the mean
Let $B$ be outward incidence with one column per face, and $W$ the diagonal mobility. Solve
$ B W B^top psi=B r, quad P=r-W B^top psi . $
The associated quadratic form is the sum of weighted squared differences, with exterior pressure zero. A zero vector of differences forces each cell pressure to vanish along a path to an outlet. Hence the solution exists and is unique. It minimizes $sum_(W_f>0) (P_f-r_f)^2/W_f$ over balanced rates with fixed prescribed values, by orthogonality to every feasible difference.

For local targets $t_f$, set $delta_f=t_f-r_f$. The lowest-order Raviart–Thomas lift
$ R_delta (x)=(d-1)! sum_f delta_f (x-z_f) $
has constant normal density $(d-1)! delta_f$ on face $f$ and divergence $d! sum_f delta_f$. Only the mean of $p$ has been adjusted.

== A zero-normal correction determines the rest
Put $H="diag"(x)-x x^top$, $cal(L) q=-"div"(H nabla q)$, and $T q=q(0)+cal(L) q$. Each face satisfies $H n_f=0$. For a multi-index $alpha$ with $m=abs(alpha)$ we obtain
$ cal(L) x^alpha = m(m+d)x^alpha - sum_(j: alpha_j>0) alpha_j^2 x^(alpha-e_j). $
The degree-ordered matrix of $T$ is triangular. Its diagonal starts with 1 and otherwise equals $m(m+d)$. Thus $T q=p$ has a unique solution at every finite degree, with $q(0)=overline(p)=d! integral_K p$. The integral follows from the zero normal trace, or the monomial mean $frac(d!, (d+m)!) product_i (alpha_i !)$.

#lead[Local identity.][Set $v_c=v+R_delta+H nabla q$ and $w_c=u+(J/Z)(R_delta+H nabla q)$ on the reference cell. Then $"div" v_c = d! sum_f t_f$. With $t=P$ the physical divergence vanishes everywhere. With the predictor fixed, the normal density depends only on $delta$.]

Sampling at $x_alpha=alpha/d$, $abs(alpha)<=d$, is unisolvent on $bb(P)_d$. The monomial evaluation matrix $V$ and operator matrix $L$ give the same invertible system $V L$ in every cell. It has order six or twenty, independent of shape and mobility.

== Interpreting the mobility
One admissible choice on a free face is $(d+1) cal(A)_f^2 / (sum_(i in N(f)) cal(V)_i)$, using one common face area and the volumes of cells in its neighbourhood $N(f)$. Positivity of the area and volume evaluations is sufficient here. A quadrature rule integrating polynomials need not integrate the norm of a curved area vector exactly. The assertion about pressure is conditional on the weights supplied.

#linebreak-section(4)[Matching normal traces and integrating transport]

Match the vertices of adjacent cells with a permutation that also matches their opposite labels. Let $L_e$ denote the linear part of this barycentric relabelling. Impose $sigma_l det L_e=-sigma_r$, and pair both position and velocity at all nodes on the common face. This orientation test works even when all velocities are zero.

#lead[Proposition 2. Cancellation.][When the outward increments on the two sides are opposite, the corrected normal densities sum to zero under the face identification. The same holds for their face integrals against the product of two matching quadratic traces.]

#proof[Equal traces imply equal tangential derivatives. At identified points the difference $J_r L_e-J_l$ has the form $b n_f^top$. A cofactor normal depends only on the tangential derivatives. Equivalently, expand the determinant with one column replaced by the common velocity. The orientation test supplies the minus sign. The added RT densities are opposite constants, and both polynomial interior corrections have zero trace in the normal direction. The face parametrizations integrate matching barycentric products equally.]

The geometric check also has a discrete form. Place the opposite vertex $j$ last, and sort the remaining global node labels by $I$ inversions. The resulting permutation has sign $(-1)^(d-j+I)$. Cancel the common $(-1)^d$ on both sides to compare $sigma (-1)^(j+I)$. The Lean argument reaches the determinant of the relabelling. Tests cover the implementation of the index calculation.

Matching total rates does not suffice. Take the two maps $(x,y)$ and $(x,-x(1-x)-y)$ with velocity $(1,0)$. The proposed common edges $y=0$ have equal endpoints but unequal midpoints. The net outward rate is zero. The sum of their moments against $x$ is $-1/6$ by `mismatched_edges`.

== The role of quadrature
For quadratic test and trial functions $a,b$, set
$ cal(A)(a,b)=integral_K a v_c dot nabla b,
  quad F_b (a,b)=sum_f integral_f a b n_f^top v_c , $
$ cal(S)(a,b)=(cal(A)(a,b)-cal(A)(b,a)+F_b (a,b))/2 . $
Integration by parts gives $2(cal(S)-cal(A))(a,b)=integral_K a b "div" v_c$. After assembly only exterior terms of $F_b$ remain. Section 3 now proves the last assertion of Theorem 1 if the products are integrated exactly. The following tensor rules on collapsed coordinates suffice.

#tbl((1.1fr,1fr,1fr,1fr,1fr),
[Cell],[Volume degree],[Points],[Face degree],[Points],
[Triangle],[$6$],[$4^2$],[$7$],[$4$],
[Tetrahedron],[$7$],[$4^3$],[$8$],[$5^2$])
#caption[Table 1.][Volume degree is at most $d+4$ and face degree at most $d+5$. The one-dimensional factors for weight $k(1-t)^(k-1)$ integrate through degree $2n-1$ with $n$ nodes. We assert sufficiency.]

For $F=((1+c y)x,y,(1+c y)z)$, predictor $(0,y^2,0)$ and zero target rates, three nodes per direction in the cell and on its faces give $cal(S)(y^2,1)=-c^2/9800$. The exact residual is zero. The discrepancy involves the sixth moment $1/28-87/2450=1/4900$. See `exact_alias`. Four nodes on the face fix this test, which alone cannot establish the full table.

#linebreak-section(5)[Bounding the residual of an installed velocity]

Denote the rates actually supplied to the face update by $hat(r)$. The lift uses $delta=t-hat(r)$. Let $q_c$ be the polynomial with computed coefficients $c$, and let $l_alpha$ denote the Lagrange functions at the lattice of Section 3. With $epsilon_alpha >= 0$, assume
$ e_alpha = p(x_alpha)-(V L c)_alpha , quad abs(e_alpha) <= epsilon_alpha . $
The as-installed field uses $q_c$ instead of $q$. Write $D="div" v_c$ in reference coordinates, and $W_c compose F=w_c$ in physical coordinates.

#lead[Theorem 2. A signed decomposition.][At every $x in K$,
$ Z(x) ("div" W_c)(F(x)) = D(x) =
  d! sum_f t_f + d! sum_f (r_f-hat(r)_f)
   + sum_alpha e_alpha (l_alpha (x)-overline(l)_alpha). $
The terms are respectively rate imbalance, error in the integrated input and centred polynomial residual.]

#proof[The polynomial $p-T q_c$ interpolates $e$ and has degree at most $d$. Subtract its mean to eliminate $q_c (0)$, and add the divergence of $R_delta$. The mean of $p$ is $d! sum_f r_f$ by the divergence formula. Apply the Piola identity of Section 3.]

Let $b_0$ be the sum of the first two terms. A sharp pointwise upper bound at fixed face data is
$ (abs(b_0)+sum_alpha epsilon_alpha abs(l_alpha (x)-overline(l)_alpha))/Z(x). $
For each chosen point, select signs of the independent residuals so their contributions reinforce $b_0$. Invertibility of $V L$ realizes them with real coefficients. The maximizing coefficients can depend on the point.

== One finite test for all points and all test functions
Represent $D$ by degree-$d$ Bernstein coefficients $C_w$ with the word convention of Section 2. Equality at the lattice points suffices to check the representation. Write $Z_w=sigma G_w/(s^d d!)$. Comparing aligned coefficients $abs(C_w)<=tau Z_w$ gives $abs(D)<=tau Z$ throughout the element. This retains the local correlation of numerator and denominator.

The assembled exterior form satisfies
$ 2(cal(S)_"ext"-cal(A))(a,b)+I_"int"(a,b)=sum_i integral_K D_i a_i b_i , $
where $I_"int"$ is the sum of the omitted interior face products. For matching traces with opposing lift increments it vanishes. If the coefficient inequalities hold on every element with $tau >= 0$, Cauchy–Schwarz gives
$ abs((cal(S)_"ext"-cal(A))(a,b)) <= tau/2 norm(a)_M norm(b)_M ,
   quad norm(a)_M^2=sum_i integral_K Z_i a_i^2 . $
The statements `tolerance2` and `tolerance3` use the installed rates $w=r+delta=r+t-hat(r)$ as their target argument. Subtracting the exact nodal rates then recovers the applied increment even for inexact input. The two local copies of a shared rate must be opposite. Exact balance of $w$ is unnecessary.

#lead[What a small balance can miss.][Suppose the face input is exact and the target is balanced. Give one lattice equation a nonzero residual $eta$ and solve the other equations exactly. Then $D=eta(l_alpha-overline(l)_alpha)$ has zero integral but is nonzero somewhere, since the lattice function takes both zero and one. Reducing a graph stopping tolerance cannot eliminate that term.]

#linebreak-section(6)[Velocity and frozen reaction without a reference solve]

Use the pairing $⟨a,b⟩=sum_(W_f>0) a_f b_f/W_f$, with $E(a)=⟨a,a⟩$. Let $Q=r-W B^top z$ for any trial pressure $z$. Take any balanced $S$ that respects the prescribed rates. Routing the residual of $Q$ along paths to outlets suffices to construct $S$. Since $P-S$ is balanced and $P-Q$ is a weighted gradient,
$ ⟨P-S,P-Q⟩=0, quad E(2P-S-Q)=E(S-Q). $
The second equation is the sphere with diameter $S Q$ in the inverse-mobility metric.

== Uniform velocity bound
Let $w=r+delta$ be the installed rates using the exact nodal integral for $r$. Take $b_f>=0$ such that $b_f^2>=W_f E(S-Q)$. Then
$ abs(P_f-w_f)<= beta_f=(abs(2 w_f-S_f-Q_f)+b_f)/2 . $
Let $h_alpha=T^(-1) l_alpha=sum_nu c_(nu alpha) x^nu$ and $K_alpha=1/2 sum_nu abs(nu) abs(c_(nu alpha))$. The row-sum norm of $H$ is at most $1/2$ since $sum_j abs(H_(i j))<=2x_i (1-x_i)$. The gradient of each monomial is bounded componentwise by its degree. Choose $B_j$ bounding the absolute row sum of row $j$ of $J$ at all vertices, and $L_Z>0$ bounding $Z$ below. Affinity extends the row bound to $K$. For the exact discrete velocity $w^star$ and the installed $w_c$, `speed_certificate` gives
$ sup_(x in K) abs(w_j^star (x)-w_(c,j) (x))
 <= B_j/L_Z ((d-1)! sum_f beta_f+ sum_alpha K_alpha epsilon_alpha). $

== A signed interval for a frozen force contribution
Fix the test function, predicted velocity and interior polynomial coefficients. Use one signed installed rate per face and preserve all prescribed rates. For each boundary face in the reaction, `Supported` requires either zero mobility and $w_f=r_f$, or a product of the test and trial traces that vanishes on the entire face. The change in one weak convective reaction is $cal(F)(P)-cal(F)(w)=ell^top (P-w)$ by linearity of the skew form in its transport. Sum the two local coefficients of a shared face with opposite signs. For any auxiliary potential $y$, let $A=W(ell-B^top y)$. Choose a balanced $D$ that is zero on prescribed faces. Define
$ C_F=ell^top (S-w) + 1/2 ⟨A+D,Q-S⟩ . $

#lead[Theorem 3. Two residuals.][The signed change lies within $1/2 sqrt(E(A-D) E(S-Q))$ of $C_F$. If either residual vanishes, the centre is exact.]

#proof[Twice the deviation equals $⟨A-D,2P-S-Q⟩$. Expand, use $B(P-S)=0$ and $⟨D,P-Q⟩=0$, then apply Cauchy–Schwarz and the sphere identity. This is `force_certificate`.]

The comparison leaves all other terms in the reaction fixed. WP 19 studies the final rounding of precisely this type of contribution.

== Evaluating the signed load
For quadratic nodal vectors and a basis test, the skew part of each local face response reduces to monomial integrals. The integer normalization is $2(d+4)!$, equal to 1440 and 10080, times the scale for velocity. For the rate itself, integrating the oriented product of $d-1$ tangents and one velocity uses $(2d)! s^(d-1) t$ with position and velocity scales $s,t$. These formulas let a verifier form the signed functional before taking absolute values. The energy radius can be checked by squaring a proposed nonnegative bound.

#linebreak-section(7)[Inward flux on a single curved outlet]

On an open face let $q$ denote outward flux density, including its area factor. With $v$ from Section 3,
$ q=n_f^top v+(d-1)! delta_f ,
  quad cal(B)_f (w)=integral_f (-q)_+ , quad y_+ = max(0,y). $
The interior polynomial correction drops out. Even a positive net discharge can hide a patch of inward flow. We enclose the positive-part integral without locating every sign change.

== From stored nodes to integers
Assume dyadic data for this step. Use scale $s$ for coordinates and scale $t$ for both velocity and the applied increment. For nodal positions $X_i,X_(i j)$, twice the quadratic control points are $C_(i i)=2X_i$ and $C_(i j)=4 X_(i j)-X_i-X_j$ for $i != j$. Interpolate the differences $C_(i j)-C_(i 0)$ linearly to get the tangents. Multiply their signed area vector by the velocity polynomial. With $p=d+1$, grouping equal barycentric products gives
$ D=2p! s^(d-1) t, quad D q = sum_w lambda_w h_w . $
The summation index here denotes a length-$p$ word in the $d$ face labels. The integer $h_w$ is constant on its orbit. The constant increment contributes $D(d-1)! delta_f$ to every coefficient. A line has $N=4$ sorted representatives and a triangle has $N=15$. Their integrated Bernstein weights are equal.

== A pair of complementary bounds
Use only sorted representatives in the remaining sums. Write $M=N(d-1)! D cal(B)_f (w)$. Convexity, first under integration and then under barycentric averaging, gives
$ max(0,-sum_w h_w) <= M <= sum_w (-h_w)_+ . $
For a second estimate let $v_i=-h_(i dots.c i)$ and bound $-p h_w-sum_j v_(w_j)$ between $l$ and $u$ for every word. Define $A_r=sum_i lambda_i (p v_i+r)$. Interpolating the inequalities and integrating gives
$ N/p "mean"_f (A_l)_+ <= M <= N/p "mean"_f (A_u)_+ . $
Intersect the two intervals. For example, sort the vertex values of an affine function on a triangular face as $a<=b<=c$. If $a<0<c$, clipping the triangle by its zero line gives
$ "mean"_f (A)_+ =
  cases(
    c^3/(3(c-a)(c-b)) & "if " b<=0,
    (a+b+c)/3-a^3/(3(b-a)(c-a)) & "if " b>0
  ). $
If all values are nonnegative use the affine mean, and if all are nonpositive use zero. The formulas include repeated values. The Lean proofs `triangle_ratio` and `rounded_leaf` check the ordering, positive denominators and floor or ceiling used to return integer endpoints.

#v(5pt)
#grid(columns:(110pt,1fr),column-gutter:9pt,
  block(width:110pt,height:100pt)[
    #place(top+left,polygon((10pt,5pt),(10pt,85pt),(90pt,85pt),fill:tint,stroke:0.9pt+teal))
    #place(top+left,dx:20pt,dy:55pt,circle(radius:10pt,fill:rust))
    #place(top+left,dx:2pt,dy:0pt,mini[1])
    #place(top+left,dx:2pt,dy:85pt,mini[0])
    #place(top+left,dx:88pt,dy:85pt,mini[1])
  ],
  [#caption[Figure 1. Inflow hidden inside a face.][On a unit triangular face, take $q=(y-1/4)^2+(z-1/4)^2-1/64$. All three edges have positive density. The disk of radius $1/8$ in rust carries inward flux. Direct radial integration gives $pi/8192$. Our polynomial integration test encloses it between $0.000383495190$ and $0.000383495220$. This test isolates the integration routine from the pressure solver.]]
)

#linebreak-section(8)[Refinement and the fully projected outlet]

Move vertex $i$ toward vertex $j$ by the fraction $r/(r+u)$ with $r,u$ positive integers. Move $j$ toward $i$ by the complementary fraction for the other child. If $i$ occurs $c$ times in a word $w$, replace $k$ of those occurrences by $j$ and sort to obtain $w_k$. The first child's integer coefficient, including the area ratio, is
$ h'_w = sum_(k=0)^c binom(c,k) r^k u^(c-k+1) (r+u)^(p-c) h_(w_k) . $
Multilinearity and the change of variables give
$ M(h) = (M(h') + M(h''))/(r+u)^(p+1) . $
With $r+u=8$, starting scale $2^g$ and maximum depth $n$, accumulate integer leaf endpoints after scaling each by the unused levels. The common divisor is $N(d-1)! D 2^(g+3(d+2)n)$. Different faces can use different denominators. Cross multiplication allows addition over faces and intersection across successive partitions. Every finite tree gives a valid interval, even when an imposed work limit prevents the requested width.

== One pressure error estimate for all outlets
Let $O$ be the set of all exterior faces with positive mobility and $cal(B)=sum_(f in O) cal(B)_f$. Use $Q,S,E$ from Section 6. If $h_f=P_f-w_f$, the flux density changes by the constant $(d-1)!h_f$. The pointwise identity $2(-x)_+ +x=abs(x)$ and the triangle inequality imply
$ abs(2(cal(B)_f (P)-cal(B)_f (w))+h_f) <= abs(h_f). $
Let $b_0>=0$ satisfy $b_0^2 >= (sum_(f in O) W_f) E(S-Q)$, and set
$ C=1/2 sum_(f in O) (S_f-w_f) , quad
 R=1/4 (sum_(f in O) abs(S_f+Q_f-2w_f)+b_0) . $

#lead[Theorem 4. Transfer of a nonlinear integral.][Given $l<=cal(B)(w)<=u$ from checked outlet trees, the exact discrete projection satisfies
$ abs(cal(B)(P)-((l+u)/2-C)) <= (u-l)/2+R . $
The estimate holds for arbitrary interior correction coefficients.]

#proof[Balance and fixed boundary data give $sum_O P_f=sum_O S_f$, hence $sum_O h_f=2C$. By weighted Cauchy–Schwarz and the sphere identity, $sum_O abs(2P_f-S_f-Q_f)<=b_0$. Splitting $2h_f$ at $S_f+Q_f$ bounds $sum_O abs(h_f)$ by $2R$. Sum the face inequalities and shift the measured interval. The full statements are `certified_backflow2` and `certified_backflow3`.]

== Why the shift matters
On the unit tetrahedron a uniform velocity $-e_3$ has inward rate $1/2$ on the face opposite the origin. Let this be the only free face. The exact rates are already balanced. Take $Q=S=P$, but install an outward increment of $1/4$. Now $cal(B)(w)=1/4$, $C=-1/8$, $R=1/8$. The shifted interval $[1/4,1/2]$ reaches the exact answer at its upper endpoint. Dropping the shift while keeping the smaller radius would exclude the answer. This is one of the affine regression cases.

#linebreak-section(9)[Checks on saved and manufactured fields]

We ran the transfer without a new pressure solve on the four arrays archived with WP 19. We reconstructed each outlet from incidence and mobility, integrated the normal flux densities of the quadratic predictor, and required agreement of every signed face moment with the graph input plus the actual lift. To obtain $S$, route the residual of $Q$ to the outlets and subtract the resulting flow. For a nonnegative fraction $a/b$ we use $ceil(sqrt(a b))/b$ to round its square root up by integer comparisons.

#tbl((1fr,.68fr,3fr,1fr),[Mesh],[Faces],[Projected inward flux],[Upper $R$],
[drag],[4],[$[0.0002106840185650,0.0002106840185671]$],[$1.027 dot 10^(-15)$],
[cylinder],[3],[$[0.1003078409476476,0.1003078409476509]$],[$1.577 dot 10^(-15)$],
[cube-x],[6],[$[0.0004214621223160,0.0004214623596273]$],[$1.745 dot 10^(-15)$],
[cube-z],[22],[$[0.0000405067990327,0.0000405070306525]$],[$1.413 dot 10^(-15)$])
#caption[Table 2.][Dimensionless inward flux before division by inlet area. Endpoints are widened for print. The last column bounds only the transfer radius. In both 3D cases, the integration interval is much wider than $2R$. The archived cases test the transfer formulas. Estimating grid error requires a separate study.]

== Independent checks
A rational face quadrature and a separate sparse elimination obtained $P$ for comparison only. On each archive, the signed changes sum to $2C$ and their absolute values sum to at most $2R$. We also tested two disconnected channels after permuting global face numbers and reversing internal orientations. All 16 grounded examples passed. Closing all outlets in one component caused all 16 modified examples to be rejected.

For a single reference simplex choose the last velocity component $c-x_1-a x_d$, with all others zero and $x_d=0$ the only open face. The divergence integral is $-a/d!$, so the exact change is $a/d!$. For any applied change $delta$, setting $r=c-(d-1)!delta$ gives the analytic inward rate
$ integral_0^1 (r-t)_+ (1-t)^(d-2) dif t. $
All 240 tests across the vertex permutations, four profiles and two pressure inputs enclosed the analytic rates of both fields.

== Which facts were checked by code?
We compared 828 determinant controls and 198 face moments on 54 curved cells. When joining two cells with zero velocity, the face check accepted all 612 opposing orderings and rejected all 612 same-side copies. The signed force identity and its radius held on 100 pressure and dual perturbations. These finite tests complement the mathematical proofs.

The outlet routine clears denominators only on the data it reads. Enlarging both scales to cover all nodes on incident cells, then reducing the initial 80 guard bits to 80, 78, 79 and 80 respectively, reproduced all 448 root integers and their denominators. No automatic translator from the executed subdivisions to Lean proof trees was used.

#linebreak-section(10)[Relation to prior work and reproducibility]

Curved divergence-free finite elements and local reconstruction have substantial precedents. Neilan and Otus transport a Scott–Vogelius pair to a curved domain \[1\]. Chen and Liu use a curved Fortin–Soulie element \[2\]. Lederer et al. equilibrate test functions on vertex patches \[3\], and Piatkowski and Bastian reconstruct a divergence-free Helmholtz flux after projection \[4\]. Our question begins after the element shape and predicted nodal field have been fixed.

The local operator in Section 3 is the negative of the classical simplex differential operator with zero Jacobi parameters \[5, Eq. (1.2)\]. Polynomial Jacobian bounds in Bernstein form are used for curved element validation \[6\]. Weighted conservative postprocessing, graph error estimation and estimates using primal and dual reconstructions are established techniques \[7–9\]. Integration over implicitly defined portions of a domain has its own quadrature literature \[10\].

#lead[Contribution and limits.][We combine a checked quadratic chart, an explicit local divergence repair and a pressure error estimate for a clipped integral. A single signed shift and one graph radius suffice for the whole outlet. We did not find a matching formal result in the work examined. This search does not settle priority. The method gives no general rate of convergence to a continuum solution.]

== Reproduction
#tight[
From the repository root run `make -C kasumi-cae check-simplex` for the seven numerical cross-checks and `make cae-check` for the application tests, including Table 2. The command `python3 verify.py simplex` in `research` rechecks 138 local modules against Lean 4.19.0 and the pinned mathlib. The receipt lists 1,004 named theorems and lemmas and 1,830 kernel theorems including generated declarations. See `records/simplex` for the declaration index, exact fractions, commands and trust boundary. The Python executables, floating-point solver and mesh generator are outside the Lean proof. AI assistance was used in mathematics, code, checks and writing.
]

== References
#tight[
#ref(1)[M. Neilan and M. B. Otus. Divergence-free Scott–Vogelius elements on curved domains. #link("https://arxiv.org/abs/2008.06429")[arXiv 2008.06429].]
#ref(2)[W. Chen and Z. Liu. Pressure-robust Fortin–Soulie elements of the Stokes equation on curved domains. #link("https://arxiv.org/abs/2604.12769")[arXiv 2604.12769].]
#ref(3)[P. L. Lederer, A. Linke, C. Merdon and J. Schöberl. Divergence-free reconstruction operators for pressure-robust Stokes discretizations with continuous pressure finite elements. #link("https://arxiv.org/abs/1609.03701")[arXiv 1609.03701].]
#ref(4)[M. Piatkowski and P. Bastian. A high-order discontinuous Galerkin pressure robust splitting scheme for incompressible flows. #link("https://arxiv.org/abs/1912.10242")[arXiv 1912.10242].]
#ref(5)[R. Aktaş and Y. Xu. Sobolev orthogonal polynomials on a simplex. #link("https://arxiv.org/abs/1111.2994")[arXiv 1111.2994].]
#ref(6)[A. Johnen, J.-F. Remacle and C. Geuzaine. Geometrical validity of curvilinear finite elements. #link("https://doi.org/10.1016/j.jcp.2012.08.051")[J. Comput. Phys. 233 (2013), 359–372].]
#ref(7)[L. H. Odsæter et al. Postprocessing of non-conservative flux for compatibility with transport in heterogeneous media. #link("https://arxiv.org/abs/1605.04076")[arXiv 1605.04076].]
#ref(8)[X. Hu, K. Wu and L. T. Zikatanov. A posteriori error estimates for solving graph Laplacians. #link("https://arxiv.org/abs/2007.00189")[arXiv 2007.00189].]
#ref(9)[N. Parés et al. A posteriori goal-oriented bounds for the Poisson problem using potential and equilibrated flux reconstructions. #link("https://doi.org/10.1016/j.cma.2021.114088")[CMAME 386, 114088].]
#ref(10)[R. I. Saye. High-order quadrature methods for implicitly defined surfaces and volumes in hyperrectangles. #link("https://math.lbl.gov/saye/96629.pdf")[SIAM J. Sci. Comput. 37 (2015), A993–A1019].]
]
