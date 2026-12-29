#import "style.typ": *
#show: paper.with(
  id:"WP 23",
  title:"Heat forecasts with unknown rates",
  short:"Drag heat with unknown relaxation rates",
  date:"29 December 2026",
)
#set text(size:11.6pt)
#set par(leading:7.6pt,spacing:9.25pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#label[Abstract] \
Two three-dimensional Euler mixtures can agree on every recorded heat value, every initial speed and the entire energy history of each phase. How far apart can their future cumulative drag heat be? With at most $s$ unknown rates and unit modal energy, $2s-1$ distinct exact readings suffice. Below this count, if arbitrarily slow positive modes are available, one pair can maintain nearly the full unit gap over any prescribed finite window starting sufficiently late. This holds with any finite number of additional readings of positive tolerance. For unrestricted spectra, every invalid error bound with $m$ observations can be refuted by two laws sharing at most $m+2$ rates. We prove these statements in Lean and give rational certificates for finite horizons.

= 1#h(.65em)Two readings, two modes, one graph

Consider the normalized heat $Q(t) = sum_i p_i (1-e^(-2 lambda_i t))$, with positive rates and nonnegative weights summing to one. We place two spectra on the same 65-phase graph. Both give exactly the same $Q(1)$ and $Q(2)$. On the entire interval $2^32 <= T <= 2^48$, their heat difference exceeds $0.9998$. Each spectrum uses just two rates.

#{
  set text(size:9.35pt)
  let X(q) = 32pt + q/72 * 404pt
  let Y(q) = 162pt - 135pt*q
  let drop(y) = if y > 36 {1.0} else {1 - calc.exp(-y)}
  let heat(q,r) = drop(calc.pow(2.0,q)*r)
  let a = .0000406872068870711
  let b = .00009154714678059168
  let A(q) = a*heat(q,1.38629436111989) + (1-a)*heat(q,.000015258905478)
  let B(q) = b*heat(q,.693147180559945) + (1-b)*heat(q,5.421010862427522e-20)
  box(width:100%,height:200pt)[
    #place(top+left,dx:0pt,dy:0pt,head[Normalized cumulative heat])
    #place(top+left,dx:X(32),dy:Y(1),rect(width:X(48) - X(32),height:135pt,fill:tint))
    #for (v,tag) in ((0,[0]),(.5,[1/2]),(1,[1])) {
      place(top+left,dx:8pt,dy:Y(v) - 4pt,text(fill:grey,tag))
      place(top+left,line(start:(X(0),Y(v)),end:(X(72),Y(v)),stroke:.48pt+rule))
    }
    #for q in (0,16,32,48,64,72) {
      place(top+left,dx:X(q) - 5pt,dy:168pt,text(fill:grey,str(q)))
    }
    #for (F,c) in ((A,teal),(B,rust)) {
      for i in range(288) {
        let q=i/4
        place(top+left,line(start:(X(q),Y(F(q))),end:(X(q+.25),Y(F(q+.25))),stroke:1.65pt+c))
      }
    }
    #place(top+left,dx:X(21),dy:36pt,text(fill:teal,weight:"bold")[Flow A])
    #place(top+left,dx:X(50),dy:144pt,text(fill:rust,weight:"bold")[Flow B])
    #place(top+left,dx:X(32)+3pt,dy:60pt,box(width:83pt,align(center)[#head[Proved gap] \ $> 0.9998$]))
    #place(top+left,dx:155pt,dy:182pt,text(fill:grey)[Log time $q = log_2 T$])
  ]
}
#caption[Figure 1.][The time axis is logarithmic. The two matches occur at $q=0,1$ on the far left. The shaded window spans a factor of 65,536 in time. Both curves eventually converge to one. The illustration uses rounded constants. Section 6 gives the exact construction.]

#lead[What changes without a catalogue?][WP 22 fixed the available relaxation rates. We now separate three questions. Which exact samples determine a sparse spectrum? How large can a long-range error become? Which fixed-horizon guarantees survive even with no bound on the number of rates?]

== What the observer can decide
For unrestricted positive rates, either some rule meets the specified tolerance for all spectra, or a pair of physical candidates rules out every predictor. In the example above, at each time in the shaded interval the same prediction must miss at least one of the two heat values by more than $0.4999$.

#mini[All results concern observation error under a specified physical law. We leave spatial and temporal discretization error outside the estimates.]

#linebreak-section(2)[What counts as a measurement?]

Fix an allowed set $D subset.eq [0,infinity)$, a positive integer $s$ and a finite, predetermined schedule $t_j >= 0$. Let $g_t (l)=1-exp(-2l t)$. For a probability measure $mu$ on $D$ put
$ Q_mu (t) = integral g_t (l) dif mu(l), quad abs(y_j-Q_mu (t_j)) <= epsilon_j. $
All tolerances are nonnegative. An exact reading has $epsilon_j=0$. We compare a sparse class with at most $s$ atoms to the class of all probability laws. The signs of the initial transverse phase velocities and the active rates are hidden. A scalar predictor can be arbitrary, including nonlinear or discontinuous.

== The sparse class

#lead[Theorem 1. Exact threshold.][Suppose all readings are exact. Let $m$ count distinct positive sampling times. For an unobserved $T>0$, some rule recovers $Q_mu (T)$ for every sparse law if and only if
$ m+1 >= min(2s, abs(D)). $
An infinite cardinal imposes no restriction on $2s$. At time zero the answer is known. At a sampled time the answer is read directly.]

#proof[Compare two candidates on the union of their supports. This list has at most $min(2s,abs(D))$ entries. Subtract the two heat curves. Total mass supplies a zero at time zero of the corresponding difference of exponential sums. A nonzero combination of $n$ exponentials with distinct real exponents has at most $n-1$ distinct zeros, by normalization and repeated applications of Rolle's theorem. This proves sufficiency. A rule exists by selecting any candidate consistent with the data.

For necessity take any $m+2$ ordered rates in $D$. On this list the constant row and the $m$ response rows have a one-dimensional null space. Every coordinate of a nonzero null vector is nonzero by the same zero count. Neighbouring coefficients alternate in sign. Indeed, eliminate every exponent except two adjacent ones by normalizing and differentiating, retaining at least one zero. Each eliminated exponent multiplies the two surviving coefficients by factors of the same sign. The last two terms must have opposite signs to cancel. The two signed parts thus each use at most $ceil((m+2)/2)$ rates. Normalize by their equal masses. The two laws agree at the readings and disagree at every other positive time.]

== When some tolerances are positive

#lead[Theorem 2. Mixed observations.][If $D$ is infinite, only distinct exact positive readings count for zero-error prediction. This remains true with any finite number of additional expectations of bounded functions, each with a strictly positive tolerance.]

#proof[Cover the bounded set of auxiliary response vectors by finitely many boxes with side lengths below the smallest positive tolerance. One box contains the responses of infinitely many rates. Build the alternating pair there using the exact schedule. All mixtures on those rates fit the same auxiliary record. Conversely, the rule from Theorem 1 can ignore auxiliary readings.]

For finite $D$, accurate but inexact readings may separate isolated alternatives. The mixed observation theorem uses infinitude essentially. Uniqueness here makes no assertion about numerical conditioning or a practical inversion algorithm.

#linebreak-section(3)[A small counterexample for any proposed error]

Remove the bound on the number of modes. Replace rates by elements of an arbitrary measurable space $X$ with measurable singletons. There are $m$ real functions $A_j$ and a real target $f$. We consider every probability law on which these functions are integrable. Let $y_j$ differ from $integral A_j dif mu$ by at most $epsilon_j$. A radius $r>=0$ is *valid* if a rule achieves absolute error at most $r$ on every such law and compatible record.

#lead[Theorem 3. Finite test.][The following conditions are equivalent.
+ The radius is valid.
+ Some $a in RR$ and $b in RR^m$ satisfy, for every $x in X$,
  $ abs(f(x) - a - sum_j b_j A_j (x)) + sum_j abs(b_j) epsilon_j <= r. $
+ For every list of $m+2$ points in $X$ and two probability vectors $p,q$ on that shared list, $abs((A(p-q))_j)<=2epsilon_j$ for all $j$ implies $abs(f^top (p-q))<=2r$.
]

Here $A$ and $f$ in the last condition are evaluated on the list. Repeating points and inserting zero weights are allowed. If the second condition holds, $a+b^top y$ works. With a bounded target the best radius exists. On compact spaces with continuous data, a worst pair on one such list attains it.

== Why the number is $m+2$

#proof[An affine rule satisfying the second condition works by integration and the triangle inequality. For any rule, two compatible laws can submit the midpoint of their data. Both must lie within $r$ of the same predicted value. This proves the pair test, since finite laws realize weighted sums.

Conversely, each possible point $x$ and reading $y$ within its box determine a closed slab
$ abs(f(x) - a - b^top y) <= r $
in $m+1$ coefficient variables. Any $m+2$ slabs involve at most $m+2$ points. The finite simplex duality theorem of WP 22 applied to that list supplies coefficients satisfying all their boxes. Helly's theorem now gives feasibility of every finite family of slabs.

Coefficients need not be bounded. Instead put each fitted value in its own interval $[f(x)-r,f(x)+r]$. Their product is compact. On every finite set of coordinates, membership in the projected linear range is closed by finite dimensionality. These requirements have the finite intersection property. A resulting vector lies in the closure of the global range, since a basic neighbourhood tests only finitely many coordinates. This range too is finite dimensional and closed. Maximizing over the signs of the errors recovers the inequality.]

Taking the infimum over valid radii preserves each pair inequality. In the compact case maximize the half-gap on the closed feasible subset of $X^(m+2)$ times two simplexes. There is no requirement that one list suffice for every target. Even for heat, the count is sharp in general. With exact distinct positive times, every list of at most $m+1$ rates has zero ambiguity while any $m+2$ distinct rates give a positive gap at every new positive time.

== Where normalization enters

With no mass normalization, the constant row in the exact identification proof is unavailable. A single atom of mass $1/2$ and one-step retention $1/2$ gives the same first reading $1/4$ as a unit atom with retention $3/4$. Their second readings are $3/8$ and $7/16$. Thus even when a cap suffices for an error bound, the sparse exact count requires knowledge of the total mass.

#linebreak-section(4)[From arbitrary networks to Euler solutions]

Write $(cal(L)w)_i=sum_j k_(i j)(w_i-w_j)$ for a fixed symmetric nonnegative interaction graph. At constant positive masses $m_i$ the local drag equations are $m_i v_i' = -(cal(L)v)_i$. The kinetic energy drop equals cumulative heat,
$ Q(T) = integral_0^T 1/2 sum_(i,j) k_(i j) norm(v_i (t)-v_j (t))^2 dif t
       = sum_n p_n g_T (lambda_n). $
The mass-scaled Laplacian is positive semidefinite. Its eigenvalues are the rates and the weights are initial modal kinetic energies, summed over velocity components. This spectral identity was proved in WP 22.

#lead[Theorem 4. One rule across graphs.][Use $X=[0,infinity)$, $A_j=g_(t_j)$ and $f=g_T$ in Theorem 3. A feasible affine rule works for all finite networks, all positive constant masses, all finite velocity dimensions and initial kinetic energy at most one. It also works for every Euler shear below with initial transverse energy at most one.]

#proof[Add the unused energy to a zero-rate atom, which changes no heat reading. The pointwise certificate integrates against the resulting probability law. This also covers disconnected graphs and histories with no heat at all.]

== The PDE class

Each constituent has an isotropic pressure law. In the notation of WP 22 set $R=cal(L) v$, $J=cal(L) theta$, $H_i=1/2 sum_j k_(i j) norm(v_i-v_j)^2$. The three balance laws per constituent are
$ partial_t rho_i+nabla dot (rho_i v_i)&=0, \
  partial_t (rho_i v_i)+nabla dot (rho_i v_i ⊗ v_i + p_i I)&=-R_i, \
  partial_t E_i+nabla dot ((E_i+p_i)v_i)&=H_i-J_i-v_i dot R_i. $
On $RR^3$ assume $rho_i=1$ and $v_i=(b+sin x_3,z_i (t),0)$. Positivity of effective pressure on the entire transverse line forces $z'=-cal(L)z$ by the second momentum equation. Heat is the drop of $sum_i z_i^2/2$. The upper bound permits every $z(0)$ within the energy budget.

#lead[Theorem 5. A physical refutation.][If a radius fails, two Euler solutions on one positive graph with $4(m+2)^2+1$ phases share a record and have target gap greater than $2r$. For each fixed $M>=0$ one may prescribe the tracer Mach number at the origin for all times.]

#proof[Strictly positive rates suffice, since a certificate on them extends to zero by continuity. Theorem 3 gives a pair on a common list. Apply the two-sign construction of WP 22 to that list. The two solutions share initial thermodynamic variables and speeds, all phase total energy histories, mixture momentum, tracer state and spatial velocity increments. They satisfy the classical equations and interior weak identities with positive total entropy production. The initial transverse velocity signs can differ.]

Thus even allowing a separate predictor for each graph, with the side data above, gives the same uniform radii. The statement concerns the worst case across this whole class. A particular graph may be easier. The lower construction uses unit heat capacities. The solid stress is isotropic. Elastic deformation, shocks and free interfaces are outside this class.

#linebreak-section(5)[When is half the energy unavoidable?]

Suppose $D subset.eq [0,infinity)$ contains arbitrarily small positive rates. Even $D={2^(-n): n in NN}$ suffices. Let $m_0$ count distinct positive times measured exactly. A radius works at all horizons if for each $T>=0$ some rule gives that error guarantee for every spectrum and compatible record. The rule may depend on $T$.

#lead[Theorem 6. Zero or one half.][For at most $s$ active rates the all-horizon radius is
$ R_star = cases(0 & "if" quad m_0+1 >= 2s, 1/2 & "if" quad m_0+1 < 2s.) $
In the second case, for every $0<=r<1/2$ there is a start $S>0$ such that for each finite $H>=S$ one graph and two solutions admit the same data and have a heat gap greater than $2r$ at every position and time in $[S,H]$. Both spectra use only positive rates in $D$.]

== Two finite tests remove the need for an interval

#slot[1. Temporary zero.][The constant $1/2$ always works. Exact recovery follows from Theorem 2. For the obstruction choose $r<r'<1/2$ and $delta=r'-r$. Restrict the allowed positive rates to a small band where every reading with positive tolerance is compatible with zero. Keep the exact schedule. Adjoin zero to the restricted set and label it zero. Label all positive rates one. Every affine combination of the readings is continuous at zero, so its uniform error on these labels is at least $1/2$.]

#slot[2. Fix a start.][Theorem 3 gives a finite list where no affine rule fits the labels to error $r'$. Choose $S>0$ so that each positive rate on this list has released at least $1-delta$ at $S$. These finitely many constraints will be kept.]

#slot[3. Replace zero.][Fix $H>=S$. In the restricted positive set label the rates with $g_S>=1-delta$ by one and those with $g_H<=delta$ by zero. Discard the rest. The latter group still accumulates at zero. An affine fit to error $r'$ would therefore fit the temporary zero by continuity and all retained positive constraints, a contradiction. Theorem 3 gives two laws on at most $m_0+2$ allowed rates with identical exact readings and label gap greater than $2r'$. Monotonicity keeps each heat within $delta$ of its label average throughout $[S,H]$. The gap exceeds $2r$. These three steps work for any finite list of exact averages of functions continuous at zero.]

#slot[4. Recover sparsity.][Pad the list within the restricted set to $m_0+2$ distinct rates. For heat readings, Section 2 gives one alternating pair maximizing every linear gap on this list. Each side uses at most $ceil((m_0+2)/2)<=s$ rates. Lift both to one Euler graph. The pair can depend on $H$. Every fixed positive-rate pair has vanishing gap as time tends to infinity.]

#lead[Converse for strictly positive rates.][For any $0<r<1/2$, failure at every sufficiently late time is equivalent to both undersampling and accumulation at zero. With a floor $lambda_0>0$ the constant one has error at most $exp(-2lambda_0 T)$, even without readings.]

#linebreak-section(6)[A 65-phase example with exact matches]

Let time be dimensionless and let $x_i=e^(-2lambda_i)$. Choose
$ (x_1,x_2,x_3,x_4) = (1/4,1/2,1-2^(-16),1-2^(-64)). $
All four rates $lambda_i = -ln(x_i)/2$ are finite and positive. The last coordinate would round to one in ordinary binary64 arithmetic. Keeping the rational coordinate exact avoids changing the support.

== Constructing the two laws

Set $w_i=(product_(j != i) (x_i-x_j))^(-1)$. By Lagrange interpolation, the coefficient of $X^3$ in a polynomial of degree at most two is $sum_i w_i P(x_i)=0$. In particular the two signs of $w$ have equal total mass and match the first and second moments. Put $c=w_2+w_4$. Use masses $-w_i/c$ on the odd indices for A and $w_i/c$ on the even indices for B.

#tbl((.55fr,1.55fr,1.45fr,1.45fr),
  [Index],[One-step retention],[Mass in A],[Mass in B],
  [1],[$1/4$],[$a approx 0.0000406872$],[0],
  [2],[$1/2$],[0],[$b approx 0.0000915471$],
  [3],[$1-2^(-16)$],[$1-a$],[0],
  [4],[$1-2^(-64)$],[0],[$1-b$],
)
#caption[Table 1.][The Lean instance uses the exact fractions for $a,b$ and checks both equalities directly. The warm-up times are $T=1,2$ in the units of Figure 1.]

#lead[Proposition 7. A continuous-time certificate.][Both heat readings agree exactly, with common values approximately $4.57736 times 10^(-5)$ and $6.86604 times 10^(-5)$. For every real $T$ between $2^32$ and $2^48$,
$ Q_A (T)-Q_B (T)>0.9998. $]

#proof[For $0<x<=x_3$, the inequality $ln x <= x-1$ gives $-T ln x >= 65536$. Using $exp(z)>=1+z$ gives $exp(T ln x)<=1/65537$. Both modes in A therefore release at least $1-1/65537$ of their energy. For $x_4$, apply the log inequality to $1/x_4$ to obtain $ln x_4>=-2^(-63)$. Its released fraction is at most $1/32768$ throughout the window. Since $b<1/10000$,
$ Q_A (T)-Q_B (T) >= 1-1/65537-b-(1-b)/32768 > 0.9998. $
Both inequalities hold on the closed interval, including its endpoints.]

== Why initial speed data do not distinguish them

The fixed graph has one tracer and four sign choices per ordered pair of rates. For modal laws $p,q$, both states use amplitudes $sqrt(p_i q_j/2)$ in the corresponding blocks. The two choices of transverse signs select the row or the column rates. This preserves initial speeds while altering the distribution of decay times. The lifting theorem also preserves the auxiliary data of Section 4.

#mini[The executable Lean example checks this physical lifting with a prescribed tracer Mach number. It proves existence on the fixed graph without integrating a numerical trajectory.]

#linebreak-section(7)[Exact error at a fixed horizon]

This section concerns the full class of probability laws on positive rates. Let $d>0$, and sample at times $n_j d$ with nonnegative integers $n_j$. Write $x=exp(-2lambda d)$. The optimal radius at time $n d$ is the least $r$ for which some $a,b$ satisfy
$ abs(1-x^n - a - sum_j b_j (1-x^(n_j))) + sum_j abs(b_j)epsilon_j <= r quad (0<=x<=1). $
Each interior $x$ comes from a finite, positive rate. Polynomial continuity supplies both endpoints. A maximizer that uses a limiting endpoint need not correspond to a physical finite rate.

== One reading

#lead[Proposition 8.][Given $y$ at $d$ with absolute tolerance $e>=0$, the optimal error at $2d$ is
$ R(e)=cases(1/8+e & "for" quad 0<=e<=1/4, 2e(1-e) & "for" quad 1/4<=e<=1/2, 1/2 & "for" quad e>=1/2.) $]

#proof[For small errors use $1/8+y$. Evaluate the polynomial constraints at $0,1/2,1$ with signs $-,+,-$ and weights $1/4-e,1/2,1/4+e$. Their sum and the noise cost give the lower bound. In the middle range let $c=2(1-2e)$ and predict $(1-c)/2+c^2/8+c y$. The bias bound follows by completing the square and using $(1-x)(1+x-c)>=0$. The two constraints at $1$ and $1-2e$ force the stated radius. In the final range the two endpoints force one half and the constant midpoint attains it.]

== Two readings

#lead[Proposition 9.][For $y_1,y_2$ at $d,2d$ with absolute tolerances $e,h>=0$ and $20e+16h<=1$, an optimal rule and its radius at $3d$ are
$ R(y_1,y_2)=1/32-9/16 y_1+3/2 y_2, quad r=1/32+9/16 e+3/2 h. $]

#proof[Subtract the proposed noiseless prediction from $1-x^3$ to get a bias $P(x)$. The expressions $1/32-P(x)=x(x-3/4)^2$ and $1/32+P(x)=(1-x)(x-1/4)^2$ are nonnegative. For a competing rule, test its bias at $0,1/4,3/4,1$ with signs $+,-,+,-$. Use weights proportional to
$ 1-20e-16h, quad 2-12e-16h, quad 2+20e+16h, quad 1+12e+16h. $
They are nonnegative and sum to six before normalization. The constant term cancels and the weighted inequalities, including the absolute noise penalties, imply $r>=1/32+9/16 e+3/2 h$.]

#lead[Different prior information.][If there is only one active rate, an exact reading at $d$ determines $Q(2d)=2Q(d)-Q(d)^2$. The unrestricted class instead has radius $1/8$. The affine optimality theorem concerns the unrestricted class.]

== A finite-horizon decision

For two readings with $e=h=1/100$ the radius at $3d$ is $83/1600$, or $0.051875$. A tolerance of five percent of initial energy is therefore infeasible, even though the noiseless radius $1/32$ would meet it. This is a statement about the worst compatible data, so an individual experiment may allow a sharper conditional interval.

#linebreak-section(8)[A certificate for an unlisted spectrum]

The command-line experiment takes integer times in units of $d$. It brackets the *global* optimal absolute error over all positive rates. It needs the sampling times, the absolute error bars and a target time. It never sees a reference solution. The output does not estimate a conditional error given one specified record.

== Upper bound from the full interval

Choose an affine rule using a rational linear program on a trial mesh. Let $P$ be its bias polynomial of degree at most $N=max(n,n_1,dots,n_m)$. On a cell $[u,v]$ put $x=(1-z)u+z v$ and write
$ P(x)=sum_(i=0)^N c_i binom(N,i) z^i (1-z)^(N-i). $
These nonnegative basis functions sum to one. The largest $abs(c_i)$ over all cells bounds the bias, including points absent from the trial mesh. Add $sum_j abs(b_j)epsilon_j$ for the upper certificate. We subdivide near loose cells and keep the best verified rule, with a constant midpoint as fallback.

The verifier recomputes the coefficients without the subdivision routine. In the same basis the coefficient at index $i$ for $x^k$ is
$ sum_j binom(k,j) binom(N-k,i-j) u^(k-j) v^j / binom(N,i), $
where $0<=j<=k$ and $0<=i-j<=N-k$. This follows by multiplying the degree $k$ expansion by $((1-z)+z)^(N-k)$.

== Lower bound from a common record

For the lower witness, replace the two boundary nodes by $2^(-24)$ and $1-2^(-24)$ and solve again. Simply moving a node in a previously optimal solution can violate an exact measurement. The verifier checks both probability vectors at strictly interior nodes, the common data and the half-gap. These checks require only rational arithmetic.

#tbl((1.15fr,.9fr,1.2fr,1.35fr,1.35fr),
  [Read at],[Predict],[Error bars],[Lower],[Upper],
  [$1$],[$2$],[$0$],[0.124999970],[0.125],
  [$1,2$],[$3$],[$0,0$],[0.031249988],[0.03125],
  [$1,2$],[$3$],[$0.01,0.01$],[0.051874989],[0.051875],
  [$1,2$],[$4$],[$0,0$],[0.063461475],[0.063461613],
)
#caption[Table 2.][Outward rounding of exact rational bounds, with at most eight mesh refinements. The first three upper endpoints equal the Lean optima. The final bracket has width below $1.38 times 10^(-7)$.]

#lead[Computational limits.][The script accepts up to eight readings and positive integer time indices through 32, with at most 16 refinements. These are software limits. The finite-test theorem allows arbitrary finite schedules and real times. The software does not guarantee a requested bracket width.]

#linebreak-section(9)[Given an actual heat record]
#set par(leading:6.45pt, spacing:8pt)

Now fix the measured heat values and let $E>0$ bound the initial modal energy. Write $U=E-Q$, counting unused energy as a stationary mode. A reading with a known absolute tolerance gives an interval for $U(t)$. Intersect the following bounds over all pairs, including $U(0)=E$.

#lead[Two arbitrary times.][Suppose $U(a)<=u$ and $0<=l<=U(b)$. For $T=a+r(b-a)>=0$ with $r>=1$, in either time direction,
$ U(T)>= u(l/u)^r. $
If $U(b)<=w$ and $0<q<1$, then $U(a+q(b-a))<=u(w/u)^q$.]

#proof[Weight the modes by their remaining energy at $a$ divided by $u$. The weights sum to at most one. Put any missing weight at zero. Jensen's inequality for the power $r$ applied to $exp(-2lambda_i (b-a))$ gives the first bound. Apply it from $a$ through the interior time to $b$ and take the $q$-th power for the second.]

The bounds survive any fixed nonzero positive measure over the networks and shears of Section 4, provided $U(t)$ is measurable and $E$ integrable. Indeed for each $c>0$, the tangent inequality
$ (1-r)U(a)+(r/c)U(b)<=U(T)/c^r $
integrates directly. Choose $c=l/u$ for the aggregate bounds when $l>0$. The case $l=0$ is immediate. The linear inequality below also integrates. Single modes give arbitrary finite nonzero rate measures.

The companion #mono[heat_interval.py] encloses rational powers by integer square roots and outward rounding. The intersection gives a valid midpoint error bound whenever the data are feasible. It need not be optimal.

== How close can the certificate come?

#lead[Proposition 10.][Fix $E=1$ and any $d>0$. Given $Q(3d)=0.50$ and $Q(4d)=0.51$, the smallest worst-case error at $6d$ over the Euler trials of Section 4 satisfies
$ 0.0077253805 < R_* <= 0.0077253815. $
The lower bound allows the full side record. The upper bound needs just the two heat readings.]

#proof[Extrapolation gives $Q(6d)<=1-0.5(0.49/0.5)^3=0.529404$. To bound it from below put $z=0.30332$, $D=3+2z+z^2$, $B=3(1+z+z^2)^2$ and $A=D-z^4(1+2z)-B$. For $x=exp(-2lambda d)$ the difference
$ D(1-x^6)-A(1-x^3)-B(1-x^4) $
factors as $(1-x)(x-z)^2$ times the nonnegative polynomial
$ D x^3+D(1+2z)x^2+(2z+5z^2+2z^3)x+z^2(1+2z). $
Averaging gives $Q(6d)>=0.513953237$. Use the midpoint $0.5216786185$.

For the converse, choose the four retention factors
$ (1/1024, 12132817/40000000, 49/50, 1-2^(-32)). $
Use the first and last with either interior factor. On each triple solve the three moment equations of orders $0,3,4$ with right side $(1,0.50,0.49)$. Both weight vectors are positive. Their sixth moments differ by more than $0.015450761$. The lift to one 65-phase graph preserves the common side record at any prescribed tracer Mach number. Lean checks the rational inequalities.]
#set par(leading:7.6pt, spacing:9.25pt)

#linebreak-section(10)[Prior work and verification]

== What the result builds on

Bounded-error optimal recovery and affine estimators have a substantial literature \[1\]. Moment matching and best uniform polynomial approximation are dual in classical estimation problems \[2\]. The finite test here combines the finite duality of WP 22 with Helly's theorem and compactness of the fitted values. Degenerate channels and zero error bars require no division by a tolerance.

Sparse positive-measure identification by Chebyshev systems is well established \[3\]. The comparison class matters. We assume both alternatives have at most $s$ atoms and their masses are normalized. Uniqueness against all nonnegative competitors is a different question. Extrapolation of completely monotone functions has been studied under relative agreement on a whole interval \[4\]. We use finitely many exact and bounded-error observations and require one sparse pair to maintain a gap over a chosen interval of future times.

The contribution developed here is the joint result for unknown spectra and physical witnesses. The same counterexample respects the observation protocol, positivity of the graph, the active-rate budget and the finite forecast window. This preprint makes no claim of priority.

== Verification map
#tbl((2.05fr,2.1fr),
  [Statement],[Lean entry points in the Free namespace],
  [Sparse threshold, noisy data],[#mono[sparse_schedule] · #mono[noisy_threshold]],
  [All laws, shared support],[#mono[minimax] · #mono[finite_test] · #mono[worst]],
  [Arbitrary networks and shear],[#mono[network] · #mono[universal_shear]],
  [Thin rate sets, Theorem 6],[#mono[Thin.late_noisy] · #mono[Thin.criterion]],
  [Exact short schedules],[#mono[twice] · #mono[twice_middle] · #mono[twice_large] · #mono[thrice]],
)
#caption[Table 3.][Under #mono[Kasumi.Thermal.Free], 76 new named results in 17 files. The 59-file dependency closure includes 449 named results and 893 kernel theorem declarations. The three standalone proofs for Sections 5, 6 and 9 are audited separately. The Python and plotting code lie outside the proof.]

In the research directory run #mono[python3 -B verify.py free --keep]. For each of #mono[accumulation], #mono[late_pair] and #mono[heat_interval], run #mono[python3 -B verify_example.py NAME] to rebuild and replay the entire closure. The last includes #mono[aggregate] and #mono[conditional_radius].

The local model, graph construction and side record use KASUMI #link("https://github.com/converghub/KASUMI/blob/7add8aa73d5da4d5abba2e701b6438c6bb1f964e/research/output/pdf/thermal.pdf")[WP 22, How many readings determine drag heat?] The formalized upper bound in Section 4 drops its constraint on the initial modal subspace. The worked example and the general existence theorem use the same physical construction.

== References
#tight[
#ref(1)[M. Ettehad and S. Foucart. #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery: dealing with observation errors]. arXiv 2004.00192 (2020).]
#ref(2)[Y. Wu and P. Yang. #link("https://arxiv.org/abs/1504.01227")[Chebyshev polynomials, moment matching, and optimal estimation of the unseen]. arXiv 1504.01227, version 2 (2016), duality discussion after (54).]
#ref(3)[A. Eftekhari, J. Tanner, A. Thompson, B. Toader and H. Tyagi. #link("https://arxiv.org/abs/1804.01490")[Sparse non-negative super-resolution - simplified and stabilised]. arXiv 1804.01490 (2018).]
#ref(4)[H. J. Brown and Y. Grabovsky. #link("https://doi.org/10.1137/24M1652325")[On feasibility of extrapolation of completely monotone functions]. SIAM Journal on Mathematical Analysis 56 (2024).]
]
