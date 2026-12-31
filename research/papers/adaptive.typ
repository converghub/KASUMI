#import "style.typ": *
#show: paper.with(
  id: "WP 41",
  title: "Five measurements attain the error of an infinite table",
  short: "Adaptive experiments in a three-phase shock family",
  date: "30 December 2026",
)
#let tbl(cols,..xs) = tight(table(columns:cols,inset:(x:5pt,y:5pt),..xs))
#let sc(n, title) = linebreak-section(str(n), title)
#set text(size:12pt)
#set par(leading:7.5pt,spacing:10.5pt)
#show math.equation: set text(size:11.6pt)
#show math.equation.where(block:true): set block(above:9pt,below:9pt)

#label[Abstract] \
Consider a thermal instrument with two apertures and a comparison cell that can be queried on any finite grid at any sweep count. How much accuracy is lost by fixing five readings in advance? For the family studied here the loss is zero. We give the exact worst absolute error for every noise scale and prove that no four-query procedure has finite uniform error. The same five readings serve every target grid. A local argument explains the result. A sufficiently large translate of a target sublevel set converts one branch of any successful adaptive tree to fixed linear measurements. Its accuracy improves by the branch's absolute bias, coordinate by coordinate. We give an exact criterion allowing fresh bounded errors on repeated queries. The physical conclusions use a tunable material law and an explicitly realized family of weak solutions.

= 1#h(.65em)What a measurement buys

Write $p>0$ for the additional fractional width of the second aperture. Its total width is $1+p$ times the baseline. Each thermal reading has absolute uncertainty $t$. Each numerical reading at spatial resolution $m$ has uncertainty between $s/m^2$ and $s$, with $t,s>=0$. There is no independence hypothesis.

#lead[Result.][For the mixed menu, the smallest simultaneous worst absolute error on five physical heats and three signed numerical discrepancies is
$ C(p,t,s)=2t/p + max(t,16s). $
The minimization allows arbitrary deterministic adaptive selection, nonlinear decoding and early stopping. A fixed linear decoder attains this value. The formula also holds for the decoder given all readings at once.]

#tbl((1.2fr,1.3fr,1.1fr,1.65fr),[Width $p$],[Thermal $t$],[Numerical $s$],[Best uniform error],
  [$3$],[$0.012$],[$0.00025$],[$0.020$],
  [$3$],[$0.012$],[$0.00075$],[$0.020$],
  [$3$],[$0.012$],[$0.00150$],[$0.032$])
#caption[Table 1.][Dimensionless examples. Reducing numerical uncertainty below $t/16$ leaves the optimum unchanged while the thermal budget stays fixed.]

Earlier KASUMI results give this upper bound and prove sharpness locally for small noise. Here we remove the small-noise qualification by varying the material and drive. A fixed material, a different probe menu or side information about the magnitudes can change the optimum.

#sc(2,"The range of physical experiments")

Fix duration $T>0$, a cylindrical interface arc, an observation band $(a,b)$ and a calibrated gas profile. The moving control cell cuts a compressive gas shock, the liquid layer and the deforming solid of WP 30. For the independent energy coordinates use
$ x=(H,D,F,S,L) $
in the order of shock heating, intercomponent drag, liquid viscosity, solid viscosity and interfacial slip. The fields supply the heating integrals, including surface measures. The construction in WP 34 verifies the component weak laws, traction and energy accounts on its prescribed cells.

== Which quantities stay fixed?

The gas data include a shock-relative upstream normal Mach number $N>1$ and ratio of specific heats $gamma>1$. We require the arc gap of WP 34 to be below $1/gamma$, the band to be legal and the exchange fraction to lie in $(0,1)$. At $q=-1/2$, the profile $u$ and boost $v$ obey
$ u'(q)=-omega/N, quad (N u(q)+v_0)^2+v_1^2+v_2^2=M^2 u(q)^2. $
The laboratory Mach number $M>=0$ and signed vorticity $omega$ can be prescribed. At $M=0$ the transverse boost must vanish. Local profiles are retained on any set of sites containing $q$, even on the entire section. The condensed material phases share a law. Its pressure offset may rise above a specified baseline. Reference density and drive may change between experiments.

#lead[Proposition 1.][Let $H_*$ denote the unavoidable gas contribution from the prescribed samples, the visible term of WP 34. The range of the vector $x$ at this setting is
$ U={x : H>H_*, quad D,F,L>0, quad 7F<=2S, quad S<7F}. $
For every $A>max(0,H_*)$, the closed cube of radius $A$ in the maximum norm about $x_A=A(2,2,8,40,2)$ lies in $U$.]

#proof[The range is the projection of the joint realization theorem, with the material contribution existentially quantified. For the cube, $H>=A>H_*$, $D,L>=A$, $F in [7A,9A]$ and $S in [39A,41A]$. Hence $7F<=63A<78A<=2S$ and $S<=41A<49A<=7F$.]

The cube supplies pairs of distinct physical solutions. Its scale is unrestricted precisely because this experiment class allows arbitrarily large loads. The argument gives no such freedom in a vessel with prescribed material constants.

#sc(3,"What the instruments measure")

The thermal readings are net internal energy changes including transport, with reversible work removed, through two observation geometries. Write $W=D+F+S+L$. The calibrated readings are
$ A_0 x=H+W, quad A_1 x=H+(1+p)W. $
A grid query $d=(m,n,j)$ selects positive layer and step counts and a nonnegative number of sweeps. It returns one scalar, the stopped internal energy increment $I_d$ of the matched open comparison cell. Put $h=T/n$, $f=1/m^2$ and
$ b=1/(1+h), quad theta=b+(h/(1+h))^(j+1), quad c=(2h)/(exp(2h)-1), $
$ alpha=(1-b^(2n))/(1-exp(-2T))-c, quad beta=(b^(2n)-theta^(2n))/(1-exp(-2T)). $
In WP 36 the actual energy update is decomposed by changing the spatial rule, time rule and momentum solve successively. In these coordinates,
$ X_d = -f(F/4+S/28), $
$ Y_d = alpha D + f/n (F/4-S/28), quad Z_d=beta D, $
$ A_d x=I_d=X_d+Y_d+Z_d. $
These identities apply to the physical integrals matched to the comparison cell. Each query reads their signed sum. A device reporting the three terms separately would define a different problem.

#lead[The estimation task.][The target $G_d x=(H,D,F,S,L,X_d,Y_d,Z_d)$ contains all five coordinates of $x$. For a vector of error budgets $R$, each estimate $z$ must satisfy $abs(z_k-(G_d x)_k)<=R_k$ for every compatible physical trial and every admissible sequence of answers.]

The input and target meshes may differ. Neither an exact fluid field nor a converged run appears in the decoding formula. Target errors here refer to the three defined changes in one scalar comparison problem. The price $C$ quantifies the remaining uncertainty of estimates of all eight components.

== A geometric consequence

Let $U$ be as in Proposition 1. For arbitrary $A>0$ there is $x$ such that $x+v in U$ whenever $abs((G_d v)_k)<=A$ for all $k$. Indeed those inequalities bound each of the first five coordinates of $v$ by $A$. Choose a cube from Proposition 1 with a larger radius. This argument is uniform in the target grid.

#sc(4,"How an adaptive branch constrains error")

Let $V=RR^J$ with finite $J$. Allow any set $Q$ of linear readings $A_i:V->RR$, and write $G$ for eight linear target rows. A deterministic tree of depth at most $n$ either returns a vector or chooses an index and continues as a function of the real answer. An answer at $i$ may be any $y_i$ in $[A_i x-e_i,A_i x+e_i]$ with $e_i>=0$. Different visits need not agree. A valid rule must work on all such histories at every $x in U$.

For a lower bound, supply a consistent table $y$ at $x$. Keep only the actually queried indices $q$, dropping earlier duplicates and leaving their last occurrences in order. Write
$ b_i = y_i-A_i x, quad sigma_i=e_i-abs(b_i), quad delta_k=z_k-G_k x $
for its offsets, unused error margins and signed estimation errors. A direction $v$ is invisible at these margins if $abs(A_i v)<=sigma_i$ for $i in q$.

#lead[Lemma 2.][Suppose $A>0$ and $R_k<A$ for every target. Assume the following local condition at $x$,
$ (forall k, abs(G_k v)<=A) => x+v in U. $
Then on this branch every invisible $v$ satisfies
$ abs(G_k v)+abs(delta_k)<=R_k quad "for each" k. $]

#proof[First take $v$ satisfying the premise of the local condition. Both signs give states in $U$. The same answers at the queried indices are feasible for both signs, since $abs(b_i plus.minus A_i v)<=e_i$. For every off-branch index use its own state's exact answer. Induction on the tree gives identical questions and outputs. Now $abs(delta_k plus.minus G_k v)<=R_k$ for both signs. The larger absolute value equals the sum of the absolute values.

If a direction violates the premise, take $m=max_k abs(G_k v)>A$. The direction $(A/m)v$ is still invisible and satisfies the premise. At a maximizing coordinate it would give $A<=R_k$, a contradiction. This removes the size restriction on $v$.]

No connectedness of $U$ is used. In practical terms, an estimator which shifts its answer at an interior noiseless experiment spends part of its accuracy allowance on that shift. All unresolved directions must fit within the smaller allowance.

#{
  let x0 = 43pt
  let tick(i,lab,col) = {
    let x=x0 + i*46pt
    place(top+left,dx:x,dy:29pt,line(start:(0pt,-6pt),end:(0pt,8pt),stroke:1pt+col))
    place(top+left,dx:x - 30pt,dy:44pt,box(width:60pt,align(center,text(fill:col,size:10pt,lab))))
  }
  block(width:100%,height:65pt)[
    #place(top+left,dx:x0,dy:29pt,line(length:368pt,stroke:.7pt+grey))
    #place(top+left,dx:x0 + 46pt,dy:29pt,line(length:276pt,stroke:3pt+teal))
    #tick(0,[$-4$],grey) #tick(1,[$-3$],teal)
    #tick(4,[$0$],ink) #tick(5,[$1$],rust) #tick(7,[$3$],teal) #tick(8,[$4$],grey)
    #place(top+left,dx:x0 + 195pt,dy:3pt,text(size:10pt,fill:rust)[estimate])
  ]
}
#caption[Figure 1.][A one-coordinate slice relative to the exact target. With budget 4 and bias 1, indistinguishable symmetric displacements can extend at most to $plus.minus 3$. The estimate must protect both ends of the green interval.]

#sc(5,"A signed certificate for every row")

Fix a finite list of readings. For finite index sets $I,J$, field $K$ with a compatible linear order, and linear forms $A_i,L$ on $K^J$, the following result includes zero measurement allowances and an empty list of readings. We write $w dot b=sum_i w_i b_i$.

#lead[Lemma 3.][If $abs(b_i)<=e_i$, then
$ forall v, quad (forall i, abs(A_i v-b_i)<=e_i) => L v <= B $
holds if and only if there are signed multipliers such that
$ L=sum_i w_i A_i, quad w dot b + sum_i abs(w_i) e_i <= B. $]

#proof[The reverse direction follows by expanding the claimed linear combination and bounding each error separately. For necessity replace $v$ by a difference $v^+ - v^-$ of two nonnegative vectors. The origin is feasible. Apply the upper-support criterion for closed nonnegative variables in WP 39 with the same low and high coefficient matrix. On the positive copy of coordinate $j$ we obtain
$ L(epsilon_j) <= sum_i w_i A_i (epsilon_j), $
where $epsilon_j$ denotes the unit vector. The negative copy gives the opposite inequality. Equality on the coordinate vectors gives equality of the forms. Combining the two multipliers at each instrument into one signed weight gives the stated cost. No normalization divides by an error allowance.]

== The cost of bias

Apply Lemma 3 with $b=0$ and error allowances $sigma$ from Section 4. For the actual list $q$ there exist weights $w_(k i)$ satisfying
$ G_k=sum_(i in q) w_(k i) A_i, quad
  sum_(i in q) abs(w_(k i)) sigma_i + abs(delta_k) <= R_k. $

On the exact branch $y_i=A_i x$, this is a certificate for the full errors $e_i$. The linear rule can be used throughout $V$, even at states outside $U$. For an off-centre table the conclusion uses the smaller margins $sigma_i$. Replacing these with full errors in this last case would require another argument.

The multipliers depend on the selected list and target. This is an existence theorem over real data. WP 40 describes a separate finite certificate for particular observation tables with interval coefficients.

#sc(6,"The attainable budgets")

Allow a predicate $P(q)$ on the ordered list of distinct queries, with duplicates removed as above. It can encode permitted inventories, total costs on distinct indices, or a joint restriction on instruments. A tree must respect it for every feasible history. A fresh visit costs one unit of depth even when the index has already occurred.

#lead[Theorem 4.][Suppose the local condition of Lemma 2 holds at some $x$ for some $A>0$ strictly greater than each $R_k$. There is a successful tree of depth at most $n$ satisfying $P$ if and only if there is a list of distinct queries $q$ of length at most $n$ such that $P(q)$ and
$ forall k, quad G_k=sum_(i in q) w_(k i) A_i, quad
   sum_(i in q) abs(w_(k i))e_i <= R_k $
for some matrix of real weights. In particular, if the local condition holds somewhere for each arbitrarily large scale, the complete attainable region of error budgets is the same for adaptive trees and fixed linear surveys.]

#proof[For necessity, select the branch obtained with exact answers at $x$. This is a legal history even under fresh errors on repeated queries. Deduplication preserves list admissibility by definition of $P$. Use Lemmas 2 and 3, and discard the nonnegative bias term in the resulting inequalities.

For sufficiency, ask precisely $q$ in order and return the indicated matrix times the recorded answers. Each index occurs once. Induction on the length of this fixed tree identifies every trace with a vector of individually feasible answers. Exactness of the linear rule and the triangle inequality give the desired bounds on every trace.]

== Application to measured fields

By Proposition 1, the physical range supplies the scale needed at any finite budget. The theorem applies to any linear menu for which actual measurements agree with the specified forms on each trial. For the mixed menu this agreement is proved for the continuum thermal integrals and the numerical increment.

For a fixed list the criterion is a finite linear feasibility problem after splitting signed weights. If the instrument set is infinite, finding the best list still requires an argument. The next two sections solve this design problem for the mixed menu.

#lead[Example.][Suppose two independent unknowns have readings $x_1+x_2,x_1-x_2$ of respective accuracies $0.1,0.3$. Each coordinate uses half of each reading, giving a simultaneous budget $0.2$. A perturbation $(0.2,-0.1)$ saturates the first coordinate. At every centre with sufficient room, equality forces zero bias there on an exact branch using these readings.]

#sc(7,"Why an infinite table cannot improve the price")

Take the single direction
$ v=(t+2t/p, 0, 2s,14s,-(2t/p+16s)). $
Its projection onto the two apertures is $t,-t$. The drag coordinate is zero. The shear entries cancel in the difference $F/4-S/28$, leaving exactly $-s/m^2$ in the output of every numerical query.

#tbl((1.2fr,1.3fr,1.5fr,1.15fr),
  [Probe], [At $x-v$], [Common answer], [At $x+v$],
  [Flat], [$A_0 x-t$], [$A_0 x$], [$A_0 x+t$],
  [Enlarged], [$A_1 x+t$], [$A_1 x$], [$A_1 x-t$],
  [Grid $d$], [$A_d x+s/m^2$], [$A_d x$], [$A_d x-s/m^2$])
#caption[Table 2.][The exact table at $x$ is consistent with both perturbed experiments. The grid row covers arbitrarily large spatial or temporal resolutions and zero or more sweeps.]

#lead[Theorem 5, lower bound.][Fix any setting of Section 2. Every decoder that receives all the readings simultaneously and can then be asked about any target grid incurs worst absolute error at least $C(p,t,s)$. The same lower bound applies to every finite adaptive tree for each fixed target.]

#proof[Choose $x=x_A$ with $A$ greater than $H_*$, zero and every absolute coordinate of $v$. Both perturbed states have physical realizations at the same prescribed setting. In particular the retained gas data and the observer are identical. The error allowances include the deviations in Table 2. Any decoder must give one answer to the common table. The first coordinate differs by $2(t+2t/p)$, the fifth by $2(2t/p+16s)$. Halving the larger gap gives $C$. A finite tree sees a subset of the same answers on both experiments. Equivalently use Lemma 2 at a sufficiently large centre.]

More precisely, at the common table an absolute bias $d_H$ on the shock entry requires a budget of at least $t+2t/p+d_H$. An absolute bias $d_L$ on the slip entry requires $2t/p+16s+d_L$. At $t=16s$ both entries are forced at optimum. A measurement table at a different point need not have this property.

#lead[A limiting experiment.][Even a sequence of meshes with $m$ tending to infinity can fail to distinguish the two states. Their increment difference has magnitude $2s/m^2$, exactly twice the smallest permitted numerical uncertainty at each $m$. Accurate measurement of a single linear combination cannot resolve the missing direction.]

#sc(8,"The fixed five-reading solution")

Use both thermal instruments and three numerical queries. The schedule depends only on the observation duration. A zero sweep count freezes drag velocities in that comparison. All three spatial counts are one.

#tbl((1.55fr,1fr,1.1fr,1.8fr), [Query], [Layers $m$], [Steps $n$], [Sweeps $j$],
 [Run], [$1$], [$1$], [$5 ceil(T)$],
 [Hold], [$1$], [$1$], [$0$],
 [Replay if $T<=7/4$], [$1$], [$64$], [$2$],
 [Replay otherwise], [$1$], [$max(8,ceil(2T))$], [$0$])
#caption[Table 3.][Use one of the two replay rows. The requested output grid plays no part in this choice.]

With thermal readings $y_0,y_1$, put $hat(W)=(y_1-y_0)/p$, $hat(H)=y_0-hat(W)$. The three comparison rows at their specified grids take the form
$ I_1=u D-S/14, quad I_2=-c(T) D-S/14, quad I_3=w D-a F-b S, $
where $u,w$ are the corresponding $alpha+beta$ of Section 3, $a=(1-1/n)/4$ and $b=(1+1/n)/28$ use the replay count. Subtract the first two readings to recover $D$, then solve the second for $S$, the third for $F$ and the thermal sum for $L$. Apply Section 3 to any target grid.

#lead[Theorem 6, attainment.][This reconstruction attains the lower bound of Theorem 5 on every target grid, also when a fresh uncertainty is allowed on each visit.]

#proof[The schedule inequalities of WP 36 give $u+c(T)>=1/4$ and $a>0$. The inverse bounds from its linear control lemma are $8s,16s,14s$ on $D,F,S$, and $16s$ on their sum. This last inequality uses the coupled rows and is essential. Thus the error on $L$ is at most $2t/p+16s$ and the one on $H$ is at most $t+2t/p$. The induced errors on $X,Y,Z$ are at most $9s/2,25s/2,8s$ since $f<=1$, $abs(alpha)<=1$ and $abs(beta)<=1$. Each is at most $C$. The fixed survey asks these five distinct queries exactly once. Its trace therefore satisfies the same five individual error bounds.]

The inverse need not be a physically admissible state at noisy inputs. Its guarantee is componentwise. WP 40 exploits feasibility after an actual measurement.

#tbl((1.55fr,1fr,1fr,1fr),[Duration],[Run],[Hold],[Replay],
  [$T=1/20$],[$(1,1,5)$],[$(1,1,0)$],[$(1,64,2)$],
  [$T=2$],[$(1,1,10)$],[$(1,1,0)$],[$(1,8,0)$])
#caption[Table 4.][The two replay regimes. Each triple lists layers, steps and sweeps. The long-duration example uses two distinct frozen grids.]

#sc(9,"Which readings must appear")

For a trial $x$ in the admissible region let
$ r(x)=min(H-H_*, D,L,(7F-S)/8). $
The lower shear inequality $7F<=2S$ is deliberately absent here. Equality on this face is included.

#lead[Theorem 7.][For any uniform finite bound $B$ on the eight entries, a successful adaptive tree has depth at least five. On every feasible history at a trial with $2B<r(x)$ it actually queries both thermal channels and at least three linearly independent numerical rows. Thus the minimum depth at error $C$ is five.]

#proof[Suppose the distinct rows on a realized path have a nonzero common null vector $v$. Normalize so that $max_i abs(v_i)=1$. Pick $a$ strictly between $2B$ and $r(x)$ and choose the sign of $v$ to make $2v_S-7v_F>=0$. Both shock excess and the strictly positive drag and slip remain positive in $x+a v$. The margin $7F-S$ can lose at most $8a$, so it remains positive. Along with $7F<=2S$, this also implies $F>0$. Thus the displaced state is physically realizable.

Each visited channel has the same exact response on both trials. Induction transports the whole trace, including any differences between repeated answers. The common estimate cannot be within $B$ of both values of a coordinate changed by $a$. Full rank is necessary.

If the flat reading is missing, $(-(1+p),0,0,0,1)$ is a common null vector. If the enlarged one is missing use $(-1,0,0,0,1)$. Restricting the query matrix to directions $(0,d,f,s,-d-f-s)$ kills both thermal rows. The remaining rows must have rank three on that space. Finally, the family contains states with $r(x)$ arbitrarily large. Following an exact history at such a state proves the depth bound. Table 3 proves attainability.]

The rank argument counts the measurements actually taken. A branch terminated early is never completed with fictitious measurements. The conclusion at small $r(x)$ is intentionally weaker. For example, the existence of one short branch near a boundary would not contradict the lower bound on worst-case depth.

#lead[What zero error implies.][For every physically attainable state $r(x)>0$. If the eight targets must be exact throughout this family, the rank conclusion therefore holds on every feasible history, even at $7F=2S$. This is a statement about the required measurements of a successful procedure. A procedure cannot meet the demand with a strictly positive optimal price.]

#sc(10,"Provenance and interpretation")

== Relation to optimal recovery

Optimal linear reconstruction for convex classes has a long history #link("https://www.mathnet.ru/eng/zvmmf6826")[[1]]. Adaptive versus fixed measurement in the presence of noise has been studied directly by Osipenko #link("https://doi.org/10.1016/j.jco.2018.12.001")[[2]]. Computational recovery under bounded observation errors and the distinction between local and global criteria are treated by Ettehad and Foucart #link("https://arxiv.org/abs/2004.00192")[[3]]. No general priority for the use of linear recovery or indistinguishable inputs is claimed here.

The specific statements to compare are the extraction of a signed rule with coordinatewise bias savings from one interior branch, the transfer to a tunable family with prescribed gas samples, and the simultaneous sharp price attained on a specified five-query schedule. The physical model is restrictive. We do not infer a guarantee for arbitrary shock interactions, unknown moving interfaces, arbitrary elastic deformations, or errors of a complete three-dimensional discretization.

== Verification

From the repository’s research directory run #mono[python3 verify.py adaptive]. The toolchain is Lean 4.19.0 with the mathlib revision recorded in #mono[verify.py]. The source index is #mono[records/adaptive/claims.tsv]. Module suffixes below follow #mono[ImpactAdaptive]. The namespace is #mono[Kasumi.Impact.Port.Adaptive].

#tbl((1.15fr,1.7fr,2.5fr),[Result],[Module suffix],[Principal declarations],
 [Proposition 1],[Laboratory],[#mono[range_iff, in_lab, broad]],
 [Lemmas 2–3],[Slack, Weights],[#mono[trade, shifted, centered]],
 [Theorem 4],[Static, Robust, Instrument],[#mono[linearize, fresh_frontier], #mono[physical_frontier]],
 [Theorems 5–6],[All, Mixed, Price],[#mono[full_price, always, price]],
 [Theorem 7],[Count],[#mono[needed, at_least_five, five]])

#tight[
#ref(1)[N. S. Bakhvalov. #link("https://www.mathnet.ru/eng/zvmmf6826")[On the optimality of linear methods for operator approximation in convex classes of functions]. _USSR Comput. Math. Math. Phys._ 11(4), 244–249, 1971.]
#ref(2)[K. Yu. Osipenko. #link("https://doi.org/10.1016/j.jco.2018.12.001")[Generalized adaptive versus nonadaptive recovery from noisy information]. _Journal of Complexity_ 53, 162–172, 2019.]
#ref(3)[M. Ettehad and S. Foucart. #link("https://arxiv.org/abs/2004.00192")[Instances of computational optimal recovery. Dealing with observation errors]. arXiv 2004.00192, 2020.]
]
