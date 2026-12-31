#import "style.typ": *
#show: paper.with(
  id: "WP 32",
  title: "Recovering shock heating from incomplete material data",
  short: "Material laws, moving volumes and stopped solves",
  date: "30 December 2026",
)
#set text(size:12.05pt)
#set par(leading:7.45pt,spacing:10.4pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#let sec(n,body)=linebreak-section(n,body)
#let cite(n,a)=link(a,[\[#n\]])
#let thm(n,body)=lead([Theorem #n.],body)
#label[Abstract] \
Given a flow with solid shocks, we ask which measurements separate shock heating from reversible work when a common material law is only partially known. We characterize exact recovery by equality of signed measures on the unresolved states. An affine estimator attains a sharp error bound for correlated measurement errors. Its intercept uses covered states and observable front data. For the noiseless record of a moving-volume experiment we obtain the complete small-noise set of five heat integrals, three signed numerical errors and work under a two-bound model for the numerical history. A separate construction supplies verified quadrature bounds for a curved three-phase test. We formalize the results in Lean 4.

= 1#h(.65em)Which errors can occur together?

A report gives a shock heat $H$ and reversible work $W$. Suppose a change of material law increases $H$ by one unit and decreases $W$ by one. A second ambiguity concerns the numerical errors $X,Y,Z$ from space discretization, time stepping and a stopped solve. If their sum is fixed, the allowed changes in these three entries can have only two independent coordinates.

#{
  set text(size:9.6pt)
  let edge=.6pt+rule
  let dash=(paint:grey,thickness:.65pt,dash:"dashed")
  let pane(x,t)=place(top+left,dx:x,head(t))
  let at(x,y,t)=place(top+left,dx:x,dy:y,t)
  let seg(x,y,a,b,s)=place(top+left,line(start:(x,y),end:(a,b),stroke:s))
  box(width:100%,height:161pt)[
    #pane(8pt,[Caloric uncertainty])
    #pane(241pt,[Numerical uncertainty])
    #at(48pt,32pt,rect(width:116pt,height:94pt,stroke:dash))
    #at(278pt,32pt,rect(width:116pt,height:94pt,stroke:dash))
    #at(278pt,32pt,polygon(fill:tint,stroke:1.2pt+teal,(0pt,0pt),(0pt,31.33pt),(116pt,94pt),(116pt,62.67pt)))
    #for x in (106pt,336pt){
      seg(x,23pt,x,136pt,edge)
      seg(x - 73pt,79pt,x+73pt,79pt,edge)
    }
    #seg(48pt,32pt,164pt,126pt,1.55pt+teal)
    #for (x,y) in ((48pt,32pt),(164pt,126pt),(278pt,32pt),(278pt,63.33pt),(394pt,126pt),(394pt,94.67pt)){
      at(x - 2pt,y - 2pt,circle(radius:2pt,fill:teal))
    }
    #for x in (106pt,336pt){
      at(x - 2.5pt,76.5pt,circle(radius:2.5pt,fill:rust))
    }
    #at(13pt,72pt,[$Delta W$])
    #at(182pt,72pt,[$Delta H$])
    #at(240pt,72pt,[$Delta Y$])
    #at(412pt,72pt,[$Delta X$])
    #for (x,y,t) in ((47pt,129pt,[$-1$]),(159pt,129pt,[$1$]),(272pt,129pt,[$-2$]),(390pt,129pt,[$2$]),(35pt,25pt,[$1$]),(27pt,116pt,[$-1$]),(266pt,25pt,[$3$]),(258pt,116pt,[$-3$])){
      at(x,y,t)
    }
    #at(49pt,148pt,[$Delta H+Delta W=0$])
    #at(278pt,148pt,[$abs(Delta X+Delta Y)<=1$])
  ]
}
#caption[Figure 1.][The dashed boxes show separate ranges. The line and parallelogram show feasible changes with $abs(Delta H)<=1$, $abs(Delta X)<=2$ and $abs(Delta Z)<=1$. The center of each set is marked in orange. The volume balance is exact throughout.]

#lead[Consequence.][Separate bars allow errors up to 2 for $H+W$ and 5 for $X+Y$. Preserving the common causes gives 0 and 1 respectively. Section 9 derives the sharp bound for every linear combination. Section 10 specifies what must hold to apply the bounds to a finite-volume computation.]

#slot[Two tests for a simulation.][First ask whether the observations determine a requested heat integral. A solver can return the correct total for several incompatible physical allocations. Then ask how precisely it integrates known profiles. Sections 12–17 treat this second question for an exact solution where a thin vortical layer can have arbitrarily large central curl.]

#mini[The flow, covered material states and four non-shock heat channels are fixed in this inverse problem. An application must establish these data separately. The bounds concern integrated quantities.]


#sec(2)[The flow and the available data]

Let $A subset.eq RR times RR^3$ contain the observations. A finite tree of $C^1$ coordinate graphs partitions space-time. At each split, the negative and positive open sides pass to two subtrees. The parent owns the cut. A face integral uses the two visible traces, clipping all descendants to their open sides. This convention also covers coincident cuts. A test window $phi>=0$ is measurable, bounded on compact sets and compactly supported, with $phi=0$ off $A$. A signed gauge is the difference of two such windows.

== What counts as a solution?

Assume a baseline coupled solution with a finite index set of constituents, $C^1$ leaf currents and the bulk and joint laws of #mono[Flow.CoupledLaw]. Write $rho,u,e,p,theta,j_q$ for density, velocity, specific thermal energy, pressure, temperature and heat flux. With deformation $F$, strain rate $E="sym" nabla u$, specific stored energy $U(F)$ and derivative $P$, use
$ sigma=-p I+rho P F^top+2mu E+zeta ("div" u)I,
 quad Phi=2mu norm(E)^2+zeta ("div" u)^2, $
where $mu,zeta>=0$. The transport law is $D_t F=(nabla u) F$. The thermal current is $J=(rho e,rho e u+j_q)$. Define $(L_k u)_i=sum_j k_(i j)(u_i-u_j)$ and similarly $L_h theta$ with symmetric nonnegative coefficients. For each constituent, the energy equations include
$ "Div" J_i = -p_i "div" u_i + Phi_i + 1/2 sum_j k_(i j) abs(u_i-u_j)^2 -(L_h theta)_i . $

#tbl((1.17fr,1.47fr,1.4fr),
 [Rows per constituent],[Bulk sources],[Interface data],
 [Mass and momentum (4)],[$0$, $-L_k u$],[No mass source, traction load],
 [Total energy (1)],[$-L_k abs(u)^2/2-L_h theta$],[Mechanical power],
 [Solid columns and deformation (12)],[Zero, with the solid rows masked in fluid],[Compatibility on crossings, swept terms at contact],
 [Thermal energy (1)],[Equation above],[Work + shock heat + slip heat],
)
#caption[Table 1.][Each row is a weak conservation law. For each graph the jump is contracted with its space-time conormal. Local constitutive and trace conditions select the permissible loads. WP 29 develops this formulation.]

With $m=rho(1,u)$, the first two groups of currents are $m$, $m u_j-(0,sigma_(j dot))$ and $J+m(U+abs(u)^2/2)-(0,sigma^top u)$. Write $C_a=(0,rho F_(dot a))$ in the solid. The twelve rows use $C_a$ and $m F_(j a)-u_j C_a$. At a shock, contraction of the deformation rows and continuity of $n dot C_a$ and $n dot m$ give $(n dot m)[F_(dot a)]=(n dot C_a)[u]$ for conormal $n$. Work in the thermal row follows by subtracting kinetic and stored energy transport.

#slot[What the data fix.][After summing the thermal rows, exchange cancels.] The five nonnegative contributions are shock heating $H$, drag $D$, fluid and solid viscous heating $F_v,S_v$, and slip $L$. Work $W$ includes signed volume compression and reversible work on fronts. Only $H$ and $W$ can vary in our material experiment. For a smooth compactly supported window we can obtain the sum of all six terms from the negative pairing of the aggregate thermal current with $nabla_(t,x) phi$. A moving cell instead uses one-sided traces and exterior flux as in Section 9.

#mini[We assume the physical data, geometry and fixed loads. We also require measurable and locally bounded baseline heat data on the leaves and selected traces. The experiment varies the allocation of heat at selected solid shocks while preserving every right-hand side in Table 1. The temperature and heat flux must themselves obey the stipulated laws.]


#sec(3)[From shocks to measures on state space]

A caloric law $f(tau,eta)$ supplies specific energy at specific volume $tau>0$ and entropy coordinate $eta$. On $cal(D)=(0,infinity) times RR$ impose smoothness, $partial_tau f<0$, $partial_eta f>0$ and, for fixed $kappa$ and every direction $d!=0$,
$ D^2 f[d,d]>0, quad kappa D^2 f[d,d]<norm(d)^2. $
Taking $kappa=0$ drops the curvature cap. In the formalization $f$ is defined on the whole plane, with the inequalities only on $cal(D)$. Let $S$ be the set of covered states. We keep the germ of $f$ at every point of $S$. Thus a compatible $g$ meets the same strict inequalities and agrees with $f$ in a neighborhood of each such point. Continuity gives equality on $cal(D) inter overline(S)$.

== A skipped thermodynamic state

On a marked solid shock let $nu$ be its spatial unit normal and $V$ its signed speed. Call the side from which the mass enters “in” and the side it leaves “out”. Let $c>0$ convert graph parameter measure to spatial area times time and $j=rho (u dot nu-V)$ on either trace. The tagged energy at entropy $s$ is $g(tau,lambda s)$ for known $lambda>0$. Require both tagged trace states to lie in $S$. With
$ m=c abs(j), quad x=(tau_"out",lambda s_"in"), quad z=(tau_"out",lambda s_"out"), $
the selected shock heat per parameter volume is
$ m(e_"out"-g(x)), quad e_"out"=g(z), quad s_"out">=s_"in". $
A comparison with isentropic compression at the same final volume also occurs for ideal-gas shocks #cite(1,<r1>). Changing $f$ to $g$ subtracts $m(g-f)(x)$ from shock heat and adds it to work. Agreement of trace germs preserves the front law. Every unmarked joint retains its loads.

#thm(1)[For each window, push forward $m phi$ times parameter measure by $x$ at every visible marked face and sum over faces and constituents to obtain $mu_phi$. This is a finite positive measure. When $g-f$ is integrable against it,
$ H_phi (g)=H_phi (f)-integral_(cal(D)) (g-f) dif mu_phi . $
The work changes by the opposite amount. All weak rows remain valid.]

#proof[Assume measurable state maps and measurable, locally bounded mass factors. Compact support restricts each integral to a compact parameter region. On a single face the identity is the pushforward formula. Induct over the tree, restricting $phi$ to each open side and adding the parent integral once. The thermal jump uses only the invariant sum. The remaining jump data and bulk fields are unchanged.]

#{
  set text(size:10pt)
  let at(x,y,t)=place(top+left,dx:x,dy:y,t)
  let seg(x,y,a,b,s)=place(top+left,line(start:(x,y),end:(a,b),stroke:s))
  box(width:100%,height:113pt)[
    #seg(20pt,6pt,20pt,98pt,.7pt+grey)
    #seg(20pt,98pt,192pt,98pt,.7pt+grey)
    #seg(65pt,25pt,65pt,77pt,1.3pt+teal)
    #seg(65pt,77pt,148pt,77pt,1.3pt+teal)
    #seg(65pt,25pt,148pt,77pt,(paint:grey,thickness:.8pt,dash:"dashed"))
    #for (x,y) in ((65pt,25pt),(148pt,77pt)){
      at(x - 3pt,y - 3pt,circle(radius:3pt,fill:ink))
    }
    #at(61.5pt,73.5pt,circle(radius:3.5pt,stroke:1.3pt+rust,fill:white))
    #at(3pt,2pt,[$eta$])
    #at(196pt,91pt,[$tau$])
    #at(72pt,13pt,[Outlet $z$])
    #at(151pt,65pt,[Inlet])
    #at(34pt,64pt,text(fill:rust,[$x$]))
    #at(220pt,10pt,block(width:224pt)[
      #head[Figure 2.] In compression, the measured pair lies at the ends of the dashed segment. The thermal convention uses the two solid line segments. The energy at the open circle controls the split. The actual shock need not visit this state.
    ])
  ]
}

#mini[We require this integrability for every window. Section 4 relates it to finiteness of physical shock loads. A gauge $i$ has signed measure $mu_i=mu_(phi_i^+)-mu_(phi_i^-)$ and reading $H_i=H_(phi_i^+)-H_(phi_i^-)$.]


#sec(4)[Calibration from covered states]

The difference formula in Theorem 1 seems to require $H_phi (f)$ and the energy of $f$ at every missed state. We can eliminate both from a decoder. A key step is to integrate a correction without putting any global growth assumption on the energy.

For $x=(tau,eta)$ define
$ cal(L)(x)={ z in cal(D) inter overline(S) : z_1=tau, z_2>=eta },
 quad u(x)=inf_(z in cal(L)(x)) f(z), $
using first and second coordinates in the displayed order. Assign $u(x)=0$ if the set is empty. The function $u$ uses only energy values on the covered closure. It can fail to be a smooth material law. Its role is to give a common calibration.

#thm(2)[On marked faces $cal(L)(x)$ contains the outlet state. For any compatible $g$,
$ g(x)<=u(x)<=e_"out", quad 0<=m (u(x)-g(x))<=m(e_"out"-g(x)). $
The quantity $u-f$ is integrable on $cal(D)$ against every $mu_phi$. A compatible $g$ has this same integrability property for $g-f$ if and only if its physical shock loads are integrable on every window, face by face after clipping.]

#proof[Positive entropy derivative and $s_"out">=s_"in"$ give both inequalities. Every compatible $g$ gives the same infimum, since the values on $cal(D) inter overline(S)$ agree. At each covered point in this intersection one may take $z=x$, so $u$ actually reproduces $f$ there.

For measurability, form the relation $(x,z)$ with $z in cal(L)(x)$, first without a level restriction and then with $f(z)<a$. The volume equality, entropy ordering and membership in $overline(S)$ are closed constraints. The remaining conditions on $z$ are open by continuity in $cal(D)$. Their intersection is locally closed in Euclidean space, hence a countable union of compact sets. Its projection to $x$ is Borel. These two projections and the empty-set convention give the strict sublevel sets of $u$.

The displayed upper bound for $g=f$ allows integration against the baseline physical dissipation. Use the pushforward on each visible face and sum. If $g$ has integrable loads, the identical argument applies to $u-g$. Their difference gives $g-f$. Conversely, the baseline load and the correction $m(g-f)(x)$ are integrable on each clipped face. Adding or subtracting them preserves integrability.]

#slot[Observable constant.][Compute $H_phi (u)$ directly by retaining the unmarked shock loads and using $m(e_"out"-u(x))$ on marked faces. It is nonnegative and bounded above by every admissible physical reading on a nonnegative window. For signed gauges take the difference only after this calculation.]

#slot[Why the comparison matters.][Take a front with $m=2$, $e_"out"=8$, $g(x)=5$. If the least covered energy above $x$ is 7, the heat is 6 and the common contribution is 2. The correction is 4. A lower bound can thus be useful even if it misses most of the heat. The signed-gauge intercept below accounts for the missing part.]

#mini[The calibrator uses a vertical infimum over covered states. For general coverage this is a mathematical specification. A finite material table or another effective representation is needed for numerical evaluation.]

#sec(5)[What one adaptive record determines]

A deterministic decision tree asks for a signed heat reading or inspects the entire germ of the law at a chosen point. Either answer can determine the next query. Each branch terminates, with no requirement of a uniform bound on length. Run the tree at $f$ without noise. List the gauges $1,...,m$ in their order on that branch, including repeats. Let $P$ be the finite set of inspected sites. Write $H_0$ for the requested signed gauge.

#slot[Unresolved states.][Set $U=cal(D) without overline(S)$, $P_0=U inter P$ and $O=U without P_0$. For $c in RR^m$ define the signed measure]
$ nu_c=mu_0-sum_(i=1)^m c_i mu_i . $
Say $c$ is exact if $nu_c$ vanishes on all Borel subsets of $O$. The equality is an identity of restricted measures, potentially an infinite set of constraints. It is the analogue here of reproducing a measurement kernel #cite(2,<r2>).

#thm(3)[All observable laws reproducing this exact adaptive record agree on $H_0$ if and only if exact weights exist. Equivalently, for any two observable laws, equality of their fixed gauge readings and of just their energy values at $P_0$ forces the same target. If the criterion fails, a nonempty open interval about $H_0 (f)$ is compatible with the original record.]

#proof[Induct on the realized path. Matching all answers is equivalent to matching all its readings and germs. For two observable laws $g_1,g_2$, Theorem 1 gives
$ H_0 (g_1)-H_0 (g_2)-sum_i c_i (H_i (g_1)-H_i (g_2))
 = -integral_U (g_1-g_2) dif nu_c . $
With exact weights this depends only on point values at $P_0$. Thus the fixed data suffice and matching the original record suffices.

Conversely, use the space $cal(X)=C_c^infinity (O)$ of smooth perturbations supported compactly inside $O$. Let $A psi=(integral psi dif mu_i)_(i=1)^m$ and $q psi=integral psi dif mu_0$. If $q$ vanished on $ker A$, linear factorization through the finite range would give $q=c^top A$. Smooth tests on $O$ separate the restricted finite measures, so $c$ would be exact. Otherwise take $A psi=0$, $q psi!=0$. The laws $f+a psi$ for all sufficiently small real $a$ keep the signs and strict Hessian inequalities by compactness, preserve all required germs and have integrable corrections. The recorded answers are unchanged while $H_0$ changes by $-a q psi$.]

#slot[Why a test of the hidden set suffices.][In the formalization, the coefficients of $nu_c$ are split into positive and negative parts on the panel of nonnegative windows. Equality of the two finite measures on $O$ follows by approximation of compact sets from inside their open neighborhoods with smooth cutoffs. Regularity then gives equality on Borel sets. This step allows atoms and singular measures on curves, including cases without state densities.]

#mini[Observable here means compatible with integrable corrections as in Theorem 2. The open interval consists of alternatives satisfying the same governing equations on the fixed geometry. No convexity of the full set of flows is assumed.]

#sec(6)[An explicit reconstruction formula]

We now convert uniqueness at one record into a fixed linear design. It gives coefficients for requesting the same gauges on any observable law. Let $Y_i$ denote their scalar responses. The other data are the values of $g$ at the distinct inspected points in $P_0$. The number of values is at most the number of germ inspections.

#thm(4)[For any exact $c$ the fixed decoder
$ cal(R)_c (Y,g)=H_0 (u)+sum_i c_i (Y_i-H_i (u))
   - sum_(x in P_0) nu_c ({x}) (g(x)-u(x)) $
returns $H_0 (g)$ when $Y_i=H_i (g)$. The calibration $u$ uses only the coverage and fixed front data of Section 4. No solution for a second flow is required.]

#proof[Both $u-f$ and $g-f$ are integrable on each sensor. Subtract the identities of Theorem 1, applying the same integral formula to the calibration $u$ by Theorem 2. The residual is
$ H_0 (g)-H_0 (u)-sum_i c_i (H_i (g)-H_i (u))
  =- integral_U (g-u) dif nu_c . $
Its part on $O$ vanishes. On $P_0$ it is exactly the negative atomic sum. Each inspected site occurs once even if the protocol visits it several times.]

== Two examples with very different uses for a point probe

Suppose the hidden target measure is $mu+3delta_p$ for a diffuse finite measure $mu$ on $U$ and $p in U$. A single scalar gauge has measure $mu$. Ask for the germ at $p$ and take $c_1=1$. Then
$ H_0 (g)=H_0 (u)+Y_1-H_1 (u)-3(g(p)-u(p)). $
If $H_0 (u)=7$, $H_1 (u)=4$, $Y_1=6$ and $g(p)=u(p)-1/2$, the formula gives $10.5$. Without inspecting $p$, no scalar multiple of the gauge can account for the atom.

If all measures are diffuse, removing any finite set leaves every restricted measure unchanged. Suppose instead that $mu_0=mu_1+mu_2$ on $U$, with $mu_1$ and $mu_2$ nonzero and supported on disjoint Borel sets. A second gauge with measure $mu_2$ completes the span. Any finite sequence of point inspections accompanying the first gauge still misses $mu_2$.

#tbl((1.5fr,1.45fr,1.2fr),
 [On the hidden set],[After probing $p$],[Result],
 [$mu_0=mu_1+3delta_p$],[$nu_1=3delta_p$],[Only $g(p)$ needed beyond $Y_1$],
 [$mu_0=mu_1+mu_2$ diffuse],[Off $p$, $mu_2$ survives],[An independent integral is needed],
)
#caption[Table 2.][In the first row $nu_1$ denotes the residual for scalar coefficient 1 restricted to $U$. The disjoint supports in the second row ensure linear independence.]

#lead[Practical distinction.][A single missed state can receive mass from a whole front when the downstream volume and tagged inlet entropy are constant there. A varying state can spread mass over a curve. Check the pushed measures before replacing a new integral by point probes.]

#mini[These are examples at the level of the response measures. The numerical data illustrate the decoder. The existence of a flow with a specified collection of measures requires a separate realization argument.]


#sec(7)[The cost of correlated measurement errors]

Freeze the $m$ gauges and sites of Section 5. Let $B:RR^n -> RR^m$ be any linear map and $z:RR^n -> RR$ any linear functional. One latent error vector $e$ with $norm(e)_infinity<=epsilon$ gives observations and target
$ Y=H(g)+B e, quad T(g,e)=H_0 (g)+z e, $
where $H(g)$ is the vector of instrument readings. The exact point values are additional data. This is a deterministic uncertainty set. For example, a column of $B$ can represent one common offset on all readings. A shared error may also enter the target.

For any exact $c$, Theorem 4 gives an *identity* for the estimation error,
$ cal(R)_c (Y,g)-T(g,e)=(c^top B-z)e . $
Hence the worst absolute error over the cube is $epsilon norm(c^top B-z)_1$, attained by choosing signs. The need to reproduce a signal subspace while minimizing sensitivity to noise is familiar in optimal recovery #cite(3,<r3>).

#thm(5)[Assume exact coefficients exist. With $cal(X),A,q$ as in Section 5,
$ r_"min" = min_(c^top A=q) norm(c^top B-z)_1
 = max_(psi in cal(X), xi in RR^n, A psi=B xi, norm(xi)_infinity<=1) (q psi-z xi). $
Both extrema are attained, including when $B$ is singular or the cost is zero.]

#proof[For every feasible pair, $q psi-z xi=(c^top B-z)xi$, proving weak duality. Choose one exact row $c_0$. The maximization is that of the continuous functional $c_0^top B-z$ over the compact set of $xi$ in the unit cube satisfying $B xi in "range" A$. The range is a subspace of $RR^m$ and is closed. The maximum $r$ is attained, nonnegative and finite. Lift the maximizer to any preimage $psi$.

On the kernel of $L(psi,xi)=A psi-B xi$, define $l(psi,xi)=q psi-z xi$. Rescaling and using both signs gives $abs(l)<=r norm(xi)_infinity$. For $xi=0$ the bound holds by exactness. Extend $l$ to a linear functional $l'$ with the same bound by the Hahn–Banach theorem. The functional $q psi-z xi-l'(psi,xi)$ vanishes on $ker L$, so equals $c^top L(psi,xi)$ for some row. Setting $xi=0$ gives exactness. Setting $psi=0$ bounds $norm(c^top B-z)_1$ by $r$, proving equality.]

#slot[How to use the dual.][A candidate decoder and one matching hidden perturbation prove optimality when their costs agree. A finite description of the measure span makes the minimum an ordinary linear program with auxiliary absolute-value bounds. No basis for all smooth material laws is needed.]

== A finite implementation when the measures are supplied

Suppose functions $psi_1,...,psi_l$ have been found whose response vectors $(A psi_j,q psi_j)$ span the joint range. Let $M$ have rows $(A psi_j)^top$ and $d_j=q psi_j$. Solve
$ min_(c,t) sum_(k=1)^n t_k quad "subject to" quad M c=d,
   quad -t<=B^top c-z^top<=t . $
A spanning list always exists since the image lies in $RR^(m+1)$. Constructing and validating such a list from an arbitrary physical flow is an additional task. If all the unresolved measures are supported on finitely many sites, take rows of their masses at the distinct sites. Smooth functions supported in disjoint small neighborhoods separate these rows.

#mini[The formal result is #mono[Price.sharp]. The hidden vector space there can be infinite dimensional. Compactness is needed only on the finite set of noise coordinates.]

#sec(8)[A sharp interval on one adaptive branch]

Run the same adaptive protocol with noisy scalar measurements. The $i$th scalar query consumes the $i$th entry of $B e$, even if the gauge was used earlier. Germ inspections remain exact. The formal protocol appends zeros if another branch requests further entries. We study the record $b$ of the noiseless run at $f$. Equality to $b$ forces exactly the same sequence of queries by induction, so the padding convention never affects this event.

Define the conditional set $cal(T)_epsilon$ of scalar targets $T(g,e)$ among all observable $g$ and allowed errors producing $b$. All the matrices and sites used below belong to this one realized record. Freezing such a branch for lower bounds has a precedent in linear noisy information #cite(4,<r4>). For criteria comparing adaptive and fixed designs see #cite(5,<r5>).

#thm(6)[If exact coefficients exist, there is $delta>0$ such that for $0<=epsilon<delta$,
$ cal(T)_epsilon=[H_0 (f)-epsilon r_"min",H_0 (f)+epsilon r_"min"]. $
Every value in this interval is attained by a compatible material law and a permitted noise vector. If exact coefficients do not exist, $cal(T)_epsilon$ contains a fixed interval of positive length centered at $H_0 (f)$ for every $epsilon>=0$.]

#proof[Matching $b$ fixes all noisy readings and inspected point values to their baseline values. The decoder of Theorem 4 with an optimal row therefore returns $H_0 (f)$. The upper bound in Section 7 gives inclusion for all $epsilon$.

Take an attaining pair $(psi,xi)$ from Theorem 5. For small signed $a$, the function $g=f+a psi$ is observable by the compactness argument of Section 5. It preserves the inspected germs. By Theorem 1 the readings change by $-a A psi$. Choosing $e=a xi$ cancels this exactly. The adaptive record stays equal to $b$ and
$ T(g,e)=H_0 (f)-a(q psi-z xi)=H_0 (f)-a r_"min" . $
Take $a$ throughout $[-epsilon,epsilon]$ inside this neighborhood. If exactness fails, Theorem 3 with zero noise gives the second assertion by taking a smaller closed interval inside the ambiguity interval.]

#lead[Minimax consequence.][For this protocol any adaptive decoder returning $d(b)$ at this record needs absolute error allowance at least $abs(d(b)-H_0 (f))+epsilon r_"min"$ for small noise in the exact case. The fixed design with point values attains $epsilon r_"min"$ uniformly over observable laws. The same lower bound applies to any fixed decoder using those readings and sites.]

== Why the record can force the minimax error

For $epsilon r_"min">0$ consider the two alternatives in the proof with $a=plus.minus epsilon$. The fixed instrument readings, inspected point values and complete adaptive records agree. To lie within a common tolerance $d$ of both target values, a reported number must belong to the intersection
$ [H_0 (f)+epsilon r_"min"-d, H_0 (f)-epsilon r_"min"+d] . $
If $d<epsilon r_"min"$ this is empty. At equality it contains only $H_0 (f)$. A nonlinear rule can use the measurement residual to change its response at other records, but it cannot change this particular conclusion. For $r_"min"=0$ the target is fixed by the noisy record for every noise level by Theorem 4 and the zero residual in Section 7.

#mini[The threshold can depend on the law, protocol and noise model. The proof does not identify the entire interval at arbitrary noisy records or supply a safe numerical value of $delta$. The fixed decoder's upper bound holds for all noise levels.]

#sec(9)[The joint set on a moving volume]

Let $V$ be an open slab $a<t<b$ intersected with finitely many strict graph sides, with compact closure and $V subset.eq A$. Its indicator is a window. Let $Delta$ be final minus initial thermal storage and $Phi_"out"$ the net outward flux through the other walls, using the space-time conormal and interior traces. The first wall owns coincident patches. With $C=Delta+Phi_"out"$, the slab balance and observed sum of the four other heats are
$ C=H_0 (g)+P+W(g), quad P=D+F_v+S_v+L . $
Here $H_0$ denotes the shock contribution of the slab. Let $I$ be a stopped numerical storage increment and set $D_0=I-Delta$. Assume bounds
$ abs(X-D_0)<=r, quad abs(Z)<=s, quad X+Y+Z=D_0 $
for $r,s>=0$. Section 10 justifies these conditions for one class of computations. Define
$ V_9 (Q,u,v)=(Q,D,F_v,S_v,L,D_0+u,v-u,-v,C-P-Q). $

#thm(7)[Take $z=0$ in the noise model. Under exactness and for sufficiently small $epsilon$, let $Q=H_0 (f)$ and $h=epsilon r_"min"$. Conditional on the same record, the set of nine entries permitted by the measurement model and the two-bound error model is precisely
$ {V_9 (Q+d,u,v) : abs(d)<=h, abs(u)<=r, abs(v)<=s}. $
Its center $Y_0=V_9 (Q,0,0)$ minimizes the largest absolute component error, with optimum $max(h,r+s)$. The sum at every point is $I+Phi_"out"$.]

#proof[Theorem 6 gives the entire first interval. Set $u=X-D_0$, $v=-Z$. These substitutions are reversible for every allowed triple. Each coordinate radius about $Y_0$ is attained, giving in order $(h,0,0,0,0,r,r+s,s,h)$. The two symmetric extremes in each coordinate force these radii. The sum follows by cancellation.]

For a row $w$ indexed by the displayed channel names, the least allowance about any proposed scalar $a_0$ is
$ abs(a_0-w dot Y_0)+abs(w_H-w_W) h+abs(w_X-w_Y) r+abs(w_Y-w_Z) s . $
Indeed each free increment can take either sign independently. When exactness fails, the same expression with some $h>0$ independent of $epsilon$ is a lower bound.

== Which combinations require no estimation?

When $h,r,s>0$ the uncertainty of a centered row is zero precisely when $w_H=w_W$ and $w_X=w_Y=w_Z$. If any radius vanishes, drop just its associated equality.

#tbl((1.08fr,1fr,1.55fr),
 [Requested sum],[Least radius],[Reason],
 [$H_0+W$],[$0$],[Fixed by $C-P$],
 [$X+Y$],[$s$],[Equals $D_0+v$],
 [$Y-Z$],[$r+2s$],[Equals $2v-u$],
 [$H_0+Y$],[$h+r+s$],[All independent directions enter],
)
#caption[Table 3.][The weights can include the four other heats arbitrarily. Each has zero uncertainty under this calibration. For any proposed center, the displacement of the center adds to the tabulated radius.]

#mini[The first coordinate uses realizable material laws. The numerical coordinates describe all triples satisfying the supplied constraints. A specific discretization can impose further relations. At every noise level the same widths give valid upper bounds for the fixed decoder centered using the actual noisy readings.]


#sec(10)[What a stopped computation certifies]

Let $q$ be a semidiscrete path, $v$ an exact backward Euler trajectory and $z$ the returned trajectory. Use a common initial state at time $a=t_0<t_1<...<t_n=b$. For the discrete internal energy $cal(I)$ let $I=cal(I)(z_n)-cal(I)(z_0)$. Here $cal(I)$ sums total minus kinetic energy. Agreement with thermal storage requires compatible discrete energy variables, including separate treatment of stored elastic energy. The signed differences are
$ X=cal(I)(q(b))-cal(I)(z_0)-Delta,
 quad Y=cal(I)(v_n)-cal(I)(q(b)),
 quad Z=cal(I)(z_n)-cal(I)(v_n). $
Thus $u=cal(I)(q(b))-cal(I)(z_n)$ and $v$ in Section 9 denotes the scalar $cal(I)(v_n)-cal(I)(z_n)$. The distinction between time, space and iteration effects is important in transient heat transfer #cite(6,<r6>) and unsteady flow #cite(7,<r7>).

== Two propagated bounds

In each cell and constituent, let $m,p,E$ denote mass, momentum and total energy. Shift by the computed terminal velocity $w$ of that block and use coordinates
$ Q=(m,p-m w,E-w dot p+m abs(w)^2/2). $
Write $f$ for the correspondingly transformed conservative right-hand side. On each time slab assume Lipschitz moduli $L_i,T_i$ in state and time and a one-sided growth bound $mu_i$ in Euclidean coordinates. For any two states in the comparison domain at the same time this means
$ (Q-Q') dot (f-f')<=mu_i norm(Q-Q')^2. $
For $h=t_(i+1)-t_i$ write
$ b_i=Q(z_(i+1))-Q(z_i), quad l_i=b_i-h f(t_(i+1),z_(i+1)),
 quad rho_i=L_i norm(b_i)+T_i h+norm(l_i)/h. $
From $a_0=d_0=0$ propagate
$ a_(i+1)=e^(mu_i h) a_i+rho_i integral_0^h e^(mu_i t) dif t,
 quad d_(i+1)=(d_i+norm(l_i))/(1-h mu_i). $
The chord defect is at most $rho_i$. Grönwall gives $a_n$ for the semidiscrete comparison. Taking the inner product of the implicit difference with its terminal difference on each step gives $d_n$, provided $1-h mu_i>0$.

#thm(8)[Assume #mono[CompareFV.Trial] and #mono[FVTube.Checked], including physical states, the chord and growth tests, and domain membership of both exact paths. For $k$ cell-constituent pairs and a common computed terminal mass floor $m_0>max(a_n,d_n)$, use
$ E_0 (l)=sqrt(k) l+l^2/(2(m_0-l)), quad r=E_0 (a_n), quad s=E_0 (d_n). $
These radii satisfy Section 9. With any exact row $c$, all nine estimation errors obey the corresponding support bounds with $h$ there equal to $epsilon norm(c^top B)_1$.]

#proof[The linear sum of shifted energy errors costs $sqrt(k)l$ by Cauchy–Schwarz. At the returned endpoint the shifted momenta vanish. Their quadratic correction at a comparison state costs at most $l^2/(2(m_0-l))$. Apply the result to both trajectories and insert the differences in the balance. The sum of the estimates is exactly $I+Phi_"out"$.]

#mini[The returned path supplies the defect data. The hypotheses still require justified moduli and a common domain. Residual work alone gives $Z$ exactly when the accompanying change of quadrature and kinetic loss vanishes.]

#sec(11)[Two readings with one common error]

Consider a volume whose hidden shock measure is nonzero. Supply the target gauge and twice that gauge. Take no point inspections. For true shock heat $Q$, suppose
$ Y_1=Q+e_1+e_2, quad Y_2=2Q+2e_1-e_2, quad abs(e_j)<=epsilon. $
The first error follows the signal. The second changes sign. The data alone determine $e_2=(2Y_1-Y_2)/3$. For this example, take $z=0$ in Section 7.

#slot[Exactness.][Each exact linear decoder must have $c_1+2c_2=1$, since the residual measure is $(1-c_1-2c_2)mu_0$ on the hidden set. Put $c_2=t$. The sensitivities to the two errors are $1$ and $1-3t$. The minimum cost is 1, uniquely at $c_1=c_2=1/3$. The estimate $(Y_1+Y_2)/3$ eliminates $e_2$.]

#{
  set text(size:9.7pt)
  let at(x,y,t)=place(top+left,dx:x,dy:y,t)
  let seg(x,y,a,b,s)=place(top+left,line(start:(x,y),end:(a,b),stroke:s))
  let X(t)=36pt+650pt*t
  let Y(v)=127pt - 75pt*(v - 1)
  box(width:100%,height:173pt)[
    #at(8pt,0pt,head[Worst error divided by $epsilon$])
    #for v in (1,1.5,2){
      seg(X(0),Y(v),X(.5),Y(v),.65pt+rule)
      at(12pt,Y(v)-6pt,text(fill:grey,str(v)))
    }
    #for (v,t) in ((0,[0]),(1/6,[1/6]),(1/3,[1/3]),(.5,[1/2])){
      seg(X(v),36pt,X(v),133pt,.55pt+rule)
      at(X(v)-5pt,138pt,t)
    }
    #seg(X(0),Y(2),X(.5),Y(1.5),1.5pt+rust)
    #seg(X(0),Y(2),X(1/3),Y(1),1.5pt+teal)
    #seg(X(1/3),Y(1),X(.5),Y(1.5),1.5pt+teal)
    #at(X(1/3)-3pt,Y(1)-3pt,circle(radius:3pt,fill:teal))
    #at(205pt,34pt,text(fill:rust,weight:"bold")[Independent bounds])
    #at(130pt,117pt,text(fill:teal,weight:"bold")[Shared errors])
    #at(370pt,81pt,text(fill:grey)[Second alone])
    #at(34pt,23pt,text(fill:grey)[First alone])
    #at(151pt,158pt,[$t$, coefficient of $Y_2$])
  ]
}
#caption[Figure 3.][The exact cost $1+abs(1-3t)$ and the cost $2 abs(1-2t)+3 abs(t)$ using separate bounds on the readings. The plotted segment contains both minima. The second model gives $3/2$ at $t=1/2$.]

#slot[Lower witness.][Since the hidden measure is nonzero, there is a smooth hidden test with $q psi=1$. Then $A psi=(1,2)=B(1,0)^top$. This attains the dual objective in Section 7. Small changes of $Q$ can be hidden in the first error component by two actual laws. The interval about the nominal record has radius exactly $epsilon$ for sufficiently small noise.]

#lead[Effect on the whole balance.][For example, take the supplied radii $r=epsilon/2$ and $s=epsilon/4$. The joint minimax radius is $epsilon$. Treating the two readings as independently uncertain raises it to $(3epsilon)/2$. If instead $r+s>=(3epsilon)/2$, both models give $r+s$. Improving this measurement alone then leaves the largest error bar unchanged.]

#slot[A numerical check.][Take $Q=8$, $epsilon=0.03$ and $(e_1,e_2)=(0.03,-0.03)$. The readings are $8.00$ and $16.09$. The decoder recovers $8.03$, at the error bound. Using the second gauge alone gives $8.045$. The first happens to give the exact value in this trial. Its worst error is twice that of the joint decoder, reached when both errors have the same sign and magnitude $epsilon$.]

For $r=0.015$ and $s=0.0075$, the combined allowance for time stepping and iteration in the sum $Y+Z$ is $0.015$. Each alone can have error $0.0225$ or $0.0075$ respectively. Adding their separate allowances would double the bound on their sum.

#mini[The two radii in this example are inputs. The figure compares observation models conditional on a nonzero hidden measure. It does not infer stability constants for a specific solver.]


#sec(12)[Prescribing the incident curl]

The preceding recovery results assume the flow data. Errors in integrating an exact flow are a separate obstacle. We now give a curved benchmark for testing that integration. We prescribe axial shear across a plane shock. Ribner studied the passage of weak incident shear waves #cite(8,<r8>). Here the incoming velocity is parallel to a fixed normal, with finite transverse variation and no front corrugation.

Let $M>=0$ be the laboratory Mach number at $y=-1/2$, $N>1$ the incident normal Mach number relative to the front and $omega in RR$ the central incident curl along $z$. Choose $0<eta<1$. Reset notation and set
$ s=omega/N, quad K=(1+s^2)/(2eta), quad x=y+1/2, quad D(x)=1+K^2 x^2, quad a(y)=1-s x/D(x). $
With $gamma>1$, the upstream gas has density $1/a^2$, pressure $p_0=1/gamma$ and axial speed $D_f+N a$, where $D_f=M-N$. Across the front $X=D_f t$, the density multiplies by $m_g$, the speed relative to the front divides by $m_g$, and the pressure rises by $d$, where
$ m_g=((gamma+1)N^2)/(2+(gamma-1)N^2), quad d=(2(N^2-1))/(gamma+1). $

#thm(9)[The gas sound speed upstream has exact range $[1-A,1+A]$ on the real line with $A=abs(s)/(2K)<=eta/2$. The upstream and downstream curls are $omega C(K x)$ and $omega C(K x)/m_g$, where $C(v)=(1-v^2)/(1+v^2)^2$ has range $[-1/8,1]$. The matched chamber below satisfies all the weak rows and has five strictly positive heat integrals.]

#proof[Use $2abs(K x)<=D(x)$ and $2abs(s)<=1+s^2$. Equality in the first is attained at both signs of $1/K$ for $x$. Differentiate the speed and use $C(v)+1/8=(v^2-3)^2/(8(1+v^2)^2)$. After canceling the common mass flux $N/a$, the energy jump in the shock frame is proportional to $a^2$ with zero coefficient. The normal momentum jump reduces to $d=N^2(1-1/m_g)$. For the final assertion use the following matching.]

== A matched three-phase chamber

Take $R>0$, $0<t<T<=nu/k$, $abs(X-D_f T/2)<1$, $abs(z)<R/2$ and $-2-R<y<2$. The gas occupies $h(z)<y<0$ for $h(z)=-1-sqrt(R^2-z^2)$. Below the arc copy the gas fields with $p mapsto p-sigma/R$, $e mapsto e+sigma/(rho R)$ for tension $sigma>0$ per stream. The flux of total energy is unchanged. The pressure jump balances the surface traction. If positive physical pressure is required, impose $sigma/R<p_0$.

Above $y=0$ add two matched layers, as detailed in Section 13. The front lies on the midplane of the chamber at $t=T/2$. The prescriptions are local. In particular, taking $M=0$, $N=2$ and $gamma=2$ gives a shock moving at $-2$. At the center station the incoming gas is stationary, the downstream axial velocity is $-1$ and the curl is halved.

#slot[A stress test for spatial resolution.][At fixed $eta$ and $N$, let $abs(omega)$ increase. The maximum deviation of $a$ from unity is $eta abs(s)/(1+s^2)$, which tends to zero. The distance from the station to the first curl zero is $1/K=2eta/(1+s^2)$. Thus the velocity approaches a uniform profile while its transverse derivative at the station diverges in magnitude. A small error in speed alone need supply no useful bound on curl.]

#mini[The profile describes a steady shear in the plane of the incoming section. It does not model general vortex scattering or a moving arc of unknown shape.]

#sec(13)[Closing the solid and liquid layers]

We finish the chamber construction explicitly. Above the gas two interpenetrating streams $i in {-1,1}$ occupy a liquid in $0<y<1$ and a solid in $1<y<2$. Use $b=0,1$ respectively. Choose common material parameters $g>1$, $pi_0>=0$, $q_0 in RR$, $c_v>0$ and upstream density $rho_0>0$. On either side of the shock set
$ P=p+pi_0, quad e=(P/(g-1)+pi_0)/rho+q_0, quad Theta=P/((g-1)rho c_v). $
Set $U=g(p_0+pi_0)+(g+1)d/2$, $Z=sqrt(rho_0 U)$ and $r=U/(U-d)$. Use $p_1=p_0+d$, $rho_1=r rho_0$, $J_0=1$, $J_1=1/r$, with axial velocities
$ u_0=D_f+Z/rho_0, quad u_1=u_0-d/Z. $
Thus the axial and $y$ normal stresses agree with the gas on each side.

== Motion and heat flux

Choose $alpha,nu,k,V,A_0>0$ and $0<xi<1$. Write $A_t=A_0 exp(-t)$, $G=alpha t y$, $lambda_b=nu-b k t$ and $h_i=4-y+i$. In state $j=0,1$ use
$ u=(u_j,0,alpha(y^2/2+nu t)+b V+i A_t), quad F=mat(J_j,0,0;0,1,0;0,G,1). $
Take $mu=rho lambda_b$, zero bulk viscosity, $theta_i=h_i Theta$, advected heat capacity $c_v/h_i$ and heat flux $j_(q,i)=(0,rho Q_i,0)$ with
$ Q_i=lambda_b alpha^2 y^3/3+(1-i xi) A_t^2 y+nu alpha b V+b k t alpha^2/3. $
Since $partial_y theta_i=-Theta$, the conductivity $rho Q_i/Theta$ is positive. The two off-diagonal coefficients for drag and thermal exchange are $rho/2$ and $rho xi A_t^2/(2Theta)$. In each stream below $y=0$ use the inviscid fields of Section 12 with zero heat flux and no exchange.

#slot[Mechanical check.][For an arbitrary matrix $F$ let $B=F^top F$, $j=det F$, $l=B_(y z)$. Use the stored energy
$ b k/2 (l^2+norm(B-mat(j^2,0,0;0,1+l^2,l;0,l,1))^2). $
On the displayed deformation the squared mismatch and its derivative vanish. Elastic traction $rho b k G$ adds to viscous traction $rho lambda_b alpha y$, giving $rho nu alpha y$. Its derivative and the opposite drag forces give the two accelerations. Normal compression obeys the axial mass, momentum and energy jumps, with unchanged tangential speeds.]

#slot[Heat check.][The derivative $partial_y Q_i=lambda_b alpha^2 y^2+(1-i xi)A_t^2$ accounts for viscous heating, drag and heat exchange per unit mass. At $y=0$ shear traction and heat flux vanish. At $y=1$ the heat flux jump $rho nu alpha V$ equals the slip dissipation. The temperatures match there, so each stream has nonnegative contact entropy production. Strict compression, nonzero drift, positive viscosities and slip give positive integrals of all five heats.]

#mini[Theorem 9 specializes the matched construction of WP 29 to the analytic profile of Section 12. The remaining quadrature results use only the two regions below $y=0$.]

#sec(14)[Integrals on a circular section]

In the strip $abs(z)<=R/2$, $-2-R<=y<=0$, integrate $1,a,1/a$ against $dif y dif z$. The total area is $A_T=R(2+R)$. Denote the two profile integrals by $W_T$ and $J_T$. Also compute lower liquid area $A_l$ and the separate integrals $W_l,W_g$ of $a$ in the liquid and gas. For example, the incident mass flux per stream across this strip in the shock frame is $N J_T$.

#{
  set text(size:9.65pt)
  let at(x,y,t)=place(top+left,dx:x,dy:y,t)
  let seg(x,y,a,b,s)=place(top+left,line(start:(x,y),end:(a,b),stroke:s))
  let X(v)=36pt+139pt*(v + .5)
  let Y(v)=24pt - 33pt*v
  let h(v)=-1 - 1.4*calc.sqrt(1-v*v)
  let arc=range(81).map(i=>{let v=i / 80 - .5; (X(v),Y(h(v)))})
  let x(v)=328pt + 25pt*v
  let y(c)=111pt - 80pt*c
  let C(v)=(1-v*v)/calc.pow(1+v*v,2)
  box(width:100%,height:156pt)[
    #at(36pt,0pt,head[Section with $R=7/5$])
    #at(227pt,0pt,head[Normalized curl $C(v)$])
    #polygon(fill:tint,..arc,(175pt,Y(-3.4)),(36pt,Y(-3.4)))
    #at(36pt,24pt,rect(width:139pt,height:112.2pt,stroke:.8pt+rule))
    #seg(36pt,Y(-.5),175pt,Y(-.5),(paint:rust,thickness:.9pt,dash:"dashed"))
    #for (j,p) in arc.enumerate().slice(1){place(top+left,line(start:arc.at(j - 1),end:p,stroke:1.3pt+teal))}
    #at(5pt,18pt,[$y=0$])
    #at(1pt,129pt,[$-3.4$])
    #at(91pt,58pt,[Gas])
    #at(89pt,114pt,[Liquid])
    #at(23pt,141pt,[$-R/2$])
    #at(163pt,141pt,[$R/2$])
    #at(101pt,141pt,[$z$])
    #for v in (-4,-2,0,2,4){
      seg(x(v),25pt,x(v),130pt,.5pt+rule)
      at(x(v) - 5pt,137pt,str(v))
    }
    #seg(x(-4),y(0),x(4),y(0),.7pt+grey)
    #seg(x(-4),y(-.125),x(4),y(-.125),(paint:rust,thickness:.7pt,dash:"dashed"))
    #for i in range(160){
      let v=i/20 - 4
      let w=v+.05
      seg(x(v),y(C(v)),x(w),y(C(w)),1.3pt+teal)
    }
    #at(338pt,22pt,[Peak 1])
    #at(358pt,72pt,text(fill:rust)[Minimum $-1/8$])
    #for j in (-1,1){
      at(x(j*calc.sqrt(3))-2.5pt,y(-.125)-2.5pt,circle(radius:2.5pt,fill:rust))
    }
    #at(436pt,137pt,[$v$])
  ]
}
#caption[Figure 4.][The dashed line in the gas marks $y=-1/2$. The horizontal and vertical scales differ. At right the curl factor vanishes at $v=plus.minus 1$ and reaches its reverse peak at $v=plus.minus sqrt(3)$. The displayed range of $v=K(y+1/2)$ is independent of the section at left.]

== Two exact primitives

Put $x_l=-R-3/2$, $x_r=1/2$, $P(x)=D(x)-s x$ and
$ c=s/(2K^2), quad d_0=sqrt(4K^2-s^2), quad zeta(x)=(2K^2 x-s)/d_0 . $
Since $d_0>0$, $P$ is positive. Integration in $y$ gives
$ W_T=R [x-c log D(x)]_(x_l)^(x_r), quad
 J_T=R [x+c(log P(x)+(2s)/d_0 arctan zeta(x))]_(x_l)^(x_r). $
Indeed the derivative of the parenthesis in $J_T$ is $2K^2 x/P(x)$ by completing the square. When $s=0$ both full readings equal $A_T$.

== Two normalized means

Define $cal(M)(g)=integral_(-1/2)^(1/2) g(u^2) dif u$, $B=1+K^2(R+1/2)^2$ and
$ alpha=(K^2 R^2)/B, quad beta=(K^2 R)/B, quad H(v)=1-sqrt(1-v), quad
 L(v)=-log(1-alpha v-beta H(v)). $
Both coefficients are positive with sum below 1. Substitution gives $D(h(R u)+1/2)=B exp(-L(u^2))$. Integrate the direct primitive to the arc, then use $z=R u$ to obtain
$ A_l=R(1+R cal(M)(H)), quad W_l=A_l+R c(log D(x_l)-log B+cal(M)(L)), quad W_g=W_T-W_l . $

#slot[What a calorimeter sees.][In the gas $e=p/((gamma-1)rho)$. Multiplying by the mass flux gives the integrated change of thermal flux per stream at the front as
$ N/(gamma-1) ((p_0+d)/m_g-p_0) W_g . $
In the lower liquid the corresponding formula uses $W_l$ and adds $N (sigma/R)(1/m_g-1) W_l$ from the pressure offset. These are sums of shock heat and work. Measuring a thermal flux jump alone still leaves their allocation to the caloric law.]

#mini[Assigning the graph to the lower liquid leaves the integrals unchanged.]


#sec(15)[How many terms suffice?]

Rigorous integration by enclosure has been formalized for general definite integrals #cite(9,<r9>). The special geometry here permits a common truncation depth for all positive radii and every admissible profile. We first exclude rounding.

#thm(10)[For an integer $b>=30$, take $n=floor(b/2)$ terms for each mean and $m=floor(b/4)+2$ terms for each reduced arctangent below. Substitution in Section 14 gives relative error at most $2^(-b)$ for each of $A_l,W_l,W_g,J_T$.]

== The two power series

#proof[With powers starting at 1, write $H=sum_j h_j v^j$, $L=sum_j l_j v^j$ and let $p_j$ be the coefficient of $alpha v + beta H$. Use
$ h_1=1/2, quad h_(j+1)=h_j (2j-1)/(2j+2), quad p_j=alpha bold(1)_(j=1)+beta h_j, $
$ j l_j=j p_j+sum_(i=1)^(j-1) i l_i p_(j-i). $
The first recurrence gives $sum_(j=1)^n h_j=1-2(n+1) h_(n+1)$. All partial sums of $p_j$ are bounded by 1. Induction gives $0<=l_j<=sum_(i=1)^j p_i<=1$. Thus the series and their derivatives converge for $abs(v)<1/2$. With $p=alpha v+beta H$, the recurrences give $2(1-v) H'=1-H$ and $(1-p)L'=p'$. The zero initial values identify the two functions.

The integrated weight of $v^j$ is $1/((2j+1)4^j)$. On $0<=v<=1/4$, each pointwise tail lies between 0 and $4v^(n+1)/3$ by comparison with a geometric sum. Hence each omitted mean lies in
$ [0,E_n], quad E_n=1/(3(2n+3)4^n). $
The first term and the bound at $n=0$ give $1/24<=cal(M)(H)<=1/9$. As $a>1/2$, each of $A_l,W_l,W_g$ exceeds $R(R+1)/48$. Also $K>1/2$ and $abs(s)/K<1$, so $abs(c)<1$. Their absolute errors are at most $R(R+1)E_n$. For both parities of $b$, $2^b E_n<=2/(3(2n+3))<=1/48$.

#head[Reciprocal integral.] Apply $t mapsto t/(1+sqrt(1+t^2))$ three times to an arctangent argument $t$, obtaining $w$. The half-angle identity gives $arctan t=8 arctan w$ with $abs(w)<1/5$. To see the bound, each step maps an argument of magnitude $x$ to $r<1$ with $x(1-r^2)=2r$. The next two bounds follow by monotonicity, first $5/12$ and then $1/5$. Integrating the finite geometric expansion of $1/(1+w^2)$ gives
$ abs(arctan t-8 sum_(j=0)^(m-1) (-1)^j w^(2j+1)/(2j+1)) <= F_m, quad
 F_m=8/(5^(2m+1)(2m+1)). $
Since $d_0^2>1+s^2+s^4$, $abs(2c s/d_0)<1$. Thus the error in $J_T$ is at most $2R F_m$. Also $a<2$ gives $J_T>=R$. Finally $b<=4m-5$ implies $2^(b+1) F_m<=1$ by $16^m<=25^m$.]

#slot[An elementary check.][The first two root terms integrate to $1/24+1/640=83/1920$. The actual mean, from integrating a circular segment, is $1-sqrt(3)/4-pi/6$, about $0.043389$. It lies in $[83/1920,83/1920+1/336]$ as predicted. At 80 bits the same rule uses 40 terms for each mean and 22 terms per arctangent.]

#mini[The term count is uniform. The arithmetic cost can still depend on the size of the inputs. Logarithms and square roots in the outer formulas have been treated as exact here.]


#sec(16)[Rounding the logarithmic recurrence]

Even for rational data, denominator growth can make the triangular recurrence expensive. We now allow directed integer arithmetic in its inner sum. At scale $S>0$ take lower approximations $t,w>=0$ to $alpha,beta$ and let $r$ mean floor. For upper approximations use ceiling throughout. Set
$ P_j=r(S(t bold(1)_(j=1)+w h_j)), quad
 D_j=j P_j+r(1/S sum_(i=1)^(j-1) D_i P_(j-i)), $
$ d_j=j(2j+1)4^j, quad hat(L)_n=1/S sum_(j=1)^n r(D_j/d_j). $
The final lower estimate is $hat(L)_n$ for the lower run. For the upper run add $E_n$. Nonnegative products and sums preserve both orders by induction. This proves inclusion of $cal(M)(L)$ for any positive integer scale.

#thm(11)[Let $chi=abs(t-alpha)+abs(w-beta)$ and $delta=1+S chi<=S/2$. Each resulting endpoint differs from $cal(M)(L)$ by at most
$ E_n+(n+2)/S+2chi . $
For $80<=b<=1024$, set $S=2^(b+20)$ and $n=floor(b/2)$. For point inputs, project $K^2$ outwards to the grid of step $1/S$ as below. Either resulting endpoint for each mean, inserted into the *exact outer expressions* for $W_l,W_g$, yields relative error at most $2^(-b)$.]

#proof[We have $abs(P_j-S p_j)<=delta$, hence $abs(P_j/S)<=3/2$. Let $g_j=2 dot 3^j$. If $abs(D_i-S i l_i)<=g_i delta$ for $1<=i<j$, the error of each scaled product $D_i P_(j-i)/S$ relative to $S i l_i p_(j-i)$ is at most $((3/2) g_i+i)delta$. The term $j P_j$ costs $j delta$ and rounding the sum costs at most 1. Thus the induction closes by
$ j+1+sum_(i=1)^(j-1) ((3/2) g_i+i)<=g_j, quad
 g_j/d_j<=2(3/4)^(j-1)-2(3/4)^j. $
Summing the divided errors costs at most $2delta$. The $n$ final divisions cost at most $n$ more. Divide by $S$ and use the truncation bound for the first assertion.

For the projection put $k=K^2$, $A=(R+1/2)^2$ and $x=R^2$ or $R$. The two parameters are $k x/(1+k A)$. For the lower bound take $u,v$ the lower and upper projections of $k$, reversing them for the upper bound. Both differ from $k$ by at most $1/S$, with $v>=1/8$ since $k>1/4$. Then
$ (u x)/(1+v A)-(k x)/(1+k A)=x/(1+v A) (u-k+(k-v)(k A)/(1+k A)). $
The right side has magnitude at most $16/S$ since $0<=x<=A$. Thus $chi<=32/S<=1/(480 dot 2^b)$. Both $E_n$ and $(n+2)/S$ are at most $1/(120 dot 2^b)$ in this range. This gives $1/(48 dot 2^b)$ per mean, including the root mean computed with exact rational moments and a tail. Apply the margins of Theorem 10.]

#slot[Implementation cost.][Store each earlier $P_i,D_i$ once. Each endpoint then requires $n(n-1)/2$ integer products in the convolution and $2n$ slots for the two arrays. At $b=1024$, the two directed passes use $261632$ convolution products in total. This counts integer operations only. It excludes the rational root moments, endpoint functions and the cost of each large product.]

#mini[The integrated errors stay bounded because $4^j$ in the denominator dominates $3^j$ in the intermediate error. The proof assumes exact integers of unbounded size.]


#sec(17)[What the intervals certify]

Suppose $R,N,omega,eta$ are supplied in intervals. Every permitted choice of these four quantities fixes a single profile and geometry. A request evaluates the same formulas on intervals, using the scale of Section 16. For comparison, Martin-Dorel and Melquiond #cite(10,<r10>) obtain rigorous bounds for univariate expressions using verified elementary operations and approximation in Coq.

#slot[Arithmetic contract.][An outward operation contains the full supplied range. For a nonnegative lower input endpoint its lower output stays nonnegative. For a lower endpoint at least 1 its lower output is strictly positive. Square root returns a nonnegative lower endpoint and encloses each square root on nonnegative inputs. Logarithm encloses each logarithm on positive inputs. The formal model allows widening and supplies one implementation with exact real endpoints.]

#tbl((1fr,2.45fr),
 [Required check],[Reason],
 [Positive lower bounds],[Divide by $N,2eta,2K,2K^2,B$ and take logs of $B,D(x_l),D(x_r)$],
 [Nonnegative lower bounds for $alpha,beta$],[The directed recurrence for $L$ needs nonnegative products],
 [Additional checks unless the slope interval is $[0,0]$],[The radicand $4K^2-s^2$ has nonnegative lower bound. Its square root and both $P(x_l),P(x_r)$ have positive lower bounds.],
)
#caption[Table 4.][Arithmetic tests in #mono[Evaluates]. Admissibility of each physical selection also requires the parameter conditions of Section 12. A failed test can indicate an excessively wide enclosure.]

#thm(12)[Under this contract and the tests in Table 4, for every admissible selection the nine output intervals simultaneously enclose the corresponding values of
$ s, quad K, quad 1-A, quad A_T, quad A_l, quad W_T, quad W_l, quad W_g, quad J_T . $
For exact point inputs and exact real endpoint operations, the tests hold at every nonnegative integer precision $b$, retaining the prescribed grid projections and finite series.]

#proof[Apply endpoint inclusion to the elementary operations and Section 16 to the means. If the slope interval is exactly zero use $J_T=A_T$. Otherwise project each $zeta$ and each of the three half-angle results outwards. In the reduced arctangent series, start a power interval at the reduced argument. Add the current power divided by $2j+1$ at step $j$ starting from 0. Multiply the power by the negative squared argument and project to the grid. After $m$ steps the next power interval contains $(-1)^m w^(2m+1)$. Its largest absolute endpoint divided by $2m+1$ bounds the remainder even across zero. Widen by this amount before multiplying by 8.

For point data, downward projection reduces $4K^2-s^2>1$ by at most $4/S<1$. Hence even the rounded quadratic has positive minimum. The remaining sign tests follow by positivity.]

#lead[Acceptance rule.][Each enclosed value in $[l,u]$ differs from the exact midpoint by at most $(u-l)/2$. To claim $b$ bits of relative accuracy for a positive output, it suffices to check $l>0$ and $(u-l)2^b<=2l$. Theorem 12 alone does not guarantee this width.]

#mini[The nine outputs concern the cross section. They are distinct from the five heat integrals, three numerical errors and reversible work of Section 9.]


#sec(18)[Direct quadrature as an independent check]

We tested #mono[solvers/arc_profile.py] in the accompanying #mono[kasumi-cae] package with Python 3.12.14. Use $R=7/5$, $N=3$, $eta=3/7$ and $omega in {-2,0,2}$. For the nonzero curls $s=plus.minus 2/3$ and $K=91/54$. The symmetry $a(y,s)+a(y,-s)=2$ predicts, for instance, that the two values of $W_l$ add to $2 A_l$. There is no such cancellation for $J_T$.

#tbl((1.19fr,1fr,1fr,1fr),
 [Integral],[$omega=-2$],[$omega=0$],[$omega=2$],
 [$A_l$],[1.4850415041],[1.4850415041],[1.4850415041],
 [$W_l$],[1.3448098800],[1.4850415041],[1.6252731282],
 [$W_g$],[2.9751660004],[3.2749584959],[3.5747509914],
 [$W_T$],[4.3199758803],[4.7600000000],[5.2000241197],
 [$J_T$],[5.3020355162],[4.7600000000],[4.4021786199],
)
#caption[Table 5.][Independent integrals rounded to ten decimal places. Here $A_T=119/25$. The corresponding midpoints at the tested precisions agree to the displayed digits.]

#slot[Method.][With 405 decimal digits, integrate the rational profile itself by Gauss–Legendre quadrature. For the lower liquid, integrate vertically to the arc at each $z$ node in $[0,R/2]$ and double by symmetry. For each full reading split the vertical range into 24 equal panels and multiply by $R$. Use subtraction for $W_g$. At orders 208 and 256 the largest absolute discrepancy over these 15 values was below $5 times 10^(-323)$. Agreement between quadratures is an empirical diagnostic.]

#slot[Interval comparison.][For six bit settings the five integral outputs at the three curls give 90 comparisons. Both quadratures fell inside all 78 intervals of positive width. The remaining 12 results are singleton intervals for $W_T$ and $J_T$ at zero curl. We checked these against $119/25$ exactly. The width test of Section 17 passed for all 90 results.]

#tbl((1fr,1fr,1.03fr,1.05fr),
 [$b$],[Mean terms],[Angle terms],[Maximum ratio],
 [80],[40],[22],[0.003181],
 [128],[64],[34],[0.002018],
 [192],[96],[50],[0.001360],
 [256],[128],[66],[0.001030],
 [512],[256],[130],[0.000532],
 [1024],[512],[258],[0.000291],
)
#caption[Table 6.][The largest value of $2^(b-1)(u-l)/l$ for each precision, rounded to six decimal places, always came from $W_l$ at $omega=-2$. A value at most 1 passes.]

#lead[Uncertain input.][Replace the point $omega=2$ by $[1.999,2.001]$. At 80 and 1024 bits the interval for $W_T$ has endpoints about 5.199395 and 5.200654. Its relative half-width using the lower endpoint stays near $1.21 times 10^(-4)$. Neither request meets the corresponding bit target. Raising arithmetic precision leaves the input range unchanged.]

#mini[The implementation uses exact rational inputs and directed enclosures. Its resource limits and its reliance on Decimal for some logarithms require separate validation. The experiments supply no new assumptions to Lean.]


#sec(19)[Where to inspect the proofs]

The two import roots in #mono[research/proofs/formal/] are #box[#mono[ImpactPopulationOptimum]] and #box[#mono[ImpactArcProfile]]. Their conclusions address distinct verification tasks. The first gives a joint minimax law for an arbitrary experiment satisfying Section 2. The second links the chamber solution to its section intervals. It does not assert exact observability for an arbitrary instrument design.

#tbl((.56fr,1.46fr,1.72fr),
 [Theorem],[Module suffix],[Selected declarations],
 [1],[PopulationFlow, PopulationAllocation],[#mono[flow, balance]],
 [2],[PopulationIntegrable, PopulationObserved],[#mono[charged_iff, determined]],
 [3],[PopulationCriterion, PopulationFreeze],[#mono[identifiable, equivalence]],
 [4],[PopulationDecoder],[#mono[eq_decode, reference_free]],
 [5],[PriceOptimal],[#mono[sharp]],
 [6],[PopulationOptimal, PopulationMinimax],[#mono[optimum, minimax, persistent_floor]],
 [7],[PopulationOptimum],[#mono[joint_minimax, ambiguity_floor]],
 [8],[PopulationHistory],[#mono[from_history]],
 [9],[ArcProfilePhysics],[#mono[calibrated, full_ledger]],
 [10],[ArcProfileRelative],[#mono[relative_accuracy]],
 [11],[ArcProfileGridError, ArcProfilePointAccuracy],[#mono[parametric_gap, projected_accuracy]],
 [12],[ArcProfileEnclosure, ArcProfile],[#mono[section_enclosure, midpoint_relative, calibrated_section]],
)
#caption[Table 7.][Prepend #mono[Impact] to each suffix. The companion #mono[records/recovery/claims.tsv] maps sections and theorems to 606 declarations in 127 modules, including intermediate lemmas and shared foundations. The examples and computations illustrate the formal statements.]

#slot[Reproduction.][From #mono[research/] use Git, Python 3.10 or newer, Lake and Lean 4.19.0. Set #mono[MATHLIB_PROJECT] to a compatible project to omit the first line. The last line uses the Python package #mono[typst==0.15.2].]

#block(fill:tint,inset:8pt,width:100%)[
  #mono[(cd proofs && lake update && lake exe cache get) #linebreak()
   python3 -B verify.py recovery #raw("--list") #linebreak()
   python3 -B verify.py recovery #linebreak()
   python3 -B check_records.py #linebreak()
   python3 -B typeset.py recovery]
]

#slot[Audit evidence.][The recorded run covered 562 local modules with 4,052 named source checks. It reused 357 compiled modules before a full kernel replay. The audit and replay agreed on 6,873 theorem declarations including generated auxiliaries. The allowed axioms were #mono[propext], #mono[Classical.choice] and #mono[Quot.sound]. The file #mono[records/recovery/audit.txt] stores the source fingerprint and exact mathlib revision. The record checker compares names and fingerprints. The verification command replays the proofs.]

#mini[For the numerical experiment see #mono[records/recovery/README.md]. From #mono[kasumi-cae/] run #mono[python3.12 -B -W error -m unittest tests.test_arc_core] for the separate regression tests.]

#sec(20)[Interpretation and references]

#slot[What the results add.][The thermal convention fixes a comparison state at each marked shock. Its distribution over a sensor gives the right measurement space for recovery. The vertical bound in Theorem 2 permits a common intercept even when the individual energy integrals need not exist. The sharp pair in Theorem 5 can be promoted to actual neighboring laws because the material inequalities are strict. This step explains the small-noise restriction and the exact attainability in Theorem 6.]

#slot[Relation to prior work.][Backus and Gilbert use linear combinations of averaging kernels. Here the measures can be singular and the material constraints restrict feasible changes. A branch argument from linear recovery still applies after localizing smooth variations. For the numerical part, Flynt and Mavriplis split error contributions using linearization. Our endpoint differences telescope exactly. This leaves a substantial separate obligation to justify the trajectory bounds.]

#slot[Practical use.][If a missing signal is spread over a curve, point inspections remove only its atoms. Choose additional gauges whose state measures reproduce the target. After checking the measure identity, compare the effective measurement radius with the two trajectory bounds. The appropriate priority can change with the linear combination being reported. Failure of the section midpoint test concerns integration or input uncertainty even with a completely prescribed law.]

#slot[Scope.][This analysis assumes the required solution, state coverage, geometry and four fixed heat channels. It gives no general algorithm for finding the measure span from raw sensor samples. The benchmark has finite deformation and a curved surface but a prescribed shock and prescribed interface. General three-dimensional free evolution, contact or fracture, arbitrary vortex scattering, solver convergence and error bounds on full fields remain open here. The comparison with prior work is selective. We make no priority claim.]

== References
#tight[
#set text(size:10.1pt)
#set par(leading:5.1pt)
#ref(1)[D. Ryu, H. Kang, E. Hallman and T. W. Jones (2003). #link("https://arxiv.org/pdf/astro-ph/0305164#page=9")[Cosmological shock waves and their role in the large scale structure of the universe]. arXiv astro-ph/0305164, equation 3.] <r1>
#ref(2)[G. Backus and F. Gilbert (1968). #link("https://doi.org/10.1111/j.1365-246X.1968.tb00216.x")[The resolving power of gross Earth data]. Geophysical Journal of the Royal Astronomical Society 16, 169–205, Section 3.] <r2>
#ref(3)[M. Ettehad and S. Foucart (2020). #link("https://arxiv.org/pdf/2004.00192v1#page=10")[Instances of computational optimal recovery: Dealing with observation errors]. arXiv 2004.00192, version 1, Theorem 4.] <r3>
#ref(4)[L. Plaskota and P. Siedlecki (2023). #link("https://arxiv.org/pdf/2303.16328v1#page=5")[Worst case tractability of linear problems in the presence of noise: Linear information]. arXiv 2303.16328, version 1, Section 3.] <r4>
#ref(5)[K. Yu. Osipenko (2019). #link("https://doi.org/10.1016/j.jco.2018.12.001")[Generalized adaptive versus nonadaptive recovery from noisy information]. Journal of Complexity 53, 162–172.] <r5>
#ref(6)[D. Estep, S. Tavener and T. Wildey (2009). #link("https://www.math.colostate.edu/~tavener/manuscripts/wildey/EstepTavenerWildey-2009.pdf#page=4")[A posteriori error analysis for a transient conjugate heat transfer problem]. Finite Elements in Analysis and Design 45, 263–271, Theorem 4.1.] <r6>
#ref(7)[B. T. Flynt and D. J. Mavriplis (2014). #link("https://scientific-sims.com/HOME/assets/papers/Flynt_Paper_2014.pdf#page=6")[Optimal error control using discrete adjoint error estimates in unsteady flow problems]. Page 6, equations 30–31.] <r7>
#ref(8)[H. S. Ribner (1954). #link("https://ntrs.nasa.gov/citations/19930092192")[Convection of a pattern of vorticity through a shock wave]. NACA TR 1164.] <r8>
#ref(9)[A. Mahboubi, G. Melquiond and T. Sibut-Pinote (2016). #link("https://guillaume.melquiond.fr/doc/16-itp-article.pdf")[Formally verified approximations of definite integrals]. Interactive Theorem Proving, LNCS 9807.] <r9>
#ref(10)[#h(3pt)É. Martin-Dorel and G. Melquiond (2016). #link("https://doi.org/10.1007/s10817-015-9350-4")[Proving tight bounds on univariate expressions with elementary functions in Coq]. Journal of Automated Reasoning 57, 187–217.] <r10>
]
#mini[Preprint for review. AI assistance was used in mathematical development, implementation and writing.]
