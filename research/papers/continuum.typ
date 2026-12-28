#import "style.typ": *
#show: paper.with(
  id:"WP 21",
  title:"Hidden drag heat in three-phase flow",
  short:"Heat recovery across a moving shock",
  date:"29 December 2026",
)
#set par(leading:6.55pt,spacing:9pt)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:5pt),..body))
#label[Abstract] \
We construct two families of exact solutions of fifteen coupled balance laws in three space dimensions. A continuous resistance law allows a phase slip to depart from a common history at an arbitrary time. Entropy production stays strictly positive. In one family all velocity gradients and the mixture conserved densities agree, yet the cumulative frictional heat at $t=ln 2$ ranges from $1.50$ to $1.68$. In the other, a moving gas shock amplifies a component of vorticity. Even the gas state and the three separate total energies fail to identify frictional heating. We compute the exact improvement afforded by one noisy velocity measurement and transfer the estimate to a signed spatial error in a five-term energy comparison. Lean checks the differential and integral identities, the examples and the optimal bounds.

= 1#h(.65em)The observation problem

A numerical experiment reports a rise in internal energy. How much arose from the physical resistance between phases? Suppose we know the full initial state and all constitutive functions and parameters. Their realized pointwise values after initialization are unobserved. We give a case in which subsequent histories of many field variables still leave several answers. The ambiguity has a measurable size even before any discretization.

#lead[Main result.][For every laboratory Mach number $M >= 0$ at a specified initial gas trace, and independently every incident normal Mach number $N>1$ relative to the front, the construction gives distinct weak solutions for the same initial data and constitutive laws on a common positive time interval. They have the same shock and gas vorticity, the same individual total energies, densities and mixture momentum, and different cumulative frictional heat at every positive time in that interval.]

#tbl((.85fr,1.7fr,1.15fr),
  [*Construction*],[*Information shared after initialization*],[*Optimal absolute error*],
  [Oblique shear],[Phase densities, total mixture momentum and energy, all velocity gradients],[$0.09$ at $t=ln 2$],
  [Moving shock],[Full gas state, phase densities and energies, total mixture momentum],[$(H^2-L^2)/2$ at $t$],
  [Add one reading],[Same history and half the tangential slip to within $epsilon$],[$(H^2-C^2)/2$ at $t$],
)
#caption[Table 1.][The target is cumulative drag heating per unit volume. $L,H$ are the smallest and largest possible half slips, and $C=max(L,H-2 epsilon)$. Each optimum is over its stated solution family. The two families use different resistance laws.]

The Mach quantifier concerns a point and a frame. The examples are structured shear flows. The mechanism is the loss of local Lipschitz continuity of a constitutive coefficient at positive slip. A separate investigation would be needed to establish that a particular material exhibits it.

== Consequence for computation
With a fixed numerical trajectory, replacing one admissible continuum solution by the other changes the signed spatial error by exactly the negative of the change in physical drag heating. Neither the total heat comparison nor the iteration residual reveals which allocation to use. Section 7 quantifies how accurately one extra datum can resolve this choice. Section 8 specifies the separate numerical inputs required to turn this into an error estimate.

#linebreak-section(2)[The fifteen equations and the entropy balance]

Use nondimensional variables. Three overlapping constituents have fixed volume fractions, incorporated into the coefficients and densities. Labels $0,1,2$ denote gas, liquid and dispersed solid. We model the last by an isotropic pressure. There is no mass transfer. For density $rho_i>0$, effective pressure $P_i>0$, velocity $v_i in RR^3$, and constants $gamma_i>1$, $L_i>=0$, $c_i>0$, $q_i in RR$, write
$ p_i=P_i-L_i, quad U_i=P_i/(gamma_i-1)+L_i+rho_i q_i, quad
  E_i=U_i+rho_i abs(v_i)^2/2, $
$ T_i=P_i/((gamma_i-1)rho_i c_i), quad
  s_i=c_i (ln P_i-gamma_i ln rho_i). $
The pressure in the stress and the work of pressure is $p_i$. Its sign need not be positive. In all constructed solutions $c_i=1$. For symmetric nonnegative pair coefficients $k_(i j)$ and $h_(i j)$ put
$ R_i=sum_j k_(i j)(v_i-v_j), quad
  H_i=1/2 sum_j k_(i j) abs(v_i-v_j)^2, quad
  J_i=sum_j h_(i j)(T_i-T_j). $
At each point the coefficients are functions of the current state. Each phase satisfies
$ partial_t rho_i + nabla dot (rho_i v_i) &= 0, \
  partial_t (rho_i v_i)+nabla dot (rho_i v_i ⊗ v_i + p_i I) &= -R_i, \
  partial_t E_i+nabla dot ((E_i+p_i)v_i) &= H_i-J_i-v_i dot R_i. $
The power term is necessary. Pairing opposite forces gives $sum_i v_i dot R_i=sum_i H_i$. The $J_i$ sum to zero. Thus total mixture energy has no net exchange source. Write $D=sum_i H_i$ for the local rate of conversion of relative kinetic energy to internal energy.

#lead[Proposition 1. Entropy from the conservative equations.][At every regular point, the divergence of $(rho_i s_i,rho_i s_i v_i)$ is $(H_i-J_i)/T_i$. The total production is
$ sum_i H_i/T_i + 1/2 sum_(i,j) h_(i j) (T_i-T_j)^2/(T_i T_j) >= 0. $
It vanishes exactly when each positive drag edge has equal velocities and each positive thermal edge has equal temperatures at its ends.]

#proof[Subtract the kinetic energy identity from each total energy equation using mass and momentum. The resulting internal energy source is $H_i-J_i-p_i nabla dot v_i$. Differentiate $s_i$ using mass and the pressure law. The pressure work cancels. Symmetrizing the two contributions on each thermal edge gives the displayed expression. All weights multiplying squares on active edges are positive. The proof in `ContinuumEntropy` works with a finite index set and general $c_i$.]

In Lean, spatial and time derivatives are taken along coordinate lines of a single field. The projection base is fixed by `trace_eq`. The proofs of the laws use derivatives of the fluxes themselves, including the mechanical pressure in the energy flux.

== What crosses a shock
Let $j=rho (v dot n -V)$ in the orientation from upstream to downstream. The jump in the internal energy flux is $j(e_+ - e_-)$, where $e=U/rho$. Inserting the energy at downstream density and upstream entropy separates reversible compression from the irreversible remainder. This uses both traces. Pressure work in the regular part and this surface contribution have different units before integration.

#linebreak-section(3)[A shear with an arbitrary time of separation]

Let $n=(1,2,2)/3$, $a_0=sqrt(3 gamma_0 (gamma_0-1))$ and
$ B(x,y,z) = M a_0 -1 + sin(2x+y-2z)+sin(2x-2y+z). $
Then $n dot nabla B=0$. Set $d=exp(-t)$, $rho=(1,1,2)$, $sigma=(1,1,-1)$, $eta=(1,-1,0)$ and
$ v_i=n(B+sigma_i w), quad T_i=2+(1-w^2)/2+eta_i d. $
Here $0<w<=d$ and $w(0)=1$. The initial gas Mach number at the origin is $M$. At the origin $(nabla times v_i)_z=3$ for all times. Each phase depends on all three space variables through $B$ but is invariant along $n$.

== A state law with a square root
Use $x=(T_0-T_1)/2$ and $s=abs(v_0-v_2)/2$ as local inputs. All pair coefficients are
$ h_(i j)=1/3, quad k_(i j)=G(x,s)/2, quad G(x,s)=1+2 sqrt(abs(s(x-s))). $
On the proposed family the inputs equal $d,w$. The law is continuous and bounded below by one before division by two. Near $(1,1)$, changing $x$ by $u>0$ changes $G$ by $2 sqrt(u)$. No local Lipschitz bound holds there. The state law contains no clock or prescribed forcing.

#lead[Theorem 2. Exact reduction and classification.][Within this family the fifteen pointwise equations are equivalent to
$ w'=-G(d,w)w. $
On each finite interval starting at zero the solutions are exactly the restrictions of
$ w_c (t)=d/(1+max(c-d,0)^2), quad 0<=c<=1. $]

#proof[Spatial transport cancels since $n dot nabla B=0$. The three resistive forces satisfy $R_i=rho_i sigma_i n G w$. The heating rates are $H_i=rho_i G w^2$ and $J_i=eta_i d$. Substitution proves sufficiency. Conversely the first gas momentum component at the origin differentiates $(B(0)+w)/3$ and forces the scalar equation. This direction requires no prior derivative of $w$.

The scalar equation and $w(0)=1$ preserve positivity. For $r=d/w-1$ one finds $r'=2 d sqrt(abs(r))$. Hence $r$ is nondecreasing and nonnegative. On $r>0$, $d+sqrt(r)$ is constant. Before departure this expression equals $d$. Its terminal value $c$ determines $r=max(c-d,0)^2$ on the entire interval. The positive part squared is continuously differentiable at zero, so direct differentiation also verifies every waiting solution.]

For any $tau>=0$, choose $c=0$ and $c=exp(-tau)$. The complete phase fields agree through $tau$. Thereafter their slips differ. Strict positive entropy production holds even during the common history. These solutions need only be $C^1$ across departure.

== Weak interpretation
For each conservative or entropy current $F$ and its source $S$, the proof integrates $F dot nabla_(t,x) phi + S phi$ over spacetime. The result is zero for every $C^1$ test with compact support in $t>0$. Local regularity of the flux derivatives on the interior suffices since both the test and its derivatives vanish outside that support. The initial values and regularity there are checked separately.

#linebreak-section(4)[Two indistinguishable heat histories]

Suppose we observe the complete initial state and, at all nonnegative times and positions, the three densities, the mixture momentum and total energy, and the three velocity gradient tensors. These readings agree for every $c$. The gradients are $n ⊗ nabla B$, the momentum is $4 n B$, and the energy density is $10+2 B^2 + sum_i (L_i+rho_i q_i)$. The mixture internal energy does change. In fact
$ Q_c (t)=integral_0^t D(s) dif s=integral_0^t 4G(d,w_c) w_c^2 dif s=2(1-w_c (t)^2). $
This equals the increase in mixture internal energy at each fixed point.

#lead[Theorem 3. A sharp obstruction.][At $t=ln 2$, the best possible worst-case absolute error over the stated shear class is $9/100$. Even an estimator allowed to use all future readings has this error floor.]

#proof[At $d=1/2$, $2/5<= w_c <=1/2$. The two endpoint heats are $42/25$ and $3/2$. A common estimate must miss at least one by half their difference. The constant $159/100$ attains that bound throughout the interval.]

#{
  let X(z)=31pt+344pt*z
  let Y(c,z)=126pt-63pt*2*(1-calc.pow((1-z/2)/(1+calc.pow(calc.max(c - 1+z/2,0),2)),2))
  set text(size:9.25pt)
  box(width:100%,height:151pt)[
    #for j in range(4) {
      let y=126pt-31.5pt*j
      place(top+left,dx:8pt,dy:y - 3pt,text(fill:grey,str(j/2)))
      place(top+left,line(start:(X(0),y),end:(X(1),y),stroke:.45pt+rule))
    }
    #for (c,col) in ((1,rust),(.75,grey),(0,teal)) {
      for j in range(96) {
        let u=j/96
        let v=(j+1)/96
        place(top+left,line(start:(X(u),Y(c,u)),end:(X(v),Y(c,v)),
          stroke:(paint:col,thickness:if c==.75 {1pt} else {1.55pt},cap:"round")))
      }
    }
    #place(top+left,dx:30pt,dy:1pt,text(fill:ink)[Accumulated drag heat])
    #place(top+left,dx:382pt,dy:11pt,text(fill:rust)[1.68  ·  $c=1$])
    #place(top+left,dx:382pt,dy:30pt,text(fill:teal)[1.50  ·  $c=0$])
    #place(top+left,dx:28pt,dy:135pt,[0])
    #place(top+left,dx:175pt,dy:135pt,[$1-exp(-t)$])
    #place(top+left,dx:369pt,dy:135pt,[0.5])
  ]
}
#caption[Figure 1.][The grey curve waits until $d=3/4$. It then leaves the lower branch. The horizontal coordinate runs from the common initial state to $t=ln 2$.]

== Regularization can select either endpoint
Let $epsilon>0$ and set $G_+=1+2 sqrt(abs(w(d-w))+epsilon^2 w^2)$ and $G_-=G_+ - 2 epsilon abs(w)$. Both are at least one and within $2 epsilon abs(w)$ of $G$. The reduced initial value problems have unique solutions
$ w_-=d, quad w_+= d/(1+(1-d)^2+2 epsilon (1-d)). $
A weighted Lipschitz estimate on $abs(w)<=1$ controls the difference of solutions by a scalar differential inequality. The regularized laws converge uniformly there. Yet $abs(w_+-w_1)<=epsilon/2$ for all $t>=0$, while $w_-=w_0$. Their heat gap at $ln 2$ is at least $9/50$ for every $epsilon>0$. This uniqueness result concerns the reduced scalar problems.

To see the role of the weight, put $K=G_+$ or $G_-$ and $Lambda=6(1+epsilon^2)/epsilon$. On the solution range,
$ abs(w) abs(K(d,w)-K(d,v)) <= Lambda abs(w-v). $
Subtract the two scalar equations. Using $K>=1$ gives an upper bound $2 Lambda (w-v)^2$ for the derivative of $(w-v)^2$. Equal initial values then force equality. The constant diverges as the regularization is removed.

#linebreak-section(5)[A shear wave crossing a moving shock]

Use $(gamma_0,gamma_1,gamma_2)=(2,3,5/3)$, $(L_0,L_1,L_2)=(0,1/10,1/10)$, $q_i=0$ and $c_i=1$. Fix $M>=0$, $N>1$, $V=M-N$ and $xi=x-V t$. Let $b=(N^2+2)/(3N)$ and define two gas streams with relative normal speed $u$.

#tbl((1.2fr,.72fr,1.3fr,.8fr,1.1fr),
  [*Region*],[*Density*],[*Effective pressure*],[*Speed*],[*Temperature*],
  [Upstream $xi<=0$],[$2$],[$1$],[$N$],[$1/2$],
  [Downstream $xi>0$],[$2N/b$],[$1+2N(N-b)$],[$b$],[$A=1/2+(N^2-b^2)/4$],
)
In each stream take $v_0=(V+u,sin(xi/u-t)+sin z,0)$. The upstream sound speed is one. The upstream velocity at the initial origin is $(M,0,0)$. The transverse waveform satisfies the transport equation at speed $V+u$. At the front the transverse traces agree and $j=2N$. The normal momentum condition gives the pressure rise. The energy flux condition reduces to $(N-b)(N^2+2-3N b)=0$.

#lead[Theorem 4. Amplification and production.][The $z$ component of vorticity at the two traces is $cos(t)/N$ and $cos(t)/b$, respectively. The gain factor $N/b$ is greater than one. The gas has strictly positive irreversible surface heating and a strictly positive entropy flux jump. The other two constituents have identical traces on both sides.]

#proof[Differentiate the transverse velocity on each side. Since $0<b<N$, the vorticity increases strictly at the initial origin. The pressure increase and positive mass flux select the compressive branch of the moving Rankine–Hugoniot conditions. The stiffened gas entropy identity in `FrontHeat.strict_iff` gives both strict inequalities.]

== The liquid and dispersed solid
Choose unit densities, $v_1=(0,w_c,0)$ and $v_2=(0,-w_c,0)$. Set
$ T_(1,2)=A+1/4+(1-w_c^2)/2 plus.minus A d, quad 0<=t<=T_(star) = 1/(8(A+2)). $
Here $0<T_2<T_0<T_1$ on both sides. Put $Delta=T_1-T_2$. Use only $k_(1 2)=G(Delta/(2A),abs(v_1-v_2)/2)/2$ for resistance and set
$ h_(1 2)=1/4, quad h_(0 1)=Delta/(4(T_1-T_0)), quad h_(0 2)=Delta/(4(T_0-T_2)). $
The reverse coefficients agree. Every thermal edge carries heat. The net losses are $(0,A d,-A d)$, so the gas shock evolves with zero net source. The liquid and solid have opposite accelerations and equal heating $G w_c^2$. Direct substitution verifies both energy equations including the power of drag. We fix $A$ within each comparison. Its dependence on $N$ and the shrinking time window preclude a uniform material or time claim.

== Why the denominators stay positive
Since $1-d<=t$ and $max(c-d,0)^2<=1-d$, we have $1-w_c<=2t$. Therefore
$ 1/4<=T_2<=1/4+(A+2)t<=3/8<1/2<=T_0<=A<T_1. $
The absolute values used in the code to extend the coefficients outside the ordered temperature range have no effect here. Heat passes through the gas at each point. The gas has no drag edge. In particular the shock does not trigger the branching of the slip.

#linebreak-section(6)[One weak field and a moving heat budget]

For a scalar conservation component write the density and spatial fluxes as $F=(F_0,F_x,F_y,F_z)$ and the corresponding source as $S$. Use the chart $(t,xi,y,z) mapsto (t,xi+V t,y,z)$ and define $tilde(F)=(F_0,F_x-V F_0,F_y,F_z)$. Its normal component is the actual flux through the moving plane. The transformation has determinant one.

#lead[Theorem 5. Four-dimensional weak balance.][Take any closed box in these coordinates with $0<=t<=T<=T_(star)$, $ell<=xi<=r$, $ell<=0<=r$ and bounded transverse intervals. Let $phi$ have continuous coordinate derivatives and vanish on the entire coordinate hyperplanes containing the exterior faces, including both time ends. This includes tests compactly supported in the interior. Then
$ integral_"box" (tilde(F) dot nabla phi + S phi) + integral_(xi=0) [tilde(F)_xi] phi = 0, $
where brackets mean downstream minus upstream. The bracket is zero in all fifteen conservation equations. Among the three entropy currents only the gas has a nonzero bracket, and it is positive.]

#proof[The test has one value on the plane. Within each stream differentiate the four products $tilde(F)_j phi$. The temporal and normal derivatives of the transported gas waveform cancel in the sum. For the liquid and solid only the time derivative contributes. The gas entropy source vanishes in the bulk. Apply the two-dimensional rectangle formula first in $(t,xi)$ and then in $(y,z)$. Continuity on compact boxes justifies both orders of integration. All exterior terms vanish. The two sections contribute the upstream flux minus the downstream flux, giving the stated sign. Half-open intervals assign the plane to the upstream field exactly once.]

== A budget at each transverse position
Fix widths $a,b'>0$ and the moving interval $[-a,b']$ in $xi$. Write $W=a+b'$. Let $I(t)$ integrate $sum_i U_i$ in this interval. Let $O$ integrate the outgoing minus incoming internal energy flux, $sum_i (v_(i,x)-V)U_i$, from zero to $t$. No lateral term remains since the flow is uniform in $y$ and the $z$ velocity vanishes. Each side has zero velocity divergence.

For the gas write $e_(star)=e(rho_+,s_-)$ and define $R=t j (e_(star)-e_-)$ and $S_(star)=t j(e_+ - e_(star))$. These are constant trace rates integrated in time. Then
$ I(t)-I(0)+O-R=S_(star)+ W(1-w_c (t)^2). $
Indeed the density of internal energy on either side is $P_0+2A+7/10+(1-w_c^2)$. The fluxes of the condensed phases cancel between the two outer faces, giving $O=R+S_(star)$. Integrating $D=2G w_c^2$ over the interval and time gives the last term independently. The balance is per unit transverse area. Only the bulk term takes the width factor.

== What the observer cannot recover
In the liquid and solid $E_(1,2)= A+3/4 plus.minus A d+1/10$. The kinetic contributions $w_c^2/2$ cancel the slip-dependent terms in $U_i$. The condensed momenta sum to zero. Thus the entire initial field, the subsequent gas state, the separate densities and total energies, and the mixture momentum are identical for all $c$. The wave still passes through the same shock with the same vorticity change. The two physical heats behave differently. $S_(star)$ depends only on the gas. The other contribution varies by
$ W (w_0 (t)^2-w_1 (t)^2) > 0 quad "for" quad 0<t<=T_(star) $
between the two extremal histories. Measuring $U_1+U_2$ directly would resolve the difference.

#linebreak-section(7)[One measurement and an exact error bound]

At a fixed admissible $t$, suppose one additional scalar $y$ is reported at any point. Its deterministic error is at most $epsilon>=0$ relative to
$ s=((v_1)_y-(v_2)_y)/2=w_c (t). $
This is a signed half difference in the laboratory frame. It suffices here because the two condensed velocities have a fixed common axis. The target is $Q=1-s^2$ per unit volume. Write
$ L=w_1 (t)=d/(1+(1-d)^2), quad H=w_0 (t)=d. $
Continuity in $c$ gives every value of $s$ in $[L,H]$. For a compatible reading use
$ a=max(L,y-epsilon), quad b=min(H,y+epsilon), quad
  hat(Q)=1-(a^2+b^2)/2. $
If $a>b$, the observation contradicts the family or its stated uncertainty. The estimator in the companion script reports this case.

#lead[Theorem 6. Optimal recovery.][For the data in Section 6 alone, an estimator with worst-case error at most $r$ exists precisely when $r>=(H^2-L^2)/2$. When $y$ is added, the condition becomes
$ r>=R(epsilon)=(H^2-C^2)/2, quad C=max(L,H-2 epsilon). $
For an exact measurement, $Q=1-y^2$.]

#proof[At a fixed compatible $y$ the full conditional heat interval is $[1-b^2,1-a^2]$. Its midpoint incurs error at most half its width. For $a>=C$ the width is bounded by $H^2-C^2$. Otherwise $b-a<=H-C$ and $a+b<=H+C$, yielding the same bound by multiplication. For the lower bound, take $y=H-epsilon$. Slips $H$ and $C$ both realize this reading with the same complete data. The two heats force an error of at least half their difference. Without the reading use the endpoints $L,H$ and their heat midpoint.]

== A reproducible decision
Take $N=2$. The gas downstream state is $(rho,P,u)=(4,5,1)$, $A=5/4$ and $T_(star)=1/26$. At $t=ln(27/26)<=T_(star)$ one has $L=351/365$ and $H=26/27$. The heat ranges from $53/729$ to $10024/133225$.

#tbl((1.4fr,1.45fr,1fr),
 [*Available slip data*],[*Optimal radius*],[*Approximation*],
 [None],[$246571/194242050$],[$0.001269401$],
 [$epsilon=1/10000$],[$259973/1350000000$],[$0.000192573$],
 [Exact],[$0$],[$0$])
#caption[Table 2.][For a target absolute error of $0.0002$, measuring this half difference to within $0.0001$ suffices. An estimator using only the first row's data cannot meet the target. All values are nondimensional. The sensor uncertainty is an input to the theorem.]

#{
  let X(j)=42pt+31pt*j
  let Y(j)=83pt-43600pt*(calc.pow(26/27,2)-calc.pow(calc.max(351/365,26/27-j/5000),2))/2
  set text(size:9pt)
  box(width:100%,height:121pt)[
    #for j in (0,1,3,5,7,9,11) {
      place(top+left,dx:X(j) - 2pt,dy:89pt,text(fill:grey,str(j)))
    }
    #place(top+left,line(start:(X(0),83pt),end:(X(11),83pt),stroke:.5pt+rule))
    #place(top+left,line(start:(X(0),Y(11)),end:(X(11),Y(11)),stroke:.55pt+rule))
    #place(top+left,dx:2pt,dy:Y(11) - 3pt,text(fill:grey)[0.00127])
    #place(top+left,dx:32pt,dy:80pt,text(fill:grey)[0])
    #place(top+left,dx:41pt,dy:0pt,[Worst-case error in heat])
    #place(top+left,dx:262pt,dy:11pt,text(fill:teal)[No further information])
    #place(top+left,dx:146pt,dy:104pt,[Half-slip error bound $epsilon$ in units of $10^(-4)$])
    #for j in range(110) {
      let u=j/10
      let v=(j+1)/10
      place(top+left,line(start:(X(u),Y(u)),end:(X(v),Y(v)),
        stroke:(paint:teal,thickness:1.6pt,cap:"round")))
    }
    #place(top+left,line(start:(X(1),83pt),end:(X(1),Y(1)),stroke:1pt+rust))
    #place(top+left,dx:X(1) - 2.3pt,dy:Y(1) - 2.3pt,circle(radius:2.3pt,fill:rust))
    #place(top+left,dx:87pt,dy:73pt,text(fill:rust)[Table 2])
  ]
}
#caption[Figure 2.][The guarantee saturates once $epsilon>=(H-L)/2=13/19710$. A single reported value can then cover both extreme slips.]

#linebreak-section(8)[Where a numerical comparison assigns the difference]

Fix the interval and transverse point of Section 6. Fix a discrete comparison with the same physical interpretation. It supplies a semidiscrete trajectory $q$, an exactly solved implicit trajectory $v$ and a stopped trajectory $z$, with common initial discrete state and time nodes from zero to $t$. Let $D_q,D_v,D_z$ denote their respective increments of total internal energy. Define $D_c=I(t)-I(0)$ on a chosen continuum branch.

#lead[Theorem 7. Five terms for a fixed trial.][Under the finite-volume hypotheses below,
$ D_z+O-R=S_(star)+W Q+(D_q-D_c)+(D_v-D_q)+(D_z-D_v). $
Both physical terms are nonnegative. The signed errors, in order, concern space, time and iteration. For branches $0$ and $1$, the total, the shock term and the last two errors coincide. The spatial error on branch 0 exceeds that on branch 1 by exactly $W(w_0^2-w_1^2)$, the increase in frictional heat.]

#proof[The identity in Section 6 supplies a closed continuum budget. The semidiscrete equations give the integral of the spatial power, $D_q$. For the fully solved implicit trajectory the increment is its source quadrature plus the kinetic correction of backward Euler. For the stopped trajectory there is an additional residual work term. Subtract the successive identities and apply the continuum balance. The iteration term equals the residual work exactly when the changes of source quadrature and kinetic correction sum to zero. Finally $D_c=W Q$ by the storage calculation. The shock traces and $O-R$ coincide across branches, giving the claimed reallocation.]

== What the error bar certifies
With $hat(Q)$ from Section 7 the pair of estimates
$ W hat(Q), quad D_q-W hat(Q) $
has absolute errors at most $W R(epsilon)$ in frictional heat and signed spatial error respectively. The errors have opposite signs. This bound requires $D_q$ for the second estimate. It gives no bound on $abs(D_q-D_c)$ independent of the estimate, and it does not control the full solution in a field norm.

== A check on units and signs
In the example $N=2$, the moving mass flux is four. The upstream, isentropically compressed and downstream specific internal energies are $1/2$, $1$ and $5/4$. Thus $R=2t$, $S_(star)=t$ and $O=3t$ per unit area. Doubling the interval width doubles the hidden heat difference, leaving the shock term unchanged. This explains why the two terms cannot be compared as unintegrated rates. The sign of the spatial error follows from subtracting the continuum increment from the same semidiscrete increment in both cases.

== Inputs required of a numerical method
`CompareFV.Trial` requires positive volumes, masses and temperatures with consistent equations of state, the semidiscrete balance with integrable power, a common scheme and time grid, nonnegative diffusion, pair laws and exact step equations for the converged path. It permits a stopped path with residual. The comparison concerns increments. An initial projection bias must be restored for an absolute endpoint comparison.

The Lean implication is conditional on a trial. Its type alone does not certify that a mesh, boundary rule or projection represents this physical interval. No particular scheme is asserted to supply such a trial. Verifying that correspondence, obtaining the semidiscrete increment and certifying a measured slip from computed cell averages remain separate problems.

#linebreak-section(9)[Relation to earlier work and verification]

Multi-temperature Euler mixtures with separate velocities and temperatures already provide models for shock structure and relaxation [1]. Our coefficient choices isolate a particular inverse problem. The square-root waiting mechanism is classical [2]. A regularized transport field can also fail to select a unique limiting solution in a different setting [3]. For the multidimensional full Euler equations, Klingenberg and coauthors prove nonuniqueness for shock-containing Riemann data under their heat-capacity condition [4]. Their theorem uses a different mechanism. The example here already branches in a continuously differentiable shear, before adding a front.

The midpoint bound for scalar optimal recovery is standard [5]. Here the work is to characterize the compatible slip range, exhibit histories that realize it while satisfying all fifteen equations, and propagate its width through a five-term comparison. We make no claim of priority.

== Scope of the mechanical checks
#tbl((.78fr,1.15fr,1.65fr),
  [*Sections*],[*Lean file*],[*Selected declarations*],
  [2–3],[`ContinuumEntropy` \ `ContinuumReduction`],[`balance`, `zero_iff` \ `criterion`, `classified`],
  [3–4],[`ContinuumMain`],[`nonunique`, `all_mach_gap`, `regularizations`],
  [5–6],[`BridgeFront` \ `BridgeWindow` \ `BridgeBook`],[`amplification`, `moving_jump` \ `weak` \ `balanced`],
  [7],[`BridgeSensor` \ `BridgeMain`],[`sharp`, `unassisted`, `instrument` \ `all_mach`, `example_two`],
  [8],[`BridgeFive`],[`five`, `ambiguity`, `error_bound`])
#caption[Table 3.][From `research/` run `python3 -B verify.py continuum` with the pinned library. A clean Lean 4.19.0 run checked 60 modules, 470 named results and 1,143 kernel theorems including generated results. The proof dependencies use only propositional extensionality, choice and quotient soundness. See `records/continuum/` for the manifest and rational checks.]

An independent rational program evaluates the reduced exchange equations, moving jump fluxes and measurement inequalities. It checks six shears and 300 attainable shock traces with common transverse speeds $-1/2$, 0 and $1/2$. Another 200 flux checks use $-5/3$ and $2$, outside this wave's trace range. Together these cases exercise 6,000 slip readings. These are algebraic checks away from roundoff. They do not validate a time integrator.

The proof concerns fixed fractions, a dispersed solid, inviscid phases and a simple planar shock. It leaves general data, curved interacting fronts, evolving interfaces, phase change, solid stress and low-Mach uniform discretization estimates open. AI assisted the derivation, formalization and writing. This preprint has not been peer reviewed.

== References
#tight[
#ref(1)[D. Madjarević, M. Pavić-Čolić and S. Simić. #link("https://doi.org/10.3390/sym13060955")[Shock structure and relaxation in the multi-component mixture of Euler fluids]. _Symmetry_ 13, 955 (2021).]
#ref(2)[_Encyclopedia of Mathematics_. #link("https://encyclopediaofmath.org/wiki/Osgood_criterion")[Osgood criterion]. See the discussion of power moduli below exponent one.]
#ref(3)[G. Ciampa, G. Crippa and S. Spirito. #link("https://arxiv.org/abs/1902.08084")[Smooth approximation is not a selection principle for the transport equation with rough vector field]. arXiv 1902.08084 (2019).]
#ref(4)[C. Klingenberg, O. Kreml, V. Mácha and S. Markfelder. #link("https://arxiv.org/abs/1912.13074")[Shocks make the Riemann problem for the full Euler system in multiple space dimensions ill-posed]. arXiv 1912.13074, Theorem 1.1.]
#ref(5)[_MathWorld_. #link("https://mathworld.wolfram.com/OptimalRecovery.html")[Optimal recovery]. Scalar quantities with absolute loss.]
]
