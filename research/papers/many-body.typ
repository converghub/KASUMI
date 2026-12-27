#import "style.typ": *
#show: paper.with(
  id:"WP 17",
  title:"A million moving spheroids in a water column test, with a sharp bound on phase clipping",
  short:"A water column and a finite phase budget",
  date:"27 December 2026",
)
#let tbl(cols,..body)=tight(table(columns:cols,inset:(x:5pt,y:4pt),..body))
#block(inset:(x:0pt,y:3pt))[
#label[Abstract] \
Two computations on a single Apple M4 Max transport 1,000,000 and 2,097,152 moving spheroids for twelve model seconds under a collapsing water column. The nominal sum of the body volumes is held fixed. Loop times including sampled field inspections are 332.883 and 975.253 seconds. The solver couples a staggered variable-density flow to six material points per spheroid, with subcycled simultaneous contact. The fluid occupies the entire grid, so the model counts inertia in volumes also occupied by bodies. Its water inventory cannot be interpreted as pore water. We give a sharp bound on one consequence of a nonzero divergence residual. Under two phase-stock constraints, half the sum of absolute local volume imbalances is the largest possible global water loss caused by clipping, for every fixed directed flow. A separate identity isolates the contribution of finite-precision writes. Lean verifies both results. The large runs probe scale, checks and failure modes. Matched physical accuracy and speed relative to a resolved method remain open.
]
#mini[Keywords #h(5pt) Rigid body · Water column · Phase conservation · Volume fraction · Lean]

= 1#h(.65em)The benchmark and its interpretation

Maruyama, Aoki and Ushijima \[1, section 5\] transport a million neutrally buoyant bodies in a three-dimensional water column problem. They use 256 MPI processes with dynamically balanced subdomains. Their test makes it possible to state a concrete size, geometry and horizon. Other applications have gone far beyond a million particles. For example, Lao et al. \[2\] report gas-solid fluidized beds with two to 67 million particles.

#lead[Question.][Can one machine advance a free surface and individually moving, rotating, contacting spheroids at and above the 2014 problem size, while making basic numerical failures observable? What can be bounded before an independent solution is available?]

The model here shares the box dimensions, added column size, density match, first body count, first cell count and total nominal duration with \[1\]. Contact geometry, force law, pressure solver, fluid displacement, output and computing hardware differ. Increasing the count is a scale test. The data cannot support a speed ratio at equal accuracy, a record claim or a physical validation.

Sections 2–4 define the model and a sharp volume-fraction estimate. Sections 5–7 separate contact losses, inspect the two trajectories and list the evidence needed to reproduce them.

#linebreak-section(2)[What moves and what occupies volume]

Take a closed box with dimensions $20 times 5 times 20$ metres. The second coordinate is vertical. Gravity is $9.81$ m/s². Water fills the lower 2.5 m and an additional $5 times 2.5 times 5$ m column at one corner. Air fills the remaining cells. All fields start at rest. The fluid uses cubic cells, with water and air densities of 1,000 and 1.2 kg/m³, respectively. The kinematic viscosity used in the predictor is $10^(-6)$ m²/s. The initial depth and body radii here are modelling choices.

#align(center)[#tbl((1.35fr,1fr,1fr),
  [Quantity],[Run A],[Run B],
  [Grid],[$384 times 96 times 384$],[$512 times 128 times 512$],
  [Cells],[14,155,776],[33,554,432],
  [Initial array],[$200 times 25 times 200$],[$256 times 32 times 256$],
  [Moving bodies],[1,000,000],[2,097,152],
  [Equatorial radius $a$ (mm)],[43],[33.59375],
  [Axial radius $c$ (mm)],[36],[28.125],
  [Diameter $2a$ in cells],[1.6512],[1.7200],
  [Solid density (kg/m³)],[1,000],[1,000],
)]
#caption[Table 1.][The initial centres are midpoints of an equal partition of the lower 2.4 m. All symmetry axes point up. Run B scales every length of an individual body by $25/32$ and increases count by $(32/25)^3$.]

== The difference between two volume conventions

The model uses a liquid fraction $a_i$ of the full Eulerian cell, independently of solid occupancy. The total water volume is nominally 1,062.5 m³. The submerged spheroids have disjoint interiors initially. Their nominal total volume is
$ V_s = N (4 pi/3) a^2 c approx 278.822631 "m"^3 $
in both runs. For a displaced-fluid convention with the _same_ surfaces the initial water content would instead be about 783.677369 m³. Thus the choice changes the inventory by hundreds of cubic metres. Parts-per-million drift of one inventory cannot settle this modelling discrepancy.

#lead[Resolution limit.][At fewer than two cells per diameter, the flow cannot resolve a smooth body's surface boundary layer. The scheme uses six samples for velocity exchange and a centre sample for buoyancy. It omits local solid exclusion, pressure traction integration over the true surface, capillarity and phase change.]

Reference \[1\] uses 121 tetrahedra and 84 contact spheres per body. Our rotationally symmetric shape allows an analytic support and a lower-dimensional contact test. A more general shape or a resolved fluid-solid model would require a different comparison.

#linebreak-section(3)[One fluid step]

#slot[Fluxes.][Use a staggered marker-and-cell grid. Store velocity $u$ at positive faces and liquid fraction $a$ at centres. For an oriented flow from cell $i$ to $j$ write $t_(i j)=Delta t abs(u_f)/h$, and set the opposite entry to zero. Let $C_i=sum_j t_(i j)$ be the outgoing volume fraction. With an arbitrary reconstruction $b_(i j)$ and $0<C_i<=1$, set]
$ r_(i j)= min (1, a_i/C_i, max(0,1-(1-a_i)/C_i,b_(i j))). $
Take $r_(i j)=a_i$ when $C_i=0$. The water and air volumes sent are $t_(i j) r_(i j)$ and $t_(i j)(1-r_(i j))$. The shader uses a Superbee slope and floors the denominator at $10^(-12)$ before inversion. Replacing $C_i$ in the limiter by a larger number at most one is conservative for both stock constraints in section 4. This observation concerns exact arithmetic.

#slot[Transport.][Average the two neighbouring primal mass fluxes through each dual face. Use the resulting dual flux for upwind momentum transport and add explicit viscous diffusion. The pressure solve uses mass recomputed from the bounded new fractions. The recomputed mass can differ from the transported mass when local volume is imbalanced or clipped. Consistency of phase and momentum fluxes on staggered grids is a well studied problem \[3\].]

== Six points for a rigid body's second moment

For a unit symmetry axis $n$ set $H=a I+(c-a)n n^top$. Take the two opposite points $plus.minus sqrt(3/5) H e_j$ relative to the centre for each coordinate $j$. Their mean vanishes and their equal-weight second moment is $H^2/5$, as for a uniform solid ellipsoid. Let $mu_q=M/6$ for body mass $M$. Sample cell-centred averages of face velocities at these points with clamped trilinear weights $w_(i q)$. Let $m_i$ be cell fluid mass and $sigma_i=sum_q w_(i q) mu_q$. Apply the nominal impulse
$ J_q = (mu_q theta)/(1+sum_i w_(i q) sigma_i / m_i) (U_q-v_q). $
Here $U_q$ is interpolated fluid velocity, $v_q$ is rigid velocity including rotation after the translation receives effective gravity $-g(1-rho_"fluid"/rho_"body") Delta t$ vertically, and $theta=1$. Round each weighted impulse in units of a water-filled cell mass times $2^(-22)$ m/s. Use the sum actually deposited for the body's translation and torque. Split the opposite reaction between the two faces of each receiving cell, with the wall carrying any fixed-face share.

#slot[Projection.][Apply fluid gravity relative to a pure gas column and solve a density-weighted Neumann pressure equation using four multigrid cycles. The correction weights are inverse arithmetic face densities. Coarse faces average the four crossing coefficients. The algorithm stores the corrected velocity even if a nonzero divergence remains.]

#linebreak-section(4)[How much liquid can clipping remove?]

For a finite set of equal cells put $N_i (f) = sum_j (f_(j i)-f_(i j))$, $e_i=N_i (t)$ and
$ V_i = a_i + N_i (t r), quad G_i = 1-a_i+N_i (t(1-r)), quad c(x) = min(1,max(0,x)). $
Products of flux tables are entrywise. In this sign convention $e$ is a net inflow. Take $0<=a_i<=1$, $t_(i j)>=0$ and $C_i<=1$. Assume that $r$ lies in the interval $[0,1]$ and obeys the two constraints $C_i r_(i j)<=a_i$ and $C_i (1-r_(i j))<=1-a_i$ for each connection. Section 3 gives one such rule.

#lead[Theorem 1.][At fixed total fluxes $t$, the greatest possible liquid loss in one clip over all such initial states and reconstructions is]
$ 0 <= sum_i a_i - sum_i c(V_i) = sum_i (e_i-G_i)_+ <= 1/2 sum_i abs(e_i). $
Here $x_+ = max(0,x)$. The upper endpoint is attained for _every_ $t$ by starting full of liquid. Multiplication by the common cell volume converts the result to a volume loss.

#slot[Proof.][The outgoing liquid is at most $a_i$ by multiplying the first constraint by $t_(i j)/C_i$ and summing when $C_i>0$. For $C_i=0$ there is no outflow. Repeat for gas. Nonnegative inflows give $V_i,G_i>=0$. Adding the two budgets gives $V_i+G_i=1+e_i$. Thus $V_i-c(V_i)=(e_i-G_i)_+ <= (e_i)_+$. A finite sum of net inflows vanishes, so the sum of positive imbalances is half the sum of absolute imbalances. An all-liquid state sends no gas. #h(1fr) $square$]

== A check on stored values

Let $v_i=a_i+N_i (f)$ for an arbitrary table of shared liquid fluxes $f$. Write $z_i$ for the stored result and $R=sum_i (z_i-c(v_i))$. No stock condition or precision assumption is required for the following extension.
$ -1/2 sum_i abs(e_i) - sum_i (v_i-1-e_i)_+ <= sum_i (z_i-a_i)-R <= sum_i (-v_i)_+. $
Indeed $c(v)-v=(-v)_+-(v-1)_+$ and $(v_i-1)_+ <= (e_i)_+ +(v_i-1-e_i)_+$. The two extra sums describe deficits in the liquid and gas budgets. The signed sum $R$ includes any disagreement between the exact shared-flux update followed by a clip and the written value. A per-cell maximum alone cannot identify these sums retrospectively.

#mini[Lean checks the limiter, both stocks, the sharp case and the stored extension in `TankClip`. None of these bounds estimates displacement by solids or the error in water height.]

#linebreak-section(5)[Dissipation from simultaneous contact]

Detect overlap using the ellipsoid contact function of Perram and Wertheim \[4\]. Apply an impulse at a common point using the velocity before any pairs have acted. Work in the kinetic inner product, so $K(v)=norm(v)^2/2$ at fixed pose. For edge $e=(i,j)$, let $d_i$ be the number of overlaps at $i$, $D_(i e)$ the isolated change in velocity including spin, and $chi_e=1/max(d_i,d_j)$. Write $E_i$ for the incident edges. Use $D_i = sum_(e in E_i) chi_e D_(i e)$. Both ends receive the same weight. If $Delta K_e$ is the isolated pair change, define
$ A=1/2 sum_i sum_(e in E_i) chi_e norm(D_(i e))^2, quad B=1/2 sum_i norm(D_i)^2, quad W=sum_e chi_e Delta K_e. $
#lead[Proposition 2.][Before wall response, the energy change when multiplying all updates in a connected component by $s$ is $s W - D(s)$ where $D(s)=s A - s^2 B$. In particular $D(1)>=0$.]

#slot[Proof.][Expanding $K(v+s D)$ gives linear term $s(W-A)$. Each node receives nonnegative weights summing to at most one. Append a zero velocity increment for the unused weight and apply convexity of the squared norm. This proves $B<=A$. #h(1fr) $square$]

If $W<=0$, $B>0$ and $t=min(A/B,M)$ satisfies $A<=(t+1) B$ for $M>=1$, one may set $s=t$ and otherwise keep $s=1$. Then $0<=D(s)<=D(1)$ and $s W-D(s)<=max(0,W)$. This reduces the averaging defect. It can magnify isolated pair losses. Runs A and B keep $s=1$.

== Averaging loss and correction work

Four equal elastic spheres form a regular tetrahedron and approach its centre at velocities proportional to their distances from that centre. With friction and penetration correction off, each isolated impulse exchanges the normal velocities. In units of initial energy, $W=0$, $A=8/3$ and $B=16/9$. Averaging loses $8/9$ of the energy. With $M=3$ the factor $3/2$ removes this loss.

Conversely a penetration $delta$ adds a target velocity $b=beta delta / Delta t_"body"$. For closing speed written as $g<0$, restitution $epsilon$ and normal inverse mass $k$, the extra work is $(b^2-2 epsilon b g)/(2k)$. This can create kinetic energy at arbitrarily small time steps. When $g>=0$ the extra work is $(b^2-g^2)_+/(2k)$. Neither effect measures internal heat.

#mini[`ContactEnergy` proves the scalar convexity, scale, normal-work inequalities and the numerical tetrahedron factors. Geometry, inertia reduction and floating-point contact detection are outside that proof.]

#linebreak-section(6)[Two completed runs and a stopped trial]

Both runs use $beta=0.62$, restitution 0.05, friction 0.20 and six contact updates per fluid update. The input outgoing Courant target is 0.88. There are 4,000 nominal intervals of 3 ms each. Each interval may require several fluid updates. We inspect the full fields after the first interval and every 25 intervals. Table 2 separates quantities over the whole run from sampled values.

#align(center)[#tbl((2.05fr,1fr,1fr),
  [Quantity],[Run A],[Run B],
  [Fluid updates],[5,136],[6,365],
  [Rigid updates],[30,816],[38,190],
  [Pair detections, summed],[3,210,771,156],[7,705,482,074],
  [Max. input Courant number],[0.879584],[0.879967],
  [Max. overlap detected (mm)],[2.280],[2.209],
  [Liquid at first sample (m³)],[1,062.499949],[1,062.500000],
  [Liquid at last sample (m³)],[1,062.497476],[1,062.496004],
  [First divergence ratio],[0.007848],[0.215419],
  [Final divergence ratio],[0.0001503],[0.0001960],
  [Elapsed loop time (s)],[332.883],[975.253],
  [Median GPU interval (ms)],[62.6453],[285.9323],
  [95th percentile GPU interval (ms)],[125.0405],[439.5132],
)]
#caption[Table 2.][One execution of each case. The timing clock starts after setup. The loop includes 161 inspections and waiting for commands. The GPU statistics cover the last 3,990 intervals and omit CPU inspections. Detections count the same pair again at each observed overlap, before drift. The divergence ratio divides the Euclidean norm of the corrected face differences by the norm before correction.]

#block(width:100%,height:104pt)[
  #let x(t)=29pt+32pt*t
  #let y(a)=73pt-14pt*a
  #for i in range(0,6) {
    place(top+left,dx:x(0),dy:y(i),line(length:384pt,stroke:.45pt+rule))
    place(top+left,dx:13pt,dy:y(i)-5pt,mini(str(i)))
  }
  #for i in range(0,13,step:2) {
    place(top+left,dx:x(i)-3pt,dy:78pt,mini(str(i)))
  }
  #for (name,col) in (("safe1",teal),("safe2",rust)) {
    let rows = csv("../records/many-body/"+name+".csv", row-type:dictionary)
    let w0 = float(rows.first().water_m3)
    let pt(r) = (x(float(r.step)*.003),y((w0 - float(r.water_m3))*1000))
    let path = rows.slice(1).map(r=>curve.line(pt(r)))
    place(top+left,curve(curve.move(pt(rows.first())),..path,stroke:1.3pt+col))
  }
  #place(top+left,dx:152pt,dy:91pt,mini[Nominal time (seconds)])
  #place(top+left,dx:44pt,dy:7pt,mini[Loss in litres from first sample])
  #place(top+left,dx:226pt,dy:7pt,mini(fill:teal)[Run A])
  #place(top+left,dx:273pt,dy:7pt,mini(fill:rust)[Run B])
]
#caption[Figure 1.][The total observed drift combines model updates, clipping and rounding. The records do not resolve the signed correction $R$ in section 4.]

== Limits visible in the measurements

An earlier single-contact trial at $beta=0.18$ reached an overlap of about 22 mm within 150 intervals. A longer trial without adaptive fluid steps stopped at interval 852 with flag 2 and measured Courant number 1.08442. All four records, including the stopped case, accompany this paper.

Table 2 does not certify the shortest substep. The archived controller subtracts a binary32 duration from a binary64 remainder. For the binary32 interval nearest 3 ms and prescribed outflow rates of 625, 416 and 416 s⁻¹ it accepts a final $2^(-33)$ s. Even a small residual overlap would then give an enormous $b$. The logs do not contain these individual durations. This control path is a reproducible defect whose occurrence in the two runs is unknown.

#linebreak-section(7)[Checks and interpretation]

#lead[Conclusion.][The archived method did advance both target configurations, with repeated cell and rigid-state checks. The clipping estimate identifies one computable source of inventory loss. It cannot certify the trajectories, forces or phase errors over 12 seconds. The model would need a displaced-fluid budget and validation against resolved motion and wave gauges before it could be used for design decisions involving dense solids.]

A flat surface, a single rising body with an independently measured terminal velocity and a wave test with measured pressures would answer different questions. For this implementation, the flat surface also tests how much acceleration leaks through the approximate pressure solve. A separate challenge is that the relaxation in section 3 is per update. Changing the substeps changes the effective coupling over a fixed time.

== Reproduction

Use the archived `kasumi-transport` source at `a3ebd27a` with the Apple Metal toolchain. The corresponding `CONTACT.md` describes the narrow phase and independent small-pair checks. Preserve this revision for the timing comparison. The research branch changes the pressure initialization, controller and diagnostics later.

#block(inset:8pt,fill:tint)[
```sh
cd kasumi-transport
make
build/transport --million --sub 6 --beta .62 \
  --steps 4000 --every 25 --limit .88
build/transport --n 512 --grid 256 32 256 \
  --a .03359375 --c .028125 --sub 6 --beta .62 \
  --steps 4000 --every 25 --limit .88
```
]

Run `python3 verify.py many-body` from the accompanying research directory with the specified Lean toolchain. The independent kernel replay covers two modules, fourteen named theorems and twenty-four proof declarations. The records include sampled trajectories, console summaries and a script to check the published counts. Timings and floating-point trajectories may vary.

== References

#mini[
\[1\] K. Maruyama, K. Aoki and S. Ushijima. #link("https://doi.org/10.2208/jscejam.70.I_185")[Dynamic load-balancing parallel computation method for multiple solid objects transported in fluids]. JSCE 70(2), I\_185–I\_194 (2014), in Japanese. #v(5pt)
\[2\] S. Lao et al. #link("https://arxiv.org/abs/2108.08821")[Performance comparison of CFD-DEM solver MFiX-Exa, on GPUs and CPUs] (2021). #v(5pt)
\[3\] T. Arrufat et al. #link("https://doi.org/10.1016/j.compfluid.2020.104785")[A mass-momentum consistent, Volume-of-Fluid method for incompressible flow on staggered grids]. Computers & Fluids 215, 104785 (2021). #v(5pt)
\[4\] J. W. Perram and M. S. Wertheim. #link("https://doi.org/10.1016/0021-9991(85)90171-8")[Statistical mechanics of hard ellipsoids. I. Overlap algorithm and the contact function]. J. Comput. Phys. 58, 409–416 (1985).
]
