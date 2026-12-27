#import "style.typ": *
#show: paper.with(
  id:"WP 15",
  title:"Which copy blocks a face? A sharp guard for repeated walls",
  short:"Repeated walls on a staggered grid",
  date:"27 December 2026",
)
#block(inset:(x:0pt,y:3pt))[
#label("Abstract") \
A row of slotted vanes or a packed bed can be expensive to voxelize when every cell queries every body. A hole in the selected body also makes its surface distance an unreliable estimate of the distance to the union. We separate occupancy from distance. An axiswise guard certifies when a single integer address suffices for occupancy, even when the address is evaluated with error. A second bound gives the clearance of every excluded image. We prove the guard, a sharp example and an exact voxel oracle in Lean. At 27,648 fixed spheres, the Metal mask agrees with both explicit enumeration and the integer oracle at all 2,359,296 pressure cells. The paired median time ratio of enumeration to addressing is 1,150 for a geometry kernel. The comparison excludes time integration. We trace the resulting mask through a pressure projection and two dye grids, including a sealed partition and a handedness reversal.
]
#mini[Keywords #h(5pt) Finite repetition · Voxelization · Clearance · MAC grid · Lean]

= 1#h(.65em)The query made by the fluid solver

An interior velocity face is open precisely when its adjacent cell centres lie in fluid. For a static array, this is a finite union of Boolean tests. Computing the closest point on every surface solves a harder problem. An address error is harmless if no unselected copy can occupy the point. Conversely, using the distance to a selected hollow object as a ray step can jump over its neighbour even when the address for occupancy is exact.

#lead[Result in one dimension.][Measure lengths in pitches. Place a support of half-width $a$ at each integer from $0$ through $L$. If the address calculation perturbs the query by at most $e$, the rule $c(y)=max(0,min(L, floor(y+1/2)))$ finds every possible hit when $a+e<1/2$. Equality can fail. An axis with only one copy needs no guard.]

#slot[Context.][Finite domain repetition is an established modelling operation #h(1pt)\[1\]. Hart \[2\] explains the use of lower distance bounds for safe ray steps. McAdams, Sifakis and Teran \[3\] solve pressure systems on irregular voxel grids. We study the interface between a repeated geometric model and the graph that the fluid actually sees. The proof concerns address selection and a discrete mask. It does not establish convergence of a numerical flow or collision detection for moving bodies.]

#slot[Organization.][Section 2 states the guard without a dimension restriction. Section 3 derives an independent integer check. Section 4 measures geometry construction and section 5 tests what changes downstream.]

#linebreak-section(2)[Selection and clearance]

Work in body coordinates after rotation and scaling by the separate pitches. A point has exact coordinate $x$ and addressing coordinate $y$. Index tuples $i$ have integral coordinates $0 <= i_k <= L_k$, with $L_k >= 0$. Call this set $I$. An active axis has $L_k>0$. Write $H(i)$ for any hit predicate at the query. Individual copies may have different holes, orientation or internal components as long as the following support and error assumptions hold on active axes:
$ i in I and H(i) ==> |x_k - i_k| <= a_k , quad |y_k - x_k| <= e_k . $
The selected tuple $C(y)$ has components $c_k (y_k)$ obtained by the one-dimensional rule of section 1. The perturbed argument is used to choose an address. The predicate still tests the original point.

#lead[Theorem 1 · Guarded address.][If $a_k + e_k < 1/2$ on every active axis, any admissible hit has $i=C(y)$. Hence $(exists i in I, H(i)) arrow.l.r H(C(y))$.]

#proof[Given a hit, $|y_k-i_k|<=e_k+a_k<1/2$. Thus $i_k<y_k+1/2<i_k+1$. The floor is $i_k$ and clipping does nothing. On every inactive axis both integers are zero. Componentwise equality gives equality of tuples. Conversely, the clipped tuple belongs to $I$.]

#slot[Sharpness.][Take two copies, $a=7/20$, $e=3/20$, $x=7/20$ and $y=1/2$. A hit on the right boundary of copy zero is consistent with all weak inequalities. The rule selects copy one. The same ambiguity can be placed inside an arbitrarily long array.]

#lead[Theorem 2 · Excluded images.][Let $i in I$ be different from $C(y)$ and let $z$ belong to its support box. If $a_k+e_k+g_k<=1/2$ on active axes, at least one active axis satisfies $|z_k-x_k|>=g_k$.]

#proof[Suppose instead that every such difference is strictly smaller than $g_k$. Then $|y_k-i_k| <= |y_k-x_k|+|x_k-z_k|+|z_k-i_k| < e_k+g_k+a_k <= 1/2$. The same floor argument forces $i=C(y)$, a contradiction.]

== What the guard buys for rendering

For positive pitches $s_k$ in an orthonormal frame, the Euclidean distance to every excluded image is bounded below by $min_k s_k g_k$ over active axes. A conservative estimate for the selected shape can therefore be capped by that bound. With an exact address and identical boxes, distance to the selected box also lower-bounds the distance to the union outside all boxes. The shader uses a nominal cap of $0.15 s_k$ for exact half-width $0.35 s_k$. We have no machine rounding bound for that cap, the trilinear texture or the imported surface. Theorems 1 and 2 apply before those approximations.

== A failure of an unrestricted distance query

Place a thin ring of radius 0.30 in the plane through zero orthogonal to the first axis. Place a copy one pitch away. At the point $(0.49,0,0)$ the thin ring is about 0.574 pitches away and the other ring is farther. Now replace the second object with a ball of radius 0.35. The selected index is unchanged, yet the second object is only 0.16 pitches away. Both supports lie inside the same half-width boxes. The guard allows an occupancy decision in either configuration, whereas the clearance limits a distance step even when shapes differ.

#linebreak-section(3)[A packed bed with an integer oracle]

#slot[Construction.][Use $192 times 128 times 96$ pressure cells with spacing $h=1/128$. The origin of the bed in cell coordinates is $(0,24,0)$. The array contains $48 times 24 times 24$ spheres with pitch $4h$ and radius $7h/5$. Within each period the centre is at $(2,2,2)h$. All comparisons in this section include the sphere boundary. A face is represented once at its lower-index cell.]

Subtract the bed offset and take any integer cell index $r$ and copy index $j$. A cell centre has coordinate $r+1/2$ and the sphere centre $4j+2$ in mesh units. Define
$ Q(r,j)=(2r-8j-3)^2, quad B(r,j) <=> r in {4j+1,4j+2}. $
In these doubled coordinates the radius squared is $196/25$.

#lead[Theorem 3 · Voxel oracle.][For any integers $r_k,j_k$, $k=1,2,3$,
$ 25 sum_(k=1)^3 Q(r_k,j_k)<=196 quad <=> quad B(r_k,j_k) " on all three axes". $
Distinct periods on any one axis separate the corresponding occupied indices on that axis by at least three mesh steps.]

#proof[Each square is a positive odd square. If the sum is at most $196/25$, every term is at most seven and therefore one. The only solutions of $2r-8j-3=plus.minus 1$ have $r=4j+1$ or $4j+2$. The reverse substitution gives $75<=196$. For two periods whose indices differ by at least one, the smallest index distance is $4-1=3$.]

#align(center)[
  #grid(columns:(auto,auto),gutter:22pt,align:horizon,
    table(columns:12,inset:0pt,stroke:.55pt+white,
      ..range(12*8).map(i=>{
        let k=calc.rem(i,12)
        let j=calc.floor(i/12)
        let hit=(1,2).contains(calc.rem(k,4)) and (1,2).contains(calc.rem(j,4))
        rect(fill:if hit {teal} else {tint},width:11pt,height:11pt)
      })),
    box(width:221pt)[#caption[Figure 1.][A slice through six spheres at an occupied depth. Each teal square is a blocked centre. Two complete rows or columns of fluid separate neighbours. A slice at residue 0 or 3 in depth is entirely open.]]
  )
]

== From the oracle to a pressure graph

There are $27\,648$ separate eight-cell components occupying $221\,184$ cells. In the whole grid the test is $24<=r_y<120$ with residues 1 or 2 modulo 4 in all coordinates. The vertical shift is a multiple of four. The independent GPU readback checks that formula at each cell and counts components by connectivity. Of $7\,077\,888$ stored positive face slots, $1\,050\,624$ are closed, including the three upper domain boundaries. The lower boundary is implicit.

This face count has a separate check. Along one axis a two-cell line blocks its incoming, internal and outgoing faces. There are four such lines per direction, so each isolated cube blocks 36 faces in total. The outer boundary contributes $128 dot 96+192 dot 96+192 dot 128=55\,296$ slots. None overlap the cube contributions.

#lead[Geometry error.][The mask represents $8h^3$ per sphere, just $8 / ((4 pi/3)(7/5)^3) approx 69.6%$ of the smooth volume. Perfect agreement with an integer sampling oracle can coexist with a 30.4% volume deficit. A resolved drag estimate would require a separate refinement study.]

#linebreak-section(4)[What was timed]

One thread per pressure cell writes a single RG16Float texture. The enumeration kernel has a precomputed centre and radius for each sphere. It takes the minimum squared distance minus squared radius over the complete list without early exit, then writes a sign. The application kernel uses one group descriptor, rotates and folds the point, tests the selected primitive and writes a capped distance and object label. We compare their signs at every cell. They need not agree in distance or label.

#align(center)[#tight(table(columns:(.85fr,1.12fr,1.04fr,1.2fr,1fr),
  [Spheres],[Occupied cells],[Address (µs)],[Scan (µs)],[Paired ratio],
  [288],[87,552],[144.59],[1,121.08],[9.81],
  [27,648],[221,184],[103.47],[119,690.71],[1,149.92],
))]
#caption[Table 1.][Median GPU time per dispatch and median of the seven within-pair ratios on one Apple M4 Max. The last column is computed from paired samples. Each row uses 2,359,296 cells. There were zero sign disagreements for both rows.]

#align(center)[#block(width:400pt)[
#for (j,v) in (889.03,1149.92,1190.07,782.47,1171.26,813.97,1171.02).enumerate(){
  grid(columns:(36pt, 291pt, 52pt),gutter:7pt,align:horizon,
    mini("Pair "+str(j+1)), rect(width:286pt*v/1200,height:6pt,fill:if j==3 {rust} else {teal}),align(right,mini(str(v))))
  std.v(1.4pt)
}
]]
#caption[Figure 2.][Every scan-to-address time ratio in the dense case. The slowest relative result (rust) is 782.47. Pair numbers follow dispatch order.]

#slot[Protocol.][Each method first produces a warm-up mask for comparison. The order is then alternated. For the short address kernel we divide a command buffer interval by 50 dispatches, while the scan uses one dispatch per buffer. GPU timestamps include corresponding device overheads. This asymmetry can favour addressing. Neither host preparation, frame display, pressure correction nor readback enters the table. The 288-sphere group uses $12 times 4 times 6$ spheres, pitch $12h$ and radius $4.2h$.]

#slot[Interpretation.][The scan uses work proportional to the copy count. Addressing uses constant work per group for three axes, with one exact-arithmetic guard common to all copies. Multiple independent groups still require a loop. The scan is an elementary control. Spatial trees, cell lists, analytic coordinate reductions and optimized moving-body schemes are outside this timing comparison. In a static experiment the initial mask is reused and construction may be only a small part of the run.

== What would falsify the implementation test?

A single mask disagreement fails the benchmark, independently of the time ratio. The check also tests the occupied count and, in the flow run, every conductance against the corresponding pair of wet cells. A change in component count is detected at initialization. These checks would not detect a common off-grid surface bias. In particular, even a correct pressure mask need not imply a correct force on a smooth body.]

#linebreak-section(5)[Does the geometry change the flow?]

We drive a buoyant smoke source at 60 ticks per simulation second, with $192 times 128 times 96$ pressure cells and a $240 times 160 times 120$ passive dye grid. The problem uses constant-density projection, slip walls and zero normal velocity on closed faces. The positive-face graph supplies the fine pressure stencil. A coarse conductance averages the four fine faces crossing a coarse face. A semi-Lagrangian backtrace near walls visits intersected voxels in order. Its interpolation donors must be face-connected locally to the arrival stencil's anchor.

#slot[Integrity.][We read the predicted and projected faces, pressure, masks and both dyes at tick 1, every 30 ticks and at the endpoint. Nonzero values on closed velocity faces and dye inside blocked cells fail the check. A sealed horizontal partition has zero passive dye above $y=0.58$ in all recorded samples through tick 240. The no-source control stays at rest.]

#slot[Effect.][Moving a sphere away from the centre to $(0.56,0.40,0.22)$ narrows the plume. At tick 240 the passive dye weighted root mean square of $sqrt(x^2+z^2)$ in $0.24<y<0.50$ falls from 0.21528 to 0.09559. For an imported vane and its reflected voxel field, measure
$ S=frac(sum_i d_i (z_i u_i-x_i w_i),sum_i d_i), $
using active dye $d$, face-averaged velocity and the band $0.49 <= y <= 0.65$, $x^2+z^2<=0.09$. At all eight samples from tick 90 through 300, $S$ is negative for the original and positive for its reflection. Final values are $-0.001803$ and $+0.001996$. The unequal magnitudes are measured outcomes. This statistic is sensitive to orientation, and is neither a torque nor a validation against experiments.]

#slot[Projection check.][Each binary16 face velocity is an integer multiple of $2^(-24)$. We scale all stored face values by $2^24$ and accumulate squared velocities and squared divergence in wide integers. At sampled nonzero loads the divergence norm must decrease. The stored velocity energy must never increase at these samples. These comparisons concern the predicted and written fields. The exact projected field at the same load poses a separate comparison problem.]

== Verification and scope

The directory `records/folded-wall` contains the raw measurements and declaration map. Lean 4.19.0 checks 11 named theorems in `FoldedWall`. The executable test compares the dense pressure mask independently of the address code. The static wall experiments cannot establish behaviour of free bodies. Geometry changes clear newly solid cells without modelling their displacement of fluid. The pressure and dye grids can resolve different details. A formal error estimate for the full simulation remains open.

== References
#tight[
#ref(1)[Mercury. #link("https://mercury.sexy/hg_sdf/")[hg_sdf]. Finite repetition function `pModInterval1`.]
#ref(2)[J. C. Hart. #link("https://graphics.stanford.edu/courses/cs348b-20-spring-content/uploads/hart.pdf")[Sphere tracing]. The Visual Computer 12 (1996), 527–545.]
#ref(3)[A. McAdams, E. Sifakis and J. Teran. #link("https://graphics.cs.wisc.edu/Papers/2010/MST10/")[A parallel multigrid Poisson solver for fluids simulation on large grids]. SCA (2010).]
]
