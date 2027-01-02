# KASUMI · 霞

[日本語の案内](README.ja.md) · [Smoke experiments](kasumi-vector/README.md) · [Water impact](kasumi-crown/README.md) · [Air film](kasumi-crown-air/README.md) · [CAE](kasumi-cae/README.md) · [Research papers and Lean proofs](research/README.md)

Move a heater through a glass chamber and watch the hot plume roll into vortices. Then slow down a falling water drop, step through the impact and see what changes when the air under it can compress.

KASUMI is a collection of interactive fluid simulations and rendering experiments for Apple silicon. The repository includes the C++20, Objective-C++ and Metal code, numerical experiments, measurement traces and the scripts used to check them.

![KASUMI Prism renders blue smoke rising from an amber ring inside a glass chamber.](docs/prism.jpg)

*Prism, the optical reference for the smoke experiments.*

## Measure forces, heat and pressure

Run `make cae` and `open output/Kasumi-CAE.app` on Apple silicon with Xcode, the Metal toolchain and uv. [KASUMI CAE](kasumi-cae/README.md) imports a section or a single solid, runs a mesh study, and saves fields, checks and replayable projection data. Use the 精密解析 link for curved three-phase flow and heating bounds. Both views share saved runs. The seven workspaces cover steady loads, duct losses, heat transport, free surfaces, shocks, layered impact and curved three-phase flow. [WP 19](research/output/pdf/force-write.pdf) shows why a smaller flux error can still spoil the last bit of a frozen force contribution. [WP 20](research/output/pdf/simplex.pdf) bounds inward flow through curved outlets after an exact discrete pressure correction. Model and mesh errors remain open.

## Separate heating from numerical error

[Compare retained and omitted deformation modes](research/records/spatial_result/spatial.html). A three-phase cube can balance energy to within 10⁻¹² and still miss a velocity gradient by more than 9.03 × 10⁻¹⁰. [Sections 117–128](research/output/pdf/free_result.pdf#page=117) prove uniform Galerkin convergence on regular intervals of the material model and explain how to check a computed curve against its infinite-dimensional dynamics. [Model, assumptions and replay](research/records/spatial_result/README.md).

[Inspect a three-dimensional material calculation](research/records/free_result/affine.html). In a cube with water, gas and a deforming solid, a common state error bound leaves two heat readings overlapping. Separate bounds on the rates resolve all ten pairwise comparisons at the final time. [Sections 105–116](research/output/pdf/free_result.pdf#page=105) give a [continuation criterion](research/examples/free_result.lean#L702) for the material test law and a reference-free numerical enclosure for nine affine modes. [Run it with a labelled tetrahedral mesh](kasumi-cae/README.md#三次元の材料変形と熱量の誤差を調べる). Save the HTML file to use the controls offline.

[Infer compression from the time when two heat readings agree](research/records/free_result/rebound.html). In a matched cylinder the time determines the fractional volume reduction on every radial mesh. Other motions can give several agreement times. For a family of equally heated particles the [sharp maximum is $2n-1$](research/examples/medium_rv_capacity.lean#L9) for $n$ particles. [Sections 93–104](research/output/pdf/free_result.pdf#page=93) give the proofs and a separate pressure-pulse study with 8 to 256 gas cells. Save the HTML file and open it locally.

[Why measuring gas heat at the end can reverse the result](research/output/pdf/free_result.pdf#page=87). A material first-law identity explains the sign change. [The two pulse experiments](research/records/free_result/feedback.html) show time error bounds with and without linear interpolation. [The mesh convergence theorem](research/examples/free_result.lean#L595) covers an expanding cylinder under a matched load. [The shock theorem](research/examples/free_result.lean#L636) concerns a separate planar layer.

[Compare compression and release inside a deforming tube](research/records/free_result/feedback.html). An imposed exterior pressure drives a finite radial gas grid and two continuous annuli. [Lean proves a unique forward state trajectory](research/examples/free_result.lean#L555) for any positive finite cell count and continuously differentiable pressure history. For a single pulse, [Sections 74–80](research/output/pdf/free_result.pdf#page=74) bound the interface radius and five accumulated heats without a reference solution. The gas contribution here is bulk viscosity. The gas continuum limit for these pulses remains open.

[Explore a cylindrical shock and a sheared elastic tube](research/records/free_result/annulus.html). The example separates five heating rates, shows how a stress probe's position affects their recovery, and includes a [Lean comparison of nine stored readings](research/examples/free_result.lean#L533). The five absolute heating-rate errors sum to at most 5.6 × 10⁻¹² for the Mach-two snapshot. The [paper, Sections 64–73](research/output/pdf/free_result.pdf#page=64), specifies the symmetry, loading and measurement assumptions.

[Inspect an accelerating shock, a liquid layer and a deforming elastic bar](research/records/free_result/driven.html). [Sections 55–63](research/output/pdf/free_result.pdf#page=55) construct a matched planar similarity solution for each incident normal Mach number above one. At Mach two, [Lean bounds](research/examples/free_result.lean#L476) the absolute error in the saved liquid position by $8.1 × 10^{-10}$ at unit time. The five heat entries are shock conversion and four known bar losses. Mechanical observations of the bar alone cannot determine its four separate losses. [Run the example](kasumi-cae/README.md#加速する衝撃波と棒を調べる).

[Inspect a compressing lake and five heat histories](research/records/free_result/swell.html). In this material model the local volume ratio varies while total volume stays constant. At initial compression Mach 2 the ratio stays above 0.566987 for all time. [Sections 46–54](research/output/pdf/free_result.pdf#page=46) give the proof, coarse error bounds on a rounded CAE snapshot and a separate Euler shock solution with vorticity transmission.

[Compare a pulse with and without transverse fluid motion](research/records/free_result/mixed.html). At initial compression Mach 2 the five cumulative heat intervals separate by the end of the experiment. [Sections 36–45](research/output/pdf/free_result.pdf#page=36) classify admissible loads and prove global motion with ordinary mass for a class of volume-preserving material maps. The example drives infinitely many strips through a shared amplitude. The numerical replay checks the field bounds outside Lean. The compression is applied at an inlet.

[Compare the same release at four inertia weights](research/records/free_result/duo.html). With translation and shear, ordinary mass sends the center up and the edges down. Sufficient added inertia reverses the center. [Sections 29–35](research/output/pdf/free_result.pdf#page=29) give the solvability criterion for smooth modes and test five cumulative losses against the energy discrepancy at 64 observations.

[Release a sheared solid under water](research/records/free_result/medium.html) and compare the surface with a zero-rigidity control. [Sections 23–28](research/output/pdf/free_result.pdf#page=23) prove a continuation criterion for a continuum with regularized inertia. The example tracks one mode through 512 time intervals with an independent rational check.

[Explore a deforming three-dimensional tank](research/records/free_result/sweep.html) with a rotating gas, a moving water surface and a compressive inlet. Switch off solid shear or thermal feedback and compare five losses and time-step sensitivity. [Sections 17–22](research/output/pdf/free_result.pdf#page=17) prove existence, uniqueness and field enclosures for the prescribed discrete updates.

[Follow a shock through water and gas](research/records/reaction_result/echo.html) with and without a heat-driven stress source inside a solid. The [paper](research/output/pdf/reaction_result.pdf#page=48) derives the front from the jump conditions, bounds displacement errors at every material label and compares five heat contributions in a planar column.

[Try a surface reading](research/records/reaction_result/thermal.html#order) in a planar three-layer release. Allowing heat to do additional pressure work reverses the ordering of two surface positions. The [paper](research/output/pdf/reaction_result.pdf#page=45) derives a uniform separation and bounds errors in the motion and five heat channels for this reduced model.

The [curved three-phase example](kasumi-cae/README.md#三相衝撃と測定の復元) combines a sheared shock, surface tension and solid deformation. Export two integrated heats and three comparison runs. From their CSV alone, recover five physical heats and the signed space, time and iteration errors of this comparison method. [WP 40](research/output/pdf/hull.pdf) bounds each estimate after export and gives lower bounds from indistinguishable experiments. [WP 41](research/output/pdf/adaptive.pdf) determines when five measurements achieve the same worst-case error as a complete table of grids. These results concern a [specified class of solutions](research/output/pdf/realization.pdf). They give no general field-error bound for imported geometries.

[WP 42](research/output/pdf/general.pdf) proves [constituent balances on moving partitions](research/examples/general_mask.lean#L980). Even when [axial drag connects all eleven constituents](research/examples/general_link.lean#L754), identical aggregate currents can conceal different fluid and solid heating. In the [interactive example](research/examples/general.html), vary sensor placement and noise to see the largest unresolved difference and the exact minimax error for this family. The [recovery tool](research/examples/general_report.py) generates a Lean certificate for estimates that match a measured total, given input intervals and their sum uncertainty.

[WP 43](research/output/pdf/evolve.pdf) gives an exact initial-data criterion for uniqueness in a three-constituent thermal model. Its [grid tool](research/examples/evolve.py) and [Lean verifier](research/verify_evolve.py) bound the energy and exchange errors at every point of a shearing material domain. In a [separate model](research/examples/evolve_feedback.lean#L596), the moving boundary affects velocity. For a class of initial shapes, position, velocity and interface errors stay below 1/2000 in dimensionless units. [Assumptions and reproduction](research/records/evolve/README.md) explain why this bound cannot be applied directly to general CAE output.

[WP 44](research/output/pdf/kinetic.pdf) shows how a single isolated point can change the force on a moving body without contributing to a volume integral. In this three-dimensional pressureless model, measuring distance to the boundary of the volume support gives [unique motion on that support](research/examples/kinetic.lean#L547). The [box query](research/examples/kinetic.py) uses a dimensionless error bound of 1/23,000,000 and leaves uncertain phase labels undecided. [Proofs and reproduction](research/records/kinetic/README.md) explain the assumptions.

[WP 45](research/records/euler/README.md) recovers three-dimensional pressureless shear motion from mass and momentum balances and an energy inequality. Its momentum error bound includes regions where the predicted and actual phases occupy different sets. [WP 46](research/records/exchange/README.md) constructs two solutions of all 51 equations with the same heat exchange law, initial data and wall values while holding mechanics fixed. It gives sharp energy and power intervals for a class of exchange laws. An [exact arithmetic example](research/examples/exchange.py) compares the residual with the energy error.

[WP 47](research/records/validation/README.md) proves [sufficient conditions](research/examples/validation.lean#L1060) for a locally unique solution near a computed field. Bounds for displaced jumps, bulk field errors, five heating terms and three numerical differences apply to the same solution. The proof requires stability and equation estimates throughout a parameter ball.

[WP 48](research/records/onset/README.md) exhibits two solutions with the same initial and lateral data and five heat integrals, positive temperatures and strictly positive entropy production. In this family with prescribed mechanics, a terminal entropy field determines the thermal history. We prove the [optimal worst-case error](research/examples/onset.lean#L370) for noisy observations.

[WP 49](research/records/drive_report/README.md) recovers a planar shock from uncertain pressure and heating data. In one three-dimensional box, requiring one feasible solution raises the optimal worst integrated squared pressure error from 14/3 to 49/8. The [rational calculator](research/examples/drive_window.py) checks both bounds.

[WP 50](research/records/transport_report/README.md) gives sharp joint tolerances for liquid and solid energies and exchange power in a moving-shock family. At singular exchange a numerical corner can prevent exact recovery even at zero residual. The [rational test](research/examples/transport.py) decides whether both tolerances work.

[WP 51](research/records/selection_report/README.md) classifies every continuous distributional thermal solution for fixed moving-shock mechanics. Every history is a uniform limit of uniquely solvable thermal problems, including the corner in WP 50. The same closure results from keeping the original law and requiring smooth cell extensions.

[WP 52](research/records/power_report/README.md) recovers energy and exchange power from a noisy terminal entropy field in a moving-shock family. Returning one data-consistent solution doubles both sharp tolerances. A [rational test](research/examples/power.py) decides whether the terminal budget covers all earlier times and produces a counterexample when it fails.

[WP 53](research/records/wave_report/README.md) gives simultaneous bounds on eight heat entries and eleven bulk constituents from one signal in a moving-shock family. It also finds a physical plane minimizing the worst misclassified space-time volume over all measurable predictions. A [rational solver](research/examples/wave.py) covers every time slice.

[WP 54](research/records/quad_report/README.md) evaluates five heat terms and three signed differences for the moving wave. The [rational solver](research/examples/quad.py) keeps physical centers nonnegative and bounds strength, all eight integrals and the forward field. A separate cut rule accounts for errors in a moving graph.

## Which heat measurements distinguish two flows?

[WP 24](research/output/pdf/coupled.pdf) derives five heating terms on moving domains and constructs sheared shocks that agree on every heat integral and any finite set of shock heat measurements. The incident vorticity at the midpoint can still take any value. In the [offline experiments](research/examples/coupled.html), vary the shear, add a thermometer, or connect all six phases by heat exchange. The [Lean proofs](research/proofs/formal/CoupledExchange.lean) specify the boundary fluxes needed for this family. The [interval solver](research/examples/coupled.py) and [Lean certificate generator](research/examples/coupled_certificate.py) bound the worst component error for a supplied total and bounds. [Reproduction notes in Japanese](research/records/coupled/README.md) explain the assumptions and the limits of these examples.

## Predict drag heat from sparse measurements

[WP 23](research/output/pdf/free.pdf) removes the prescribed rate catalogue. The [long-range criterion](research/examples/accumulation.lean#L310) applies even to discrete rates approaching zero. Two [65-phase shear flows](research/examples/late_pair.lean#L94) agree on two exact heat readings and every phase energy history, yet their heat gap exceeds 99.98% of the initial modal energy throughout a later time window. Explore the [interactive plot](research/examples/free.html) or [predict from irregular readings](research/examples/heat_interval.py). The [rational solver](research/examples/free_heat.py) brackets the best worst-case forecast error for a given schedule and measurement tolerances. [Reproduction notes in Japanese](research/records/free/README.md) include the assumptions.

Open the [offline experiment](research/examples/thermal.html) in a browser. Move the sample times, then add one more reading to distinguish two flows with the same initial speeds and energy histories. [WP 22](research/output/pdf/thermal.pdf) proves the exact measurement threshold for a family of Euler shear flows with known relaxation rates. The [Lean theorems](research/proofs/formal/ThermalMain.lean) and [replay instructions](research/records/thermal/README.md) cover the observation error in this model. The calculation runs independently of the CAE app.

## Place a solid in the flow

Run `make objects` and `open output/Kasumi-Objects.app`. Press **O** to inspect the objects. Drag an object to move it or hold **Shift** to change its depth. Drop an OBJ or STL file on the window to place a mesh. There are seven experiments, including 27,648 fixed spheres. The same geometry controls the pressure faces and the optical surface. A placement edit changes the fixed obstacles and clears newly covered cells.

See the [guide and checks](kasumi-vector/OBJECTS.md) and [WP 15](research/records/folded-wall/README.md) for the limitations of the voxel model.

## Run the smoke demo

Use a Mac with Apple silicon, macOS 14 or later and Xcode with the Metal toolchain. Check the compiler with `xcrun -sdk macosx -find metal`. Dual needs `uv` and Python 3.12. The first build may fetch Python packages and generates about 85 MB of lookup tables. The apps are signed locally.

```sh
git clone https://github.com/converghub/KASUMI.git
cd KASUMI
make dual
open output/Kasumi-Dual.app
```

Press **D** for a 20-second camera tour. Drag the heater, press **B** for a puff, then press **Space** to pause. Right-drag to orbit the frozen plume. **Q** switches optical quality and **⌘S** saves an 8K still.

**Why Dual?** Two pressure solves can have similar residual norms and still move the plume differently. Dual uses two precomputed directions to correct the part of the coarse pressure error that affects the rising flow above the heater. The [fixed right-hand-side comparison](kasumi-vector/replay.md) records the extra GPU cost alongside the accuracy measurements.

## Step through a water impact

![KASUMI Crown renders a translucent water rim with decorative spikes and droplets.](docs/crown.jpg)

*Crown with rim and spray effects enabled. Press A to inspect the underlying axisymmetric surface.*

The water demos also need FFmpeg on the command line and a GPU with Metal ray tracing support.

```sh
make crown-air
open kasumi-crown-air/build/Kasumi-Crown-Air.app
```

Press **Space** to pause, **→** to step one frame and **G** to cycle between compressible air, constant density and no air load. **1**, **2** and **3** change the water film thickness. The reduced air-film model estimates the pressure before contact. The spikes and detached droplets are visual effects and do not feed back into the liquid solve. The model has yet to be validated against laboratory measurements.

## Choose a build

| Command | Experiment | App location |
| --- | --- | --- |
| `make cae` | [Engineering cases and error checks](kasumi-cae/README.md) | `output/Kasumi-CAE.app` |
| `make chamber` | [Original smoke chamber](kasumi/README.md) | `output/Kasumi.app` |
| `make prism` | [Reference optics and still capture](kasumi-prism/README.md) | `output/Kasumi-Prism.app` |
| `make live` | [Real-time rendering and frame pacing](kasumi-live/README.md) | `output/Kasumi-Live.app` |
| `make vector` | [One-direction pressure correction](kasumi-vector/pressure-audit.md) | `output/Kasumi-Vector.app` |
| `make objects` | [Fixed objects and smoke](kasumi-vector/OBJECTS.md) | `output/Kasumi-Objects.app` |
| `make dual` | [Two-direction pressure correction](kasumi-vector/README.md) | `output/Kasumi-Dual.app` |
| `make crown` | [Drop impact on a thin film](kasumi-crown/README.md) | `kasumi-crown/build/Kasumi-Crown.app` |
| `make crown-air` | [Air cushioning and surface response](kasumi-crown-air/README.md) | `kasumi-crown-air/build/Kasumi-Crown-Air.app` |

## Check the results

```sh
make verify-data               # Verify saved water data and generate the HTML viewer
MTL_DEBUG_LAYER=1 make check   # Exercise the smoke and impact apps in a Mac desktop session
make cae-check                 # Check the CAE solvers, projection data and rounding choices
make fluid-check               # Run the smoke solver and tracer tests
```

The data check uses Python 3 and Make and needs no GPU. Open `kasumi-crown-air/build/Kasumi-Crown-Air.html` in a browser to compare four saved air-film histories.

The measurements in the project notes were recorded on an Apple M4 Max. A 4K video encoded at 60 fps does not establish uniform presentation on a display. See [display timing](kasumi-vector/presentation-method.md) and [image comparisons](kasumi-vector/quality-method.md) for the measurement conditions and missed frames.

The individual project notes are in Japanese. They also describe local app bundles, movies, raw field dumps and generated tables. Those products are excluded from this source distribution. [Recording and replay](kasumi-vector/RUN.md) explains how to produce the inputs for the full Vector/Dual audit. Run recording scripts in a separate checkout because some overwrite saved measurements.
