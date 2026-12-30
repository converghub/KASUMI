import ImpactTrackingLensApp

/-! Exact equivalence of the travelling arc solution and a Galilean image of the stationary-front solution. This includes the phase labels and values on graph intersections. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


def rest (r : Rig) : Rig := {r with D := 0}

theorem rest_shock :
    Boost.graph (travel r) (shock (rest r).D) = shock r.D := by
  simp only [Boost.graph,Curved.shock,rest,zero_mul,zero_add]
  rfl

theorem rest_plane (a : ℝ) : Boost.graph (travel r) (Rail.plane a) = Rail.plane a := by
  have h : (Fin.cases 0 (travel r) (2:Slot) : ℝ) = 0 := rfl
  simp only [Rail.plane,Curved.wall,Boost.graph,h,zero_mul,add_zero]

theorem rest_graph : Boost.graph (travel r) (Rim.graph c) = Rim.graph c := by
  change (⟨2,fun y => height c.R (Boost.chart (travel r) 2 y 2) +
    (0:ℝ) * y 0,_⟩ : Graph) = _
  simp only [seam_chart,Matrix.cons_val,zero_mul,add_zero]
  rfl

theorem rest_v (u : ℝ) :
    (fun k => (u + (rest r).D) * Crossing.ν k) + travel r =
      fun k => (u+r.D) * Crossing.ν k := by
  funext k
  fin_cases k <;> simp [rest,Crossing.ν,travel]

theorem rest_gas (s : Crossing.Side) :
    Boost.body (travel r) (Crossing.branch f r.p s (rest r).D) =
      Crossing.branch f r.p s r.D := by
  have h (x : X) : Boost.pull (travel r) x 2 = x 2 := (pull_lab r x).2.2.1
  simp only [Boost.body,Crossing.branch,Function.comp_def,Crossing.temp,Crossing.density,
    Crossing.speed,Crossing.slope,h,Boost.pull_time,rest_v]
  rfl

theorem rest_offset (s : Crossing.Side) :
    Boost.body (travel r) (Offset.branch (Rim.gap c) f r.p s (rest r).D) =
      Offset.branch (Rim.gap c) f r.p s r.D := by
  have h (x : X) : Boost.pull (travel r) x 2 = x 2 := (pull_lab r x).2.2.1
  simp only [Boost.body,Offset.branch,Crossing.branch,Function.comp_def,Crossing.temp,
    Crossing.density,Crossing.speed,Crossing.slope,h,Boost.pull_time,rest_v]
  rfl

theorem rest_axial (u : ℝ) :
    axial (Rail.speed (rest r) j) u + travel r = axial (Rail.speed r j) u := by
  funext k
  fin_cases k <;> cases j <;> simp [axial,travel,Rail.speed,Rail.initial,rest] <;> ring

theorem rest_body (a : Fluid) (J : ℝ) (b i : Bool) :
    Boost.body (travel r) (Rail.body r.d a (Rail.speed (rest r) j) J b i) =
      Rail.body r.d a (Rail.speed r j) J b i := by
  have h (x : X) : Boost.pull (travel r) x 2 = x 2 := (pull_lab r x).2.2.1
  simp only [Boost.body,Rail.body,Function.comp_def,Rail.factor,Rail.shearSpeed,Rail.angle,
    Rail.exported,Rail.visc,Rail.production,h,Boost.pull_time,rest_axial]

theorem rest_layers (b : Bool) :
    Boost.state (travel r) (Rail.layers (rest r) b j) = Rail.layers r b j := by
  change Boost.state _ (Rail.pair r.d (Rail.phase r b j) (Rail.speed (rest r) j)
    (Rail.stretchJ r j) b) = _
  simp only [Boost.state,Rail.layers,Rail.pair,rest_body,Rail.exchange,Function.comp_def,
    Boost.pull_time]

theorem rest_air :
    Boost.state (travel r) (Rail.air (rest r) j f) = Rail.air r j f := by
  change Boost.state _ (Film.mirror (Crossing.branch f r.p (Rail.sideState r j) (rest r).D)) = _
  simp only [Boost.state,Rail.air,Film.mirror,rest_gas,Function.comp_def]

theorem rest_liquid :
    Boost.state (travel r) (Rim.liquid (rest r) f c j) = Rim.liquid r f c j := by
  change Boost.state _ (Film.mirror
    (Offset.branch (Rim.gap c) f r.p (Rail.sideState r j) (rest r).D)) = _
  simp only [Boost.state,Rim.liquid,Offset.region,Film.mirror,rest_offset,Function.comp_def]

theorem rest_mesh :
    Boost.mesh (travel r) (Rim.mesh (rest r) f c) = Rim.mesh r f c := by
  simp only [Rim.mesh,Rim.stack,Rim.lower,Rail.top,Boost.mesh,
    rest_shock,rest_plane,rest_graph,rest_air,rest_liquid,rest_layers]

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_shock
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_plane
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_graph
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_v
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_gas
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_offset
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_axial
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_body
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_layers
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_air
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_liquid
#print axioms Kasumi.Impact.Atlas.TrackingLens.rest_mesh
