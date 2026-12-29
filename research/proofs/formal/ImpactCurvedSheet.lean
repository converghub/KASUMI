import ImpactCurvedVorticity

/-! Distributional transverse derivatives of the actual axial velocity.
The moving plane adds no transverse jump. The curved contact contributes
its velocity difference multiplied by the graph co-normal. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def axial (m : Flow.State Unit) (x : X) := (m.phase ()).v x 0
def velocity := bulk (mesh H f g p D) axial
def componentFlux (j : Slot) (m : Flow.State Unit) : Current :=
  fun k => if k = j then axial m else 0
def slipTrace (a : Vec) := sheetJump H f g p D (atSide p D (face (wall H) a)) (a 2)

theorem smooth_component (j : Slot) : Smooth (mesh H f g p D) (componentFlux j) := by
  refine regions H f g p D (fun u s k => ?_)
  rw [componentFlux]
  split
  · exact velocity_smooth u p s D 0
  exact contDiff_const

theorem component_density (j : Slot) (m : Flow.State Unit) (x : X) :
    density (componentFlux j) m x = dx j (axial m) x := by
  unfold density divergence
  rw [Finset.sum_eq_single j]
  · simp [componentFlux]
  · intro k _ hk
    simp [componentFlux,hk,dx]
  simp

theorem component_normal (j : Slot) (r : Graph) (m : Flow.State Unit) (x : X) :
    normal (componentFlux j) r m x = axial m x * dx j (level r) x := by
  simp [normal,componentFlux,Wedge.work,ite_apply,ite_mul]

theorem component_test (j : Slot) (φ : Scalar) :
    Wedge.work φ (readout (mesh H f g p D) (componentFlux j)) =
      fun x => velocity H f g p D x * dx j φ x := by
  funext x
  simp [Wedge.work,readout,componentFlux,velocity,bulk,ite_apply,ite_mul]

theorem component_jump (j : Slot) (e : Flow.Face Unit) :
    jump (componentFlux j) e =
      (axial e.r (point e) - axial e.l (point e)) * dx j (level e.g) (point e) := by
  rw [jump,component_normal,component_normal,sub_mul]

theorem wave_jump (j : Slot) (hj : j = 2 ∨ j = 3) (a : Vec) :
    jump (componentFlux j) (waveEdge f p D a) = 0 := by
  rw [component_jump]
  have h : (waveEdge f p D a).g = shock D := rfl
  rw [h]
  rcases hj with rfl|rfl <;> simp +decide [shock_dx,basis,Pi.single_apply]

theorem wall_jump (j : Slot) (a : Vec) :
    jump (componentFlux j) (wallEdge H f g p D a) =
      slipTrace H f g p D a * dx j (level (wall H)) (face (wall H) a) := by
  rw [component_jump]
  congr 1
  change axial (near (wall H) 1 (wave g p D) a) (face (wall H) a) -
    axial (near (wall H) (-1) (wave f p D) a) (face (wall H) a) = _
  rw [adjacent_wave,adjacent_wave,slipTrace,jump_formula,wall_face]
  simp [axial,region,Crossing.branch,Crossing.speed,Crossing.ν,mul_sub]

theorem component_surface (j : Slot) (hj : j = 2 ∨ j = 3) (φ : Scalar) :
    surface (mesh H f g p D) (jump (componentFlux j)) φ =
      area (wall H) (fun a => slipTrace H f g p D a * dx j (level (wall H)) (face (wall H) a)) φ := by
  have w (u : Profile) (ψ : Scalar) :
      surface (wave u p D) (jump (componentFlux j)) ψ = 0 := by
    rw [wave,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
    change area (shock D) (fun a => jump (componentFlux j) (waveEdge u p D a)) ψ = 0
    simp [area,wave_jump u p D j hj]
  rw [mesh,surface_split,w,w,zero_add,zero_add]
  exact congrArg (fun r => area (wall H) r φ) (funext (wall_jump H f g p D j))

theorem transverse_weak (j : Slot) (hj : j = 2 ∨ j = 3) {φ : Scalar} (hp : Test φ) :
    (∫ x, velocity H f g p D x * dx j φ x) +
      (volumeTerm (bulk (mesh H f g p D) (density (componentFlux j))) φ +
       area (wall H) (fun a => slipTrace H f g p D a * dx j (level (wall H)) (face (wall H) a)) φ) =
      0 := by
  have h := smooth_component H f g p D j
  have he := (global_weak h).equation φ hp
  rwa [component_test,decompose (density_nice h) _ (nice hp.smooth.continuous) hp.cpt,
    component_surface H f g p D j hj] at he

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.smooth_component
#print axioms Kasumi.Impact.Atlas.Curved.component_density
#print axioms Kasumi.Impact.Atlas.Curved.component_normal
#print axioms Kasumi.Impact.Atlas.Curved.component_test
#print axioms Kasumi.Impact.Atlas.Curved.component_jump
#print axioms Kasumi.Impact.Atlas.Curved.wave_jump
#print axioms Kasumi.Impact.Atlas.Curved.wall_jump
#print axioms Kasumi.Impact.Atlas.Curved.component_surface
#print axioms Kasumi.Impact.Atlas.Curved.transverse_weak
