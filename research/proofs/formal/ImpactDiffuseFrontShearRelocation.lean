import ImpactDiffuseFrontShearRecovery

/-!
For a fixed material and relative Mach number, changing laboratory speed translates a
calorimeter in the axial direction by the relative travel distance. No law-dependent
correction occurs in the detector transform.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D E : Regime) (P : Waves) (G : Plane → ℝ)

open Calorimetry

def shift (v : ℝ) (x : X) : X := ![x 0,x 1+v*x 0,x 2,x 3]

theorem shift_continuous (v : ℝ) : Continuous (shift v) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply (0:Slot)
  · exact (continuous_apply (1:Slot)).add (continuous_const.mul (continuous_apply (0:Slot)))
  · exact continuous_apply (2:Slot)
  exact continuous_apply (3:Slot)

theorem shift_inverse (v : ℝ) (x : X) : shift (-v) (shift v x) = x := by
  funext i
  fin_cases i <;> simp +decide [shift]

theorem shift_finite (v : ℝ) {φ : Scalar} (h : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ shift v) := by
  apply HasCompactSupport.intro (h.image (shift_continuous (-v)))
  intro x hx
  by_contra hz
  exact hx ⟨shift v x,subset_tsupport φ hz,shift_inverse v x⟩

theorem shift_face (y : Vec) :
    shift (E.speed-D.speed) (face (Curved.shock D.speed) y) = face (Curved.shock E.speed) y := by
  rw [Curved.shock_face,Curved.shock_face]
  funext i
  fin_cases i <;> simp +decide [shift]
  ring

def relocate (s : Sensor (experiment E P)) : Sensor (DiffuseFront.experiment D) where
  φ := s.φ ∘ shift (E.speed-D.speed)
  nice := s.nice.comp (shift_continuous _)
  finite := shift_finite _ s.finite
  scope := subset_univ _
  pos := fun z => s.pos (shift (E.speed-D.speed) z)

def translate (s : Gauge (experiment E P)) : Gauge (DiffuseFront.experiment D) :=
  fun i => relocate D E P (s i)

theorem thermal_formula (φ : Scalar) :
    Calorimetry.shock (DiffuseFront.experiment D) G φ =
      ∫ y, frontHeat D G (y 1) * φ (face (Curved.shock D.speed) y) := by
  change surface (DiffuseFront.mesh D) (Flow.front (loads (DiffuseFront.experiment D) G)) φ = _
  rw [DiffuseFront.mesh,surface_split,surface_leaf,surface_leaf,zero_add,zero_add,area]
  have h (y : Vec) : Flow.front (loads (DiffuseFront.experiment D) G) (faceAt D y) =
      frontHeat D G (y 1) := by
    rw [Flow.front,Fintype.sum_unique]
    exact (loads_at D G y).2
  unfold faceAt at h
  simp only [Function.comp_def,h]

theorem same_heat (hw : D.toMedium = E.toMedium) (hm : D.mach = E.mach) :
    frontHeat D G = frontHeat E G := by
  cases D
  cases E
  cases hw
  cases hm
  rfl

theorem relocate_heat (hw : D.toMedium = E.toMedium) (hm : D.mach = E.mach)
    (s : Sensor (experiment E P)) :
    Calorimetry.shock (DiffuseFront.experiment D) G (relocate D E P s).φ =
      Calorimetry.shock (experiment E P) G s.φ := by
  rw [heat_same,thermal_formula,thermal_formula,same_heat D E G hw hm]
  simp only [relocate,Function.comp_apply,shift_face]

theorem translate_display (hw : D.toMedium = E.toMedium) (hm : D.mach = E.mach)
    (s : Gauge (experiment E P)) : display (translate D E P s) G = display s G := by
  simp only [display,translate,relocate_heat D E P G hw hm]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shift_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shift_inverse
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shift_finite
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shift_face
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.thermal_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.same_heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.relocate_heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.translate_display
