import ImpactAppMaterialInput
import ImpactAppMaterialBox

/-! Exact values underlying the two choices of reinforcement. Only the designed weight comes with the explicit full-window margins. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

variable (z : Inputs)

def initialPressure := 1 / z.gamma + z.offset

def design := Armour.rationalBounds z.stiffness z.nu z.alpha (initialPressure z)
  z.density z.materialGamma

def joint := Reinforced.rationalJoint z.stiffness z.nu z.alpha (initialPressure z)
  z.density z.materialGamma z.capacity

def limit := z.nu / z.stiffness

def originalTime :=
  let j := (z.materialGamma - 1) / (z.materialGamma + 1)
  min (limit z) (min (j^2 / (10*z.alpha))
    (initialPressure z * z.density⁻¹ / (10*z.stiffness*z.alpha)))

def durationBound := if z.certified then limit z else originalTime z
def coefficient := if z.certified then (design z).1 else 1
def transverse := 2 * coefficient z * z.stiffness

variable {z}

theorem pressure (h : Legal z) :
    ((rig h).material true).P = (initialPressure z : ℝ) := by
  change 1 / (z.gamma:ℝ) + z.offset = _
  simp [initialPressure]

theorem design_spec (h : Legal z) :
    ((design z).1:ℝ) = Reinforced.weight (rig h) ∧
    ((design z).2:ℝ) = Reinforced.margin (rig h) ∧
    (joint z:ℝ) = Reinforced.mixedMargin (rig h) := by
  let r := rig h
  have hw := Armour.rational_bounds_spec r.d (r.material true) z.stiffness z.nu
    z.alpha (initialPressure z) z.density z.materialGamma rfl rfl rfl (pressure h) rfl rfl
  exact ⟨hw.1,hw.2,Reinforced.rational_joint_spec r.d (r.material true) z.stiffness z.nu
    z.alpha (initialPressure z) z.density z.materialGamma z.capacity rfl rfl rfl
      (pressure h) rfl rfl rfl⟩

theorem times (h : Legal z) :
    (limit z:ℝ) = Reinforced.window (rig h) ∧
    (originalTime z:ℝ) = horizon (rig h) := by
  have hl : (limit z:ℝ) = Reinforced.window (rig h) := by
    rw [limit,Rat.cast_div]
    rfl
  refine ⟨hl,?_⟩
  unfold originalTime
  simp only [Rat.cast_min,hl,Rat.cast_div,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,
    Rat.cast_sub,Rat.cast_one,Rat.cast_add,Rat.cast_ofNat,←pressure h]
  rfl

theorem moving_sample (h : Legal z) :
    Rim.Sample (rig h) (vessel h.2.2.2) (tracking (rig h) (vessel h.2.2.2) z.length)
      0 z.duration := by
  apply moving
  · exact_mod_cast h.2.2.2.2.2.1
  · exact_mod_cast h.2.2.2.2.2.2.1
  change _ ≤ Reinforced.window (rig h)
  rw [← (times h).1]
  exact_mod_cast h.2.2.2.2.2.2.2.1

theorem reached (h : Legal z) :
    z.duration ≤ durationBound z ↔
      (z.duration:ℝ) ≤ if z.certified then Reinforced.window (rig h) else horizon (rig h) := by
  rw [← (times h).1,← (times h).2,durationBound]
  split <;> norm_cast

theorem positive (h : Legal z) :
    0 < (design z).1 ∧ 0 < (design z).2 ∧ 0 < joint z := by
  obtain ⟨hw,hm,hj⟩ := design_spec h
  rw [← Rat.cast_pos (K := ℝ) (q := (design z).1),
      ← Rat.cast_pos (K := ℝ) (q := (design z).2),
      ← Rat.cast_pos (K := ℝ) (q := joint z),hw,hm,hj]
  exact ⟨Reinforced.weight_pos _,Reinforced.margin_pos _,Reinforced.mixed_margin_pos _⟩

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.pressure
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.design_spec
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.times
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.moving_sample
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.reached
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.positive
