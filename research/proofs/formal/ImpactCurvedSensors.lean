import ImpactCurvedProjection
import ImpactCurvedPerturb

/-! A finite collection of arbitrary integrable weights and exact point
samples still misses any prescribed change in a transverse derivative. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (S : Finset ℝ) {w : Vec → ℝ}

theorem sensor_able (hw : Integrable w volume) (u : changes S) :
    Integrable (fun a : Vec => u.val (a 1) * w a) volume :=
  hw.bdd_mul (u.val.continuous.comp (continuous_apply _)).aestronglyMeasurable
    ⟨‖u‖,fun a => norm_change S u (a 1)⟩

def sensor (hw : Integrable w volume) : changes S →ₗ[ℝ] ℝ where
  toFun u := ∫ a : Vec, u.val (a 1) * w a
  map_add' u v := by
    change (∫ a : Vec, (u.val (a 1) + v.val (a 1)) * w a) = _
    simp only [add_mul]
    exact integral_add (sensor_able S hw u) (sensor_able S hw v)
  map_smul' b u := by
    change (∫ a : Vec, b * u.val (a 1) * w a) = b * _
    simp only [mul_assoc,integral_const_mul]

theorem sensor_continuous (hw : Integrable w volume) : Continuous (sensor S hw) := by
  have h (u : changes S) : ‖sensor S hw u‖ ≤ (∫ a, ‖w a‖) * ‖u‖ := by
    rw [←integral_mul_const]
    apply norm_integral_le_of_norm_le (hw.norm.mul_const ‖u‖)
    refine Eventually.of_forall fun a => ?_
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_change S u _) (norm_nonneg _)
  exact AddMonoidHomClass.continuous_of_bound (sensor S hw) _ h

theorem invisible_change {ι : Type} [Fintype ι] (W : ι → Vec → ℝ)
    (hw : ∀ i, Integrable (W i) volume) (y d ε : ℝ) (he : 0 < ε) :
    ∃ u : changes S, (∀ i, (∫ a : Vec, u.val (a 1) * W i a) = 0) ∧
      slopeAt S y u = d ∧ ‖u‖ < ε := by
  let A : changes S →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i => sensor S (hw i))
  have ha : Continuous A := continuous_pi fun i => sensor_continuous S (hw i)
  obtain ⟨u,h,h₁,h₂⟩ := invisible_unit (B := ↥(changes S)) (Y := ι → ℝ) A ha (slopeAt S y) (slope_unit S y) d ε he
  exact ⟨u,fun i => congrFun h i,h₁,h₂⟩

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.sensor_able
#print axioms Kasumi.Impact.Atlas.Curved.sensor_continuous
#print axioms Kasumi.Impact.Atlas.Curved.invisible_change
