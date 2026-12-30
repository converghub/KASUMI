import ImpactDiffuseFrontShearTable

/-!
A bounded-variation estimate in physical lateral position. It is uniform over the entire real
line and independent of any higher derivative bounds on the unknown material. The reference
heating scale factors out.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real

variable (D : Regime) (G : Plane → ℝ)

def variationControl (y : ℝ) := frontHeat D G y - 2*D.heating*fraction y

theorem fraction_decreasing : StrictAnti fraction :=
  fun _ _ h => mul_lt_mul_of_pos_left (decreasing h) (by norm_num)

variable {D G} (hg : Common D.toMedium G)

include hg in
theorem regular_heat : Continuous (frontHeat D G) := by
  have hc : Continuous ((G - energy D) ∘ hiddenState D) := by
    refine ContinuousOn.comp_continuous ?_ (hidden_continuous D) (fun y => (unseen D y).1)
    · apply ContinuousOn.sub
      · intro p hp
        exact ((hg D rfl ⟨rest,rest⟩).unsheared.accounts.1.1.stable p hp).1.smooth.continuousAt.continuousWithinAt
      exact fun p hp => (DiffuseFront.regular D p hp).continuousAt.continuousWithinAt
  exact continuous_const.sub (continuous_const.mul hc)

include hg in
theorem controlled_heat (a b : ℝ) (hab : a ≤ b) :
    |frontHeat D G b - frontHeat D G a| ≤ variationControl D G b - variationControl D G a := by
  have hf := mul_le_mul_of_nonneg_left (fraction_decreasing.antitone hab) D.heat_pos.le
  have he := mul_le_mul_of_nonneg_left
    ((growing hg).monotone ((ent_anti D).antitone hab)) D.heat_pos.le
  rw [variationControl,variationControl,caloric_path hg a,caloric_path hg b,abs_le]
  constructor <;> linarith only [hf,he]

include hg in
theorem variation_budget (a b : ℝ) (hab : a < b) :
    variationControl D G b - variationControl D G a < D.heating * (1/4+log 2) := by
  have hs := (ent_anti D) hab
  have ht : ent D false a < stopEntropy D := sub_pos.mp (width_pos D a)
  have hz : temperature D G (ent D false a) < 1 :=
    (increasing_temperature hg ht).trans_eq (temp_anchor hg)
  have hd : ent D false a - ent D false b < log 2 := by
    have hl : log 4 = 2*log 2 := by
      rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
      ring
    have h₁ := (width_bounds D a).1
    have h₂ := (width_bounds D b).2
    rw [width] at h₁ h₂
    linarith only [hl,h₁,h₂]
  have he := (energy_step hg hs).2.trans
    ((mul_lt_of_lt_one_right (sub_pos.mpr hs) hz).trans hd)
  have hf : fraction a - fraction b < 1/4 := by
    linarith only [(fraction_range a).2,(fraction_range b).1]
  rw [variationControl,variationControl,caloric_path hg a,caloric_path hg b]
  linarith only [mul_lt_mul_of_pos_left he D.heat_pos,mul_lt_mul_of_pos_left hf D.heat_pos]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.fraction_decreasing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.regular_heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.controlled_heat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.variation_budget
