import InteractionBlindRows
import InteractionLipschitz

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}

theorem cut_diff {c x y : ℝ} (hc : cutSlope G c ∈ Icc (-1:ℝ) 1) (h : x ≤ y) :
    x-y ≤ cut G c y - cut G c x ∧ cut G c y - cut G c x ≤ y-x := by
  have h₁ := mul_le_mul_of_nonneg_right hc.1 (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_right hc.2 (sub_nonneg.mpr h)
  unfold cut
  constructor
  · rw [le_sub_iff_add_le,add_max,max_le_iff]
    exact ⟨(by linarith only [h] : x-y+cutBase G c ≤ cutBase G c).trans (le_max_left ..),
      (by linarith only [h₁] : x-y+cutSlope G c*x ≤ cutSlope G c*y).trans (le_max_right ..)⟩
  rw [sub_le_iff_le_add,add_max,max_le_iff]
  exact ⟨(by linarith only [h] : cutBase G c ≤ y-x+cutBase G c).trans (le_max_left ..),
    (by linarith only [h₂] : cutSlope G c*y ≤ y-x+cutSlope G c*x).trans (le_max_right ..)⟩

theorem measured_increasing {d' : ℝ} (h : admissibleRow a N k m d)
    (h' : admissibleRow a N k m d') (hd : d ≤ d') :
    increasingBoth (spreadScale s*d) (spreadScale s*d') (measuredLow G s N d) (measuredLow G s N d') ∧
    increasingBoth (spreadScale s*d) (spreadScale s*d') (measuredHigh G s k m d)
      (measuredHigh G s k m d') := by
  have he := mul_le_mul_of_nonneg_left hd (scale_positive s).le
  obtain ⟨h₁,h₂⟩ := cut_diff G (ends_unit G).1 he
  obtain ⟨h₃,h₄⟩ := cut_diff G (ends_unit G).2 he
  exact ⟨max_increasing (low_increasing s h h' hd) (by constructor <;> linarith only [h₁,h₂]),
    min_increasing (high_increasing s h h' hd) (by constructor <;> linarith only [h₃,h₄])⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.cut_diff
#print axioms Kasumi.Interaction.measured_increasing
