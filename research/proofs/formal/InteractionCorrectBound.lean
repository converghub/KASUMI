import InteractionCorrection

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

open BuriedFV (Components Within closeSum)
variable {g c d x y : ℝ} {C : DataBall} {v : Channels} {X Y : Components}
variable (hc : 0 ≤ c) (hg : c ≤ g)

include hc hg
theorem blend_cost {r : ℝ} (hr : |r|=c) (hx : |x|≤d) (hy : |y|≤d) :
    |r*x+(g-c)*y| ≤ g*d := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,hr,abs_of_nonneg (sub_nonneg.mpr hg)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hc)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hg))).trans_eq (by ring)

theorem corrected_bound (h : Deltas g c C v X Y) (hv : WithinBall C v) :
    Within (g*halfWidth C) X Y := by
  have hn := hc.trans hg
  have hp := mul_nonneg hn ((abs_nonneg _).trans hv.offset)
  constructor
  · rw [h.work]
    exact blend_cost hc hg (by rw [abs_neg,abs_of_nonneg hc]) hv.first hv.second
  · rw [h.shock,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hv.first hn
  · rw [h.friction]
    exact blend_cost hc hg (abs_of_nonneg hc) hv.sum hv.offset
  · rw [h.space,abs_mul,abs_neg,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hv.sum hn
  · rwa [h.time,sub_self,abs_zero]
  rwa [h.iterate,sub_self,abs_zero]

theorem corrected_total (h : Deltas g c C v X Y) (hv : WithinBall C v) :
    |numerical X - numerical Y| ≤ g*halfWidth C := by
  rw [numerical_delta h,←h.space]
  exact (corrected_bound hc hg h hv).space

omit hc hg
theorem absolute_bounds {a e b : ℝ} (h : |a-e| ≤ b) :
    max 0 (|e|-b) ≤ |a| ∧ |a| ≤ |e|+b := by
  have h₁ := (abs_sub_abs_le_abs_sub a e).trans h
  have h₂ := (abs_sub_abs_le_abs_sub e a).trans ((abs_sub_comm e a).trans_le h)
  exact ⟨max_le (abs_nonneg _) (by linarith only [h₂]),by linarith only [h₁]⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.blend_cost
#print axioms Kasumi.Interaction.corrected_bound
#print axioms Kasumi.Interaction.corrected_total
#print axioms Kasumi.Interaction.absolute_bounds
