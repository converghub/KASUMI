import InteractionMargin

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

variable {v e : Channels} {d b w : ℝ}

/-- Ramp with a half-unit dead band. -/
def rampCost (d : ℝ) := min 1 (max 0 (d-1/2))
def budget (a : Range) (e : Channels) := e.1 + guard a*rampCost e.2

theorem band_cost (h : d ≤ 1/2) : rampCost d = 0 :=
  by rw [rampCost,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

theorem band_zero (a : Range) (h : e.2 ≤ 1/2) : budget a e = e.1 := by
  rw [budget,band_cost h,mul_zero,add_zero]

theorem band_large (h : 1/2 < d) : 0 < rampCost d :=
  lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr h))

theorem displacement (hb : b=0 ∨ 2 ≤ |b|) (hw : |w-b| ≤ d) :
    |selector w-selector b| ≤ rampCost d := by
  rcases hb with rfl|hb
  · rw [sub_zero] at hw
    rw [quiet_selector (by norm_num : |(0:ℝ)|≤1/2),sub_zero,abs_of_nonneg (selector_range w).1]
    exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hw _))
  have h := (abs_sub_abs_le_abs_sub b w).trans ((abs_sub_comm b w).trans_le hw)
  rw [strong_selector (by linarith only [hb] : 3/2 ≤ |b|),
    abs_of_nonpos (sub_nonpos.mpr (selector_range w).2)]
  refine le_min (by linarith only [(selector_range w).1]) ?_
  by_cases hz : 3/2 ≤ |w|
  · rw [strong_selector hz,sub_self,neg_zero]
    exact le_max_left ..
  have h₀ : |w|-1/2 ≤ selector w :=
    le_min (by linarith only [hz]) (le_max_right ..)
  exact le_max_of_le_right (by linarith only [h,hb,h₀])

theorem selector_gap {R : ℝ} (hR : 0 ≤ R) (w b : ℝ) :
    gap₁ (channels (R,w)) (channels (R,b)) = R*|selector w-selector b| := by
  obtain ⟨hu,hv⟩ := share_positive hR
  simp only [gap₁,channels,max_eq_right hR,←sub_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
  rw [←mul_add,show share R+residual R=R by unfold Fan.residual;ring,mul_comm]

theorem sensor_bound (hv : Separated a v) {u : Channels} (h₁ : |u.1-v.1|≤e.1)
    (h₂ : |u.2-v.2|≤e.2) : gap₁ (channels u) (channels v) ≤ budget a e := by
  apply (gap_tri _ (channels (v.1,u.2)) _).trans
  refine add_le_add ((channels_same u (v.1,u.2) rfl).trans h₁) ?_
  change gap₁ (channels (v.1,u.2)) (channels (v.1,v.2)) ≤ _
  rw [selector_gap hv.1.1]
  exact mul_le_mul hv.1.2 (displacement hv.2 h₂) (abs_nonneg _) (guard_pos a).le

theorem cost_reached (a : Range) (hd : 0 ≤ d) :
    gap₁ (channels (guard a,d)) (channels (guard a,0)) = guard a * rampCost d := by
  rw [selector_gap (guard_pos a).le,quiet_selector (by norm_num : |(0:ℝ)|≤1/2),
    sub_zero,abs_of_nonneg (selector_range d).1,selector,abs_of_nonneg hd,rampCost]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.band_cost
#print axioms Kasumi.Interaction.band_zero
#print axioms Kasumi.Interaction.band_large
#print axioms Kasumi.Interaction.displacement
#print axioms Kasumi.Interaction.selector_gap
#print axioms Kasumi.Interaction.sensor_bound
#print axioms Kasumi.Interaction.cost_reached
