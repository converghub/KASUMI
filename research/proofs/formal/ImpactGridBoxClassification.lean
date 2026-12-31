import ImpactGridBoxSweep
import ImpactPortProbe

/-!
Classify every uniform lower bound of the form B h/(1+h)². No finite
coefficient works for a frozen trajectory. The best one-sweep constant
is −1/2, and every higher sweep count has best constant +1/2.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

variable {h : ℝ} {j n : ℕ}

theorem sharp_single (B : ℝ) :
    (∀ h : ℝ, 0 < h → ∀ n : ℕ, 0 < n → B*h/(1+h)^2 ≤ net h n 1) ↔ B ≤ -(1/2) := by
  constructor
  · intro hb
    by_contra! he
    let v := min 1 ((B+1/2)/6)
    have hv : 0 < v := lt_min one_pos (div_pos (by linarith) (by norm_num))
    have hu : v ≤ 1 := min_le_left _ _
    have hk : v ≤ (B+1/2)/6 := min_le_right _ _
    have h₁ := (hb v hv 1 Nat.one_pos).trans (single_upper hv)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₁
    have h₂ : B*(2*(1+v)) ≤ -1+2*v+4*v^2+2*v^3 := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < v*(1+v)^2)).mp
      linarith only [h₁]
    have hs : v^2 ≤ v := by simpa only [sq] using mul_le_of_le_one_right hv.le hu
    have ht : v^3 ≤ v := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg v) hu).trans hs
    linarith only [hv,hk,h₂,hs,ht,mul_lt_mul_of_pos_right he hv]
  intro hb x hx n hn
  refine le_trans ?_ (single_lower hx hn).le
  rw [margin,←neg_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ x*(1+x)^2 by positivity)]

theorem no_frozen_floor (B : ℝ) :
    ∃ h : ℝ, 0 < h ∧ net h 1 0 < B*h/(1+h)^2 := by
  let t := 1/(|B|+2)
  have ht : 0 < t := by unfold t; positivity
  have hs : (|B|+2)*t = 1 := by
    unfold t
    rw [mul_one_div,div_self (by positivity)]
  have h₁ : -(|B| * t) ≤ B*t/(1+t)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right (neg_abs_le B) ht.le
    have hn := le_mul_of_one_le_right (mul_nonneg (abs_nonneg B) ht.le)
      (one_le_pow₀ (le_add_of_nonneg_right ht.le) (n:=2))
    linarith only [hm,hn]
  refine ⟨t,ht,lt_of_lt_of_le ?_ h₁⟩
  rw [zero_sweep ht]
  linarith only [ht,hs,rectangle ht]

theorem sharp_sweeps (j : ℕ) (B : ℝ) :
    (∀ h : ℝ, 0 < h → ∀ n : ℕ, 0 < n → B*h/(1+h)^2 ≤ net h n j) ↔
      0 < j ∧ B ≤ if j = 1 then -(1/2) else 1/2 := by
  rcases j with _|(_|j)
  · obtain ⟨t,ht,hl⟩ := no_frozen_floor B
    exact ⟨fun hb => (not_le_of_gt hl (hb t ht 1 Nat.one_pos)).elim,fun h => (lt_irrefl _ h.1).elim⟩
  · simpa using sharp_single B
  simpa using sharp_each (j:=j+2) (by omega) B

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.sharp_single
#print axioms Kasumi.Impact.Port.GridBox.no_frozen_floor
#print axioms Kasumi.Impact.Port.GridBox.sharp_sweeps
