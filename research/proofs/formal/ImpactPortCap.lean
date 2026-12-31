import ImpactPortPeak

/-! Uniform conditioning for arbitrarily long steps by increasing sweeps. One sweep per elapsed relaxation time is sufficient, irrespective of the number of time steps. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

theorem relative_gain (hh : 0 < h) (hn : 0 < n) (j : ℕ) :
    -damping h n j ≤ eps h j*exactGain h n := by
  have he : exactGain h n = resolved 1 h n / release 1 (grid 0 h n) := by
    rw [exactGain,speed,sub_add_cancel]
  have hp := release_pos one_pos (elapsed hh hn)
  rw [he,damping,←neg_div,←mul_div_assoc,div_le_div_iff_of_pos_right hp,unfinished,neg_sub]
  exact relative 1 hh j n

theorem decay_sufficient (hh : 0 < h) (hj : h ≤ j) : eps h j ≤ 1/2 := by
  have h₀ : 0 < 1/h := by positivity
  have hx : 2 ≤ (1+1/h)^j := by
    have h₁ := one_add_mul_le_pow (show -2 ≤ 1/h by linarith) j
    rw [←mul_div_assoc,mul_one] at h₁
    linarith only [h₁,(one_le_div hh).mpr hj]
  have he : Relax.fraction h = (1+1/h)⁻¹ := by
    rw [Relax.fraction]
    field_simp
    left
    ring
  rw [eps,he,inv_pow,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) hx

theorem eta_bounds (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (hc : eps h j ≤ 1/2) :
    1 ≤ eta h n j ∧ eta h n j ≤ 2 := by
  have ha := gain_pos hh hn hj
  have hb : 0 < exactGain h n := add_pos (speed_pos hh hn) (cut_interval hh).1
  rw [eta,one_le_div ha,div_le_iff₀ ha,gain_split]
  constructor
  · linarith only [(damping_bounds hh hn j).2]
  linarith only [relative_gain hh hn j,mul_le_mul_of_nonneg_right hc hb.le]

theorem eta_strict (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) : 1 < eta h n j := by
  rw [eta,one_lt_div (gain_pos hh hn hj),gain_split]
  exact add_lt_of_neg_right _ (damping_bounds hh hn j).2

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.relative_gain
#print axioms Kasumi.Impact.Port.decay_sufficient
#print axioms Kasumi.Impact.Port.eta_bounds
#print axioms Kasumi.Impact.Port.eta_strict
