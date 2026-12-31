import ImpactPortThree

/-! Ratios in the three-output inverse. The spatial gain is largest at one step and one sweep, for every choice of spatial panels. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def rho (h : ℝ) (n j : ℕ) := bridge h / gain h n j
def eta (h : ℝ) (n j : ℕ) := exactGain h n / gain h n j

theorem bridge_eq (hh : 0 < h) : bridge h = cut h * Real.exp h := by
  have he : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh)
  have hf : 0 < Real.exp h * Real.exp h - 1 := by
    rw [←Real.exp_add]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [bridge,cut,cut,show 2*(h/2) = h by ring,show 2*h = h+h by ring,Real.exp_add]
  field_simp
  ring

theorem rho_positive (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) : 0 < rho h n j := by
  rw [rho,bridge_eq hh]
  exact div_pos (mul_pos (cut_interval hh).1 (Real.exp_pos _)) (gain_pos hh hn hj)

theorem gain_mono (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) :
    gain h 1 1 ≤ gain h n j := by
  have h₁ : net h 1 1 ≤ net h n 1 := by
    rcases (show 1 ≤ n from hn).eq_or_lt with rfl|hl
    · exact le_rfl
    exact (net_mono hh Nat.one_pos Nat.one_pos hl).le
  have h₂ : net h n 1 ≤ net h n j := by
    rcases (show 1 ≤ j from hj).eq_or_lt with rfl|hl
    · exact le_rfl
    exact (more hh hn hl).le
  have h₃ := h₁.trans h₂
  simpa only [net_eq,sub_le_sub_iff_right] using h₃

theorem rho_capped (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) :
    rho h n j ≤ rho h 1 1 := by
  rw [rho,rho,bridge_eq hh]
  exact div_le_div_of_nonneg_left (mul_pos (cut_interval hh).1 (Real.exp_pos _)).le
    (gain_pos hh Nat.one_pos Nat.one_pos) (gain_mono hh hn hj)

theorem rho_first (hh : 0 < h) :
    rho h 1 1 = 2*(1+h)^4*Real.exp (-h)/(2+3*h+2*h^2) := by
  have hp := gain_pos hh Nat.one_pos Nat.one_pos
  rw [rho,div_eq_iff hp.ne',bridge_eq hh,cut,gain,ratio,pow_one,pow_one]
  have he : 0 < Real.exp (2*h)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hc : 1-P h = (Real.exp (2*h)-1)/Real.exp (2*h) := by
    rw [P,Real.exp_neg]
    field_simp
  rw [hc,Real.exp_neg,Q,fractional hh,Relax.fraction]
  field_simp
  rw [show Real.exp (2*h) = Real.exp h*Real.exp h by rw [←Real.exp_add,two_mul]]
  ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.bridge_eq
#print axioms Kasumi.Impact.Port.rho_positive
#print axioms Kasumi.Impact.Port.gain_mono
#print axioms Kasumi.Impact.Port.rho_capped
#print axioms Kasumi.Impact.Port.rho_first
