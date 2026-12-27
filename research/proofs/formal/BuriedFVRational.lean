import BuriedFVResidual

/-! At every degree the lower and upper polynomials over the same denominator enclose the true multiplier. For x in [0,1], both are contractions and refinement is nested. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1)
include hx
theorem rational_bounds :
    rational n 0 x ≤ decay x ∧ decay x ≤ rational n 1 x := by
  have he : exp (2*x)*decay x = 1 := by rw [decay,←exp_add,add_neg_cancel,exp_zero]
  constructor
  · apply le_of_mul_le_mul_left _ (exp_pos (2*x))
    rw [he]
    exact lower_rel n hx
  apply le_of_mul_le_mul_left _ (exp_pos (2*x))
  rw [he]
  exact upper_rel n hx

theorem rational_width :
    rational n 1 x-rational n 0 x = x^(n+1)/(1+x) ∧
      rational n 1 x-rational n 0 x ≤ x^(n+1) := by
  have he : rational n 1 x-rational n 0 x = x^(n+1)/(1+x) := by
    rw [rational,rational,numerator,numerator,←sub_div]
    simp
  exact ⟨he,he.trans_le (div_le_self (by positivity) (by linarith))⟩

theorem poly_pos : 1 ≤ poly n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [poly]
    exact le_add_of_le_of_nonneg ih (mul_nonneg (c_bounds _).1 (by positivity))

include hs
theorem nested :
    rational n 0 x ≤ rational (n+1) 0 x ∧ rational (n+1) 1 x ≤ rational n 1 x := by
  have hu : 0 ≤ 1-x := sub_nonneg.mpr hs
  have hd : 0 ≤ 1+x := by positivity
  have hv := mul_nonneg hu (pow_nonneg hx (n+1))
  constructor <;> apply div_le_div_of_nonneg_right _ hd <;>
    simp only [numerator,poly]
  · linarith only [mul_nonneg hv (c_bounds (n+1)).1]
  rw [pow_succ _ (n+1)]
  linarith only [mul_le_of_le_one_right hv (c_bounds (n+1)).2]

theorem cage :
    pair x ≤ rational n 0 x ∧ rational n 1 x ≤ 1/(1+x) := by
  induction n with
  | zero =>
    unfold rational pair
    simp [numerator,poly]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := nested n hx hs
    exact ⟨ih.1.trans hl,hr.trans ih.2⟩

theorem normalized :
    0 ≤ rational n 0 x ∧ rational n 1 x ≤ 1 := by
  obtain ⟨hl,hu⟩ := cage n hx hs
  exact ⟨le_trans (div_nonneg (sub_nonneg.mpr hs) (by positivity)) hl,
    hu.trans (div_le_self (by norm_num) (by linarith))⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.rational_bounds
#print axioms Kasumi.BuriedFV.rational_width
#print axioms Kasumi.BuriedFV.poly_pos
#print axioms Kasumi.BuriedFV.nested
#print axioms Kasumi.BuriedFV.cage
#print axioms Kasumi.BuriedFV.normalized
