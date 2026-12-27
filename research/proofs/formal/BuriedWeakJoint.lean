import BuriedWeakLedger

/-! The comparison gap depends on the sum of the two uncertain terms. Its error is correlated with both. This controls the full joint loss without an independence assumption. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable (B : Rect) (t E : ℝ) {n : ℕ}

def referenceGap (p : Fin n → ℝ) :=
  E-area B*(combined t p+asDrag n t)

def estimateGap (n : ℕ) (t E H W : ℝ) :=
  E-area B*(H+W+asDrag n t)

def entryError (Q C G : ℝ) (p : Fin n → ℝ) :=
  |Q-area B*trueHeat t p| + |C-area B*trueWork t p| + |G-referenceGap B t E p|

theorem entry_bound (H W : ℝ) (p : Fin n → ℝ) :
    entryError B t E (area B*H) (area B*W) (estimateGap B n t E H W) p ≤
      2*area B*totalError t H W p := by
  have he : estimateGap B n t E H W-referenceGap B t E p =
      -(area B*(H+W-combined t p)) := by
    unfold estimateGap referenceGap
    ring
  rw [entryError,he,abs_neg,←mul_sub,←mul_sub,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (area_nonnegative B)]
  have hv := mul_le_mul_of_nonneg_left (risk_dominates t H W p) (area_nonnegative B)
  unfold totalError at *
  linarith

theorem entry_lower (Q C G : ℝ) (p q : Fin n → ℝ) :
    2*area B*(combined t q-combined t p) ≤
      entryError B t E Q C G p + entryError B t E Q C G q := by
  have h₁ := le_abs_self (Q-area B*trueHeat t p)
  have h₂ := le_abs_self (C-area B*trueWork t p)
  have h₃ := neg_le_abs (Q-area B*trueHeat t q)
  have h₄ := neg_le_abs (C-area B*trueWork t q)
  have h₅ := neg_le_abs (G-referenceGap B t E p)
  have h₆ := le_abs_self (G-referenceGap B t E q)
  unfold entryError
  unfold referenceGap at *
  unfold combined at *
  linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.entry_bound
#print axioms Kasumi.BuriedWeak.entry_lower
