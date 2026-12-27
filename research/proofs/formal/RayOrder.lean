import PressureScanMemo

/-! Strict trichotomy, including exact ties, with an executable rational decision. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}

def Sign : Ordering → ℝ → Prop
  | .lt,x => x<0
  | .eq,x => x=0
  | .gt,x => 0<x
def Rel (s : Ordering) (x y : ℝ) := Sign s (x-y)
def cmp (x y : ℚ) : Ordering := if x<y then .lt else if y<x then .gt else .eq

theorem less : Rel .lt x y ↔ x<y := sub_neg
theorem equal : Rel .eq x y ↔ x=y := sub_eq_zero
theorem greater : Rel .gt x y ↔ y<x := sub_pos
theorem unique (h : Sign s x) (h' : Sign s' x) : s=s' := by
  cases s <;> cases s' <;> simp only [Sign] at * <;> first | rfl | linarith

theorem mul (h : Sign s x) (hy : 0<y) : Sign s (x*y) := by
  cases s
  · exact mul_neg_of_neg_of_pos h hy
  · exact mul_eq_zero.mpr (.inl h)
  exact mul_pos h hy

theorem unmul (h : Sign s (x*y)) (hy : 0<y) : Sign s x := by
  have hh := mul h (_root_.inv_pos.mpr hy)
  rwa [mul_inv_cancel_right₀ hy.ne'] at hh

theorem combine (h : Sign s x) (h' : Sign s y) (hz : 0≤z) : Sign s (x+z*y) := by
  cases s
  · exact add_neg_of_neg_of_nonpos h (mul_nonpos_of_nonneg_of_nonpos hz (le_of_lt h'))
  · rw [Sign,show x=0 from h,show y=0 from h'];ring
  exact add_pos_of_pos_of_nonneg h (mul_nonneg hz (le_of_lt h'))

theorem compare_real (c r : ℚ) : Rel (cmp c r) c r := by
  unfold cmp
  split
  · rw [less];exact_mod_cast ‹c<r›
  split
  · rw [greater];exact_mod_cast ‹r<c›
  rw [equal];exact_mod_cast le_antisymm (not_lt.mp ‹¬r<c›) (not_lt.mp ‹¬c<r›)

theorem exchange (h : Rel s x y) (h₁ : x<y ↔ u<w) (h₂ : x≤y ↔ u≤w) : Rel s u w := by
  cases s
  · exact less.mpr (h₁.mp (less.mp h))
  · exact equal.mpr (le_antisymm (h₂.mp (equal.mp h).le)
      (not_lt.mp (h₁.not.mp (not_lt.mpr (equal.mp h).ge))))
  exact greater.mpr (not_le.mp (h₂.not.mp (not_le.mpr (greater.mp h))))

end Kasumi.Ray
#print axioms Kasumi.Ray.less
#print axioms Kasumi.Ray.equal
#print axioms Kasumi.Ray.greater
#print axioms Kasumi.Ray.unique
#print axioms Kasumi.Ray.mul
#print axioms Kasumi.Ray.unmul
#print axioms Kasumi.Ray.combine
#print axioms Kasumi.Ray.compare_real
#print axioms Kasumi.Ray.exchange
