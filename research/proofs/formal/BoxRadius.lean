import BoxChoice

/-! The exact extra price for a balanced center. The multiplicative penalty is at most four thirds, and vanishes at fixed total pressure. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

def centerX (q : K) (C : Limits K) := pick q C (coherent q C)
def centerY (q : K) (C : Limits K) := split q C (coherent q C) (centerX q C)

include P
theorem exact : (∃ x y, Common D u f q x y (q*x-y) r) ↔ coherent q C≤r :=
  ⟨fun ⟨_,_,h⟩ => mandatory P h,fun h => ⟨_,_,divide P h (choose P h)⟩⟩

theorem center : Common D u f q (centerX q C) (centerY q C)
    (q*centerX q C-centerY q C) (coherent q C) :=
  divide P le_rfl (choose P le_rfl)

theorem price : free C≤coherent q C ∧ coherent q C≤(2+2*q)/(2+q)*free C := by
  have h₀ := price_nonneg P
  have h₁ : C.load.hi-C.load.lo≤2*free C := by
    have hh : C.load.radius≤free C := le_max_left _ _
    unfold Span.radius at hh;linarith only [hh]
  have h₂ : C.heat.hi-C.heat.lo≤2*free C := by
    have hh : C.heat.radius≤free C := le_max_of_le_right (le_max_left _ _)
    unfold Span.radius at hh;linarith only [hh]
  have h₃ := mul_le_mul_of_nonneg_left h₁ P.pos.le
  have h₄ := (limits P).1.trans h₂
  have h₅ := (limits P).2.trans h₂
  have hp : 0<2+q := by linarith [P.pos]
  have hx := mul_nonneg P.pos.le h₀
  refine ⟨le_max_left _ _,?_⟩
  rw [coherent,div_mul_eq_mul_div,max_le_iff,max_le_iff,le_div_iff₀ hp,
    div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hp]
  exact ⟨by linarith only [hx],by linarith only [h₄,h₃],by linarith only [h₅,h₃]⟩

theorem universal : coherent q C≤4/3*free C := by
  apply (price P).2.trans
  apply mul_le_mul_of_nonneg_right _ (price_nonneg P)
  rw [div_le_iff₀ (by linarith [P.pos] : 0<2+q)]
  linarith only [P.le]

theorem at_fixed_sum (hl : C.load.lo=C.load.hi) : coherent q C=free C := by
  have hp : 0≤free C := price_nonneg P
  have he : C.heat.radius≤free C := le_max_of_le_right (le_max_left _ _)
  unfold Span.radius at he
  have hq := mul_nonneg hp P.pos.le
  unfold coherent
  apply max_eq_left
  rw [max_le_iff,div_le_iff₀ (by linarith [P.pos] : 0<2+q),
    div_le_iff₀ (by linarith [P.pos] : 0<2+q)]
  have hlq : q*C.load.lo=q*C.load.hi := congrArg (q*·) hl
  exact ⟨by linarith only [(limits P).1,hlq,hq,he],by linarith only [(limits P).2,hlq,hq,he]⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.exact
#print axioms Kasumi.PressureBox.center
#print axioms Kasumi.PressureBox.price
#print axioms Kasumi.PressureBox.universal
#print axioms Kasumi.PressureBox.at_fixed_sum
