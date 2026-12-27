import BoxFill
import BoxMajor

/-! Both the most concentrated and the least dispersed vectors increase coordinatewise with the required total. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}


theorem ordered_value (hp : Regular P) (x : ℝ) :
    base P+0*x+after (sortedEvents P) x=depth P x := by
  have h : (sortedEvents P).Perm (events P) := List.mergeSort_perm _ _
  rw [zero_mul,add_zero,expanded hp,after,after,(h.map _).sum_eq]

theorem level_ok (hp : Regular P) (hs : s∈Icc (base P) (top P)) :
    solve P s∈Icc (first P) (last P) ∧ depth P (solve P s)=s := by
  have h₁ := (ordered_value hp (first P)).trans ((ends hp).1)
  have h₂ := (ordered_value hp (last P)).trans ((ends hp).2)
  have hw := walk_valid (ordered_events hp) (h₁.trans_le hs.1) (hs.2.trans_eq h₂.symm)
  exact ⟨hw.1,(ordered_value hp _).symm.trans hw.2⟩

theorem achieved (hp : Regular P) (hs : s∈Icc (base P) (top P)) :
    FitsRow P (flat P s) ∧ (flat P s).sum=s :=
  ⟨row_valid hp _,(level_ok hp hs).2⟩

theorem flat_minimum (hf : ConvexResponse F G) (hp : Sound P) (h : FitsRow P X) :
    total F (flat P X.sum)≤total F X := by
  have hs := level_ok (regular h) (sum_allowed h)
  have hr := supports hf ((start hp).trans_le hs.1.1) hp h
  rw [hs.2,sub_self,mul_zero,sub_nonneg] at hr
  exact hr

theorem nested (P : List (Span ℝ)) (h : x≤y) : List.Forall₂ (·≤·) (pack P x) (pack P y) := by
  induction P generalizing x y with
  | nil => exact List.Forall₂.nil
  | cons I P ih =>
    rw [pack_cons,pack_cons]
    exact List.Forall₂.cons (max_le_max le_rfl (sub_le_sub_right h _))
      (ih (min_le_min (sub_le_sub_right h _) le_rfl))

theorem nested_level (hp : Regular P) (hx : x∈Icc (base P) (top P))
    (hy : y∈Icc (base P) (top P)) (h : x≤y) :
    List.Forall₂ (·≤·) (flat P x) (flat P y) := by
  have hl : solve P x≤solve P y := by
    rcases h.eq_or_lt with he|he
    · rw [he]
    apply le_of_not_gt
    intro hn
    have hm := rising hn.le P
    rw [(level_ok hp hx).2,(level_ok hp hy).2] at hm
    exact not_le.mpr he hm
  suffices ∀ Q : List (Span ℝ), List.Forall₂ (·≤·) (rowAt Q (solve P x)) (rowAt Q (solve P y)) from this P
  intro Q
  induction Q with
  | nil => exact List.Forall₂.nil
  | cons I Q ih => exact List.Forall₂.cons (max_le_max le_rfl (min_le_min hl le_rfl)) ih

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.ordered_value
#print axioms Kasumi.PressureBox.level_ok
#print axioms Kasumi.PressureBox.achieved
#print axioms Kasumi.PressureBox.flat_minimum
#print axioms Kasumi.PressureBox.nested
#print axioms Kasumi.PressureBox.nested_level
