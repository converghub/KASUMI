import BoxIntervals

/-! When both sets of endpoints are ordered, sorting the unknown pressures preserves feasibility. The observations themselves are never assumed exact. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

theorem insert_inside (h : FitsRow P X) (hx : x∈Icc I.lo I.hi) (hp : Ordered (I::P)) :
    FitsRow (I::P) (X.orderedInsert (·≤·) x) := by
  unfold FitsRow at h
  induction h generalizing I with
  | nil => exact matched.mpr ⟨hx,List.Forall₂.nil⟩
  | @cons J y P X hy h ih =>
    obtain ⟨hh,ht⟩ := follows.mp hp
    have hj := hh J List.mem_cons_self
    rw [List.orderedInsert]
    split
    · exact matched.mpr ⟨hx,matched.mpr ⟨hy,h⟩⟩
    rename_i hr
    have hyx := (not_le.mp hr).le
    have h₁ : y∈Icc I.lo I.hi := ⟨hj.1.trans hy.1,hyx.trans hx.2⟩
    have h₂ : x∈Icc J.lo J.hi := ⟨hy.1.trans hyx,hx.2.trans hj.2⟩
    exact matched.mpr ⟨h₁,ih h₂ ht⟩

theorem rank (h : FitsRow P X) (hp : Ordered P) : FitsRow P (X.insertionSort (·≤·)) := by
  unfold FitsRow at h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    rw [List.insertionSort]
    exact insert_inside (ih (follows.mp hp).2) hx hp

theorem sorted (h : FitsRow P X) (hp : Ordered P) :
    ∃ Y, Y.Perm X ∧ FitsRow P Y ∧ Y.Pairwise (·≤·) :=
  ⟨X.insertionSort (·≤·),List.perm_insertionSort _ _,rank h hp,List.sorted_insertionSort _ _⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.insert_inside
#print axioms Kasumi.PressureBox.rank
#print axioms Kasumi.PressureBox.sorted
