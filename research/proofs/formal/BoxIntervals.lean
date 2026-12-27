import BoxBridge

/-! Only the maximum of a convex response needs the two interval endpoints to be ordered in the same way. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

def base {A : Type} [AddMonoid A] (P : List (Span A)) := (P.map Span.lo).sum
def top {A : Type} [AddMonoid A] (P : List (Span A)) := (P.map Span.hi).sum
def FitsRow {A : Type} [Preorder A] (P : List (Span A)) (X : List A) :=
  List.Forall₂ (fun I x => I.lo≤x ∧ x≤I.hi) P X
def Regular {A : Type} [Preorder A] (P : List (Span A)) :=
  ∀ e∈P, e.lo≤e.hi
def Before {A : Type} [Preorder A] (I J : Span A) := I.lo≤J.lo ∧ I.hi≤J.hi
def Ordered {A : Type} [Preorder A] (P : List (Span A)) :=
  P.Pairwise Before
def Domain (P : List (Span ℝ)) (a b : ℝ) := {X | FitsRow P X ∧ X.sum∈Icc a b}

theorem lower_cons {A : Type} [AddMonoid A] (I : Span A) (P : List (Span A)) : base (I::P)=I.lo+base P :=
  List.sum_cons

theorem upper_cons {A : Type} [AddMonoid A] (I : Span A) (P : List (Span A)) : top (I::P)=I.hi+top P :=
  List.sum_cons

theorem matched : FitsRow (I::P) (x::X) ↔ x∈Icc I.lo I.hi ∧ FitsRow P X := List.forall₂_cons
theorem count (h : FitsRow P X) : P.length=X.length := List.Forall₂.length_eq h

theorem strip : Regular (I::P) ↔ I.lo≤I.hi ∧ Regular P := by simp [Regular]

theorem follows : Ordered (I::P) ↔ (∀ J∈P, Before I J) ∧ Ordered P := List.pairwise_cons

theorem span_ok (hp : Regular P) : base P≤top P := by
  induction P with
  | nil => exact le_rfl
  | cons I P ih =>
    rw [lower_cons,upper_cons]
    exact add_le_add (strip.mp hp).1 (ih (strip.mp hp).2)

theorem sum_allowed (h : FitsRow P X) : X.sum∈Icc (base P) (top P) := by
  unfold FitsRow at h
  induction h with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons hh _ ih =>
    rw [lower_cons,upper_cons,List.sum_cons]
    exact ⟨add_le_add hh.1 ih.1,add_le_add hh.2 ih.2⟩

theorem regular (h : FitsRow P X) : Regular P := by
  unfold FitsRow at h
  induction h with
  | nil => simp [Regular]
  | cons hh _ ih => exact strip.mpr ⟨hh.1.trans hh.2,ih⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.lower_cons
#print axioms Kasumi.PressureBox.upper_cons
#print axioms Kasumi.PressureBox.matched
#print axioms Kasumi.PressureBox.count
#print axioms Kasumi.PressureBox.strip
#print axioms Kasumi.PressureBox.follows
#print axioms Kasumi.PressureBox.span_ok
#print axioms Kasumi.PressureBox.sum_allowed
#print axioms Kasumi.PressureBox.regular
