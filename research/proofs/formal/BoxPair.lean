import BoxTransition

/-! Two narrow equal-width sensor intervals, one at each end of the allowed pressure range. Their aggregate can also be restricted by a noisy sum reading. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ}


variable (H : Range P a b) (hi : inside l v P) (hl : 1<l) (hv : l≤v)


def duo (l v t : K) : List (Span K) := [⟨l,l+t⟩,⟨v-t,v⟩]
def startFor (l v t : K) := [l,v-t]

structure Wedge (l v t d : ℝ) : Prop where
  positive : 1<l
  split : l+t≤v-t
  width : 0<d
  slack : d≤t

variable (A : Wedge l v t d)
include A
theorem cold : 0<t ∧ l<v := by
  have hh := A.width.trans_le A.slack
  exact ⟨hh,by linarith only [hh,A.split]⟩

theorem family : Range (duo l v t) (l+v-d) (l+v) := by
  have ht := (cold A).1
  have hv := A.positive
  have hw := A.split
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [duo,Sound,hv];linarith only [ht,hw,hv]
  · simp [duo,Regular,ht.le]
  · simp [duo,Ordered,Before];constructor <;> linarith only [ht,hw]
  · simp [duo,base];linarith only [A.slack]
  · simp [duo,top];linarith only [ht]
  exact sub_le_self _ A.width.le

theorem contained : inside l v (duo l v t) := by
  have ht := (cold A).1
  have hw := A.split
  simp [duo,inside];constructor <;> linarith only [ht,hw]

theorem higher_ends :
    [l,v]∈Domain (duo l v t) (l+v-d) (l+v) ∧
    [l+t,v-t]∈Domain (duo l v t) (l+v-d) (l+v) := by
  have ht := (cold A).1
  have hd := A.width
  simp [Domain,FitsRow,duo,ht.le,hd.le]

omit A in
theorem initial_for (h : FitsRow (duo l v t) X) :
    FitsRow (duo l v t) (startFor l v t) ∧ List.Forall₂ (·≤·) (startFor l v t) X := by
  have he : ∀ (P : List (Span ℝ)) X, FitsRow P X → FitsRow P (P.map Span.lo) ∧ List.Forall₂ (·≤·) (P.map Span.lo) X := by
    intro P X h
    unfold FitsRow at h
    induction h with
    | nil => exact ⟨List.Forall₂.nil,List.Forall₂.nil⟩
    | cons h _ ih => exact ⟨matched.mpr ⟨⟨le_rfl,h.1.trans h.2⟩,ih.1⟩,List.Forall₂.cons h.1 ih.2⟩
  exact he _ _ h

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.cold
#print axioms Kasumi.PressureBox.family
#print axioms Kasumi.PressureBox.contained
#print axioms Kasumi.PressureBox.higher_ends
#print axioms Kasumi.PressureBox.initial_for
