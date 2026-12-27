import BoxIntervals

/-! Start from all upper endpoints. Remove the excess once, progressing from the smallest interval to the largest. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

def drain : List (Span K) → K → List K
  | [],_ => []
  | I::P,d =>
    let x := max I.lo (I.hi-d)
    x::drain P (d-I.hi+x)

def pack (P : List (Span K)) (s : K) := drain P (top P-s)
def take (I : Span K) (P : List (Span K)) (s : K) := max I.lo (s-top P)
def keep (I : Span K) (P : List (Span K)) (s : K) := min (s-I.lo) (top P)

theorem consumes (I : Span ℝ) (P : List (Span ℝ)) (s : ℝ) :
    take I P s+keep I P s=s := by
  unfold take keep
  rcases le_total (s-top P) I.lo with h|h
  · rw [max_eq_left h,min_eq_left (by linarith only [h])]
    ring
  rw [max_eq_right h,min_eq_right (by linarith only [h])]
  ring

theorem pack_cons (I : Span ℝ) (P : List (Span ℝ)) (s : ℝ) :
    pack (I::P) s=take I P s::pack P (keep I P s) := by
  have hh : I.hi-(I.hi+top P-s)=s-top P := by ring
  rw [pack,upper_cons,drain,hh]
  change take I P s::drain P (I.hi+top P-s-I.hi+take I P s)=_
  rw [show I.hi+top P-s-I.hi+take I P s=top P-keep I P s by linarith only [consumes I P s]]
  rfl

theorem residual (hp : Regular (I::P)) (ht : t∈Icc (base (I::P)) (top (I::P))) :
    take I P t∈Icc I.lo I.hi ∧ keep I P t∈Icc (base P) (top P) := by
  rw [lower_cons,upper_cons] at ht
  obtain ⟨hi,hp⟩ := strip.mp hp
  exact ⟨⟨le_max_left _ _,max_le hi (by linarith only [ht.2])⟩,
    le_min (by linarith only [ht.1]) (span_ok hp),min_le_right _ _⟩

theorem packed (hp : Regular P) (ht : t∈Icc (base P) (top P)) :
    FitsRow P (pack P t) ∧ (pack P t).sum=t := by
  induction P generalizing t with
  | nil => exact ⟨List.Forall₂.nil,ht.1.antisymm ht.2⟩
  | cons I P ih =>
    obtain ⟨hi,hr⟩ := residual hp ht
    obtain ⟨hf,he⟩ := ih (strip.mp hp).2 hr
    rw [pack_cons,List.sum_cons,he]
    exact ⟨matched.mpr ⟨hi,hf⟩,consumes ..⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.consumes
#print axioms Kasumi.PressureBox.pack_cons
#print axioms Kasumi.PressureBox.residual
#print axioms Kasumi.PressureBox.packed
