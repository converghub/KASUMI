import BoxCurvature

/-! At a fixed total, projecting a common water level onto every pressure interval minimizes all convex responses. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}


def pin {A : Type} [LinearOrder A] (y : A) (I : Span A) := max I.lo (min y I.hi)
def rowAt {A : Type} [LinearOrder A] (P : List (Span A)) (y : A) := P.map (pin y)
def depth {A : Type} [LinearOrder A] [AddMonoid A] (P : List (Span A)) (y : A) := (rowAt P y).sum

theorem pin_valid (hi : I.lo≤I.hi) (y : ℝ) : pin y I∈Icc I.lo I.hi :=
  ⟨le_max_left _ _,max_le hi (min_le_right _ _)⟩

theorem row_valid (hp : Regular P) (y : ℝ) : FitsRow P (rowAt P y) := by
  induction P with
  | nil => exact List.Forall₂.nil
  | cons I P ih =>
    exact matched.mpr ⟨pin_valid (strip.mp hp).1 y,ih (strip.mp hp).2⟩

theorem rising (h : x≤y) (P : List (Span ℝ)) : depth P x≤depth P y := by
  induction P with
  | nil => exact le_rfl
  | cons I P ih =>
    simp only [depth,rowAt,List.map_cons,List.sum_cons] at ih ⊢
    exact add_le_add (max_le_max le_rfl (min_le_min h le_rfl)) ih

theorem first_level (hp : Sound P) : depth P 1=base P := by
  have h : rowAt P 1=P.map Span.lo := by
    apply List.map_congr_left
    exact fun _ he => max_eq_left ((min_le_left _ _).trans (hp _ he).le)
  rw [depth,h];rfl

theorem tangent (hf : ConvexResponse F G) (hy : 1<y) (hi : 1<I.lo) (h : x∈Icc I.lo I.hi) :
    G y*(x-pin y I)≤F x-F (pin y I) := by
  have hi' := h.1.trans h.2
  have hx := hi.trans_le h.1
  have hp := hi.trans_le (pin_valid hi' y).1
  apply le_trans _ (hf.support _ hp x hx)
  rcases le_total y I.lo with hh|hh
  · rw [pin,max_eq_left ((min_le_left _ _).trans hh)]
    exact mul_le_mul_of_nonneg_right (hf.increasing y hy _ hh) (sub_nonneg.mpr h.1)
  rcases le_total y I.hi with he|he
  · rw [pin,min_eq_left he,max_eq_right hh]
  rw [pin,min_eq_right he,max_eq_right hi']
  exact mul_le_mul_of_nonpos_right (hf.increasing _ (hi.trans_le hi') _ he) (sub_nonpos.mpr h.2)

theorem supports (hf : ConvexResponse F G) (hy : 1<y) (hp : Sound P) (h : FitsRow P X) :
    G y*(X.sum-depth P y)≤total F X-total F (rowAt P y) := by
  unfold FitsRow at h
  induction h with
  | nil => simp [depth,rowAt,total]
  | @cons I x P X hx _ ih =>
    have ht := tangent hf hy (sound_cons.mp hp).1 (x:=x) hx
    have hu := ih (sound_cons.mp hp).2
    simp only [rowAt,List.map_cons,depth,List.sum_cons,total_cons] at hu ⊢
    linarith only [ht,hu]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.pin_valid
#print axioms Kasumi.PressureBox.row_valid
#print axioms Kasumi.PressureBox.rising
#print axioms Kasumi.PressureBox.first_level
#print axioms Kasumi.PressureBox.tangent
#print axioms Kasumi.PressureBox.supports
