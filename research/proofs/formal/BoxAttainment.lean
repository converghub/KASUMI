import BoxRegions

/-! Requiring one admissible pressure field to realize the reported aggregate heat and load costs no more than the algebraic balance alone. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable (H : Range P a b)

variable (hf : ConvexResponse F G) (hc : ContinuousOn F (Ioi 1)) (hl : Gentle F)


def representative (q : K) (C : Limits K) (F : K → K) (P : List (Span K)) :=
  contact q C (coherent q C) (centerX q C) (total F (flat P (centerX q C)))

def physicalCenter (D : Set (List ℝ)) (F : ℝ → ℝ) (q r : ℝ) :=
  ∃ X∈D, Common D List.sum (total F) q X.sum (total F X) (q*X.sum-total F X) r

include H hf hc hl
theorem attain (e : Span ℝ) (h : Profile (Domain P a b) List.sum (total F) q (segments P a b F e)) :
    let C := segments P a b F e
    ∃ X∈Domain P a b, X.sum=centerX q C ∧ total F X=representative q C F P ∧
      Common (Domain P a b) List.sum (total F) q X.sum (total F X)
        (q*X.sum-total F X) (coherent q C) := by
  have hw := choose h le_rfl
  have hx : centerX q (segments P a b F e)∈Icc a b := hw.domain
  exact realization h (reaches H hf hc hl hx ⟨h.pos.le,h.le⟩) (values H hf hc hx) le_rfl hw

theorem constrained (e : Span ℝ) (h : Profile (Domain P a b) List.sum (total F) q (segments P a b F e)) :
    physicalCenter (Domain P a b) F q r ↔ coherent q (segments P a b F e)≤r := by
  refine ⟨fun ⟨_,_,hh⟩ => mandatory h hh,fun hr => ?_⟩
  have hw := choose h hr
  obtain ⟨X,hX,_,_,hh⟩ := realization h
    (reaches H hf hc hl hw.domain ⟨h.pos.le,h.le⟩) (values H hf hc hw.domain) hr hw
  exact ⟨X,hX,hh⟩

theorem equality :
    (∃ x y, Common (Domain P a b) List.sum (total F) 1 x y (x-y) r) ↔
      physicalCenter (Domain P a b) F 1 r := by
  have h := region H hf hc hl
  unfold balanced at h
  rw [constrained H hf hc hl _ h,←exact h]
  simp only [one_mul]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.attain
#print axioms Kasumi.PressureBox.constrained
#print axioms Kasumi.PressureBox.equality
