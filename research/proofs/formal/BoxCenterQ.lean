import BoxVectors

/-! Check the data restrictions and transfer the computed attaining center. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

open BuriedFV BuriedFV.Method
variable {A : Buried.Range} {τ : List ℝ} {R : ℝ} {u₀ : Components}
variable (D₀ α₀ : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (B₀ : ℝ → ℝ) (y₀ : ℝ)
variable (H : Range P a b) (hI : inside A.lo A.hi P) (hτ : Schedule A τ)


variable {P₀ : List (Span ℚ)} {a₀ b₀ s₀ x₀ y₁ z₀ : ℚ}
variable {U : Limits ℚ} {T₀ : Jumps ℚ} {Z₀ : List ℚ}


theorem pickQ (C : Limits ℚ) :
    ((centerX 1 C:ℚ):ℝ)=centerX 1 (liftLimits C) := by
  simp [centerX,pick,costLeft,coherentQ,liftLimits,liftSpan]

theorem chosenLoadQ (P : List (Span ℚ)) (a b : ℚ) :
    ((chooseLoad P a b:ℚ):ℝ)=chooseLoad (boxes P) (a:ℝ) (b:ℝ) := by
  rw [chooseLoad,pickQ,envelopeQ]
  rfl

theorem splitQ (C : Limits ℚ) (r x t : ℚ) :
    ((contact 1 C r x t:ℚ):ℝ)=contact 1 (liftLimits C) r x t := by
  simp [contact,split,liftLimits,liftSpan]

theorem chosenHeatQ (P : List (Span ℚ)) (a b : ℚ) :
    ((chooseHeat P a b:ℚ):ℝ)=chooseHeat (boxes P) (a:ℝ) (b:ℝ) := by
  rw [chooseHeat,representative,splitQ,coherentQ,pickQ,totalQ,flatQ,pickQ,envelopeQ]
  rfl

def ready (P : List (Span ℚ)) (a b : ℚ) : Bool :=
  decide ((∀ e∈P, 1<e.lo) ∧ (∀ e∈P, e.lo≤e.hi) ∧ P.Chain' (fun x y => x.lo≤y.lo ∧ x.hi≤y.hi) ∧ base P≤a ∧ b≤top P ∧ a≤b)

theorem prepared (P : List (Span ℚ)) (a b : ℚ) :
    ready P a b=true ↔ Range (boxes P) (a:ℝ) (b:ℝ) := by
  letI : IsTrans (Span ℚ) Before := ⟨fun _ _ _ hx hy => ⟨hx.1.trans hy.1,hx.2.trans hy.2⟩⟩
  rw [ready,decide_eq_true_eq]
  change ((∀ e∈P, 1<e.lo) ∧ Regular P ∧ P.Chain' Before ∧ _) ↔ _
  rw [List.chain'_iff_pairwise]
  change ((∀ e∈P, 1<e.lo) ∧ Regular P ∧ Ordered P ∧ _) ↔ _
  have h₁ : Sound (boxes P) ↔ ∀ e∈P, 1<e.lo := by
    simp [Sound,boxes,liftSpan]
    constructor <;> intro h e he <;> exact_mod_cast h e he
  have h₂ : Regular (boxes P) ↔ Regular P := by
    simp [Regular,boxes,liftSpan]
  have h₃ : Ordered (boxes P) ↔ Ordered P := by
    simp [Ordered,Before,List.pairwise_map,boxes,liftSpan];rfl
  rw [←h₁,←h₂,←h₃]
  constructor
  · rintro ⟨he,hf,hg,hh,hi,hj⟩
    exact ⟨he,hf,hg,by rw [←baseQ];exact_mod_cast hh,by rw [←topQ];exact_mod_cast hi,by exact_mod_cast hj⟩
  intro H
  refine ⟨H.sound,H.regular,H.order,?_,?_,?_⟩
  · have hh := H.low
    rw [←baseQ] at hh
    exact_mod_cast hh
  · have hi := H.high
    rw [←topQ] at hi
    exact_mod_cast hi
  exact_mod_cast H.nonempty

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.pickQ
#print axioms Kasumi.PressureBox.chosenLoadQ
#print axioms Kasumi.PressureBox.splitQ
#print axioms Kasumi.PressureBox.chosenHeatQ
#print axioms Kasumi.PressureBox.prepared
