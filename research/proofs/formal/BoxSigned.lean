import BoxAuto

/-! The sharp error for the sum of the three signed numerical contributions is independent of the accuracy of the exponential calculation. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i₀ j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

open BuriedFV BuriedFV.Method
variable {A : Buried.Range} {τ : List ℝ} {R : ℝ} {u₀ : Components}
variable (D₀ α₀ : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (B₀ : ℝ → ℝ) (y₀ : ℝ)
variable (H : Range P a b) (hI : inside A.lo A.hi P) (hτ : Schedule A τ)


variable {P₀ : List (Span ℚ)} {a₀ b₀ s₀ x₀ y₁ z₀ : ℚ}
variable {U : Limits ℚ} {T₀ : Jumps ℚ} {Z₀ : List ℚ}


variable {q₀ : QInput} {η₀ : ℚ} {o : Output}


variable (q₁ : QInput) (P₁ : List (Span ℚ)) (a₁ b₁ : ℚ)
variable (i : Issuable q₁ P₁ a₁ b₁) (k : ℕ)


def combined (u : Components) := u.space+u.time+u.iterate
def subTotal (A : Buried.Range) (n : ℕ) (τ : List ℝ) (x : ℝ) :=
  n*changeU A predictor τ-4*τ.sum*(x+3*n)

theorem signed_value (A : Buried.Range) (n : ℕ) (τ : List ℝ) (X : List ℝ) (E : ℝ) :
    combined (atEnergy A n τ X E)=subTotal A n τ X.sum := by
  simp only [combined,atEnergy,vary,physical,sheet,subTotal,timeError,iterError];ring

theorem true_error (T : Buried.Train A) (hτ : Schedule A τ) :
    combined (exactTerms D₀ α₀ L hL B₀ y₀ T τ)=subTotal A T.points.length τ T.points.sum := by
  rw [measured_terms _ _ _ _ _ _ _ hτ]
  simp only [combined,physical,sheet,subTotal,timeError,iterError];ring

include H
theorem signed_limits (A : Buried.Range) (ht : 0≤τ.sum) :
    Exact (Domain P a b) (fun X => subTotal A P.length τ X.sum)
      ⟨subTotal A P.length τ b,subTotal A P.length τ a⟩ := by
  obtain ⟨X,hX,hx⟩ := (load_extremes H).low
  obtain ⟨Y,hY,hy⟩ := (load_extremes H).high
  refine ⟨⟨Y,hY,congrArg _ hy⟩,⟨X,hX,congrArg _ hx⟩,?_⟩
  intro Z hZ
  have hh : 0≤4*τ.sum := by positivity
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_right hZ.2.2 _) hh) _,
    sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_right hZ.2.1 _) hh) _⟩

theorem signed_iff (A : Buried.Range) (ht : 0≤τ.sum) :
    (∃ u, Covers (Domain P a b) (fun X => subTotal A P.length τ X.sum) u R) ↔
    2*τ.sum*(b-a)≤R := by
  rw [span_optimum (signed_limits H A ht),Span.radius]
  simp only [subTotal]
  ring_nf

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.signed_value
#print axioms Kasumi.PressureBox.true_error
#print axioms Kasumi.PressureBox.signed_limits
#print axioms Kasumi.PressureBox.signed_iff
