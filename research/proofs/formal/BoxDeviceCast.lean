import BoxDevice

/-! The six emitted rational values are exactly the interval-adjusted report. -/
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


def receipt (q : QInput) (P : List (Span ℚ)) (a b : ℚ) (n : ℕ) :=
  issue q a b (run P a b) n

theorem boundQ :
    let o := receipt q₁ P₁ a₁ b₁ k
    (o.bound:ℝ)=robustRadius (boxes P₁) (a₁:ℝ) b₁ (qSteps q₁).sum o.solver ∧
    (o.exactRisk:ℝ)=4*(qSteps q₁).sum*worst (boxes P₁) (a₁:ℝ) b₁ ∧
    (o.loadRisk:ℝ)=4*(qSteps q₁).sum*((b₁-a₁)/2:ℝ) := by
  simp [receipt,issue,robustRadius,(run_eq P₁ a₁ b₁).2.1,qSteps]

theorem shift_cast :
    let o := receipt q₁ P₁ a₁ b₁ k
    (o.shift:ℝ)=offsetEnergy (boxes P₁) (a₁:ℝ) b₁ (qSteps q₁).sum o.solver := by
  simp [receipt,issue,offsetEnergy,midpointSum,tuneQ,(run_eq P₁ a₁ b₁).2.2.1,qSteps]

include i
theorem report_cast :
    let o := receipt q₁ P₁ a₁ b₁ k
    asTerms o.estimate=adjusted (boxes P₁) (a₁:ℝ) b₁ (asRange q₁ i.valid) (qSteps q₁)
      (midpointQ q₁ k) o.solver := by
  let u := run P₁ a₁ b₁
  let z := receipt q₁ P₁ a₁ b₁ k
  let t := 4*q₁.steps.sum
  change asTerms (shiftQ (qTerms q₁ (qHeat q₁ k) (t*u.heat) (t*(u.load+3*q₁.count))) z.shift) = _
  rw [moveQ,qTerms_cast q₁ i.valid,show (z.shift:ℝ)=_ from shift_cast q₁ P₁ a₁ b₁ k]
  dsimp only [u,t]
  push_cast
  rw [(run_eq P₁ a₁ b₁).2.2.1,(run_eq P₁ a₁ b₁).2.2.2.1,midpointQ_cast q₁ i.valid]
  simp only [direct,assemble,vary,adjusted,sheet,bestSheet,i.n,timeError,qSteps]
  congr 1 <;> ring

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.boundQ
#print axioms Kasumi.PressureBox.shift_cast
#print axioms Kasumi.PressureBox.report_cast
