import BoxMach

/-! Affine chart of the six physical and numerical contributions. Here the sum observation is a sum of pressure ratios, never a stagnation pressure. -/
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


def trainOf (hi : inside A.lo A.hi P) (hx : X∈Domain P a b) : Buried.Train A :=
  ⟨X,occupy hi hx.1⟩

def sheet (A : Buried.Range) (n : ℕ) (τ : List ℝ) (g s w : ℝ) : Components where
  compression := 4*τ.sum*(w-n)
  shock := 4*τ.sum*s
  friction := n*(16*τ.sum)
  space := n*changeExact A τ.sum-4*τ.sum*(g+3*n)
  time := n*timeError A τ
  iterate := n*iterError A τ

def physical (A : Buried.Range) (n : ℕ) (τ : List ℝ) (X : List ℝ) :=
  sheet A n τ X.sum (total heat X) (X.sum-total heat X)

theorem grossTotal (T : Buried.Train A) (t : ℝ) :
    gross T t=4*t*(T.points.sum+3*T.points.length) := by
  rw [gross,Buried.testSum]
  congr 1
  generalize T.points = Z
  induction Z with
  | nil => simp
  | cons a X ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]; ring

theorem measured_terms (T : Buried.Train A) (hτ : Schedule A τ) :
    exactTerms D₀ α₀ L hL B₀ y₀ T τ=physical A T.points.length τ T.points := by
  rw [exact_direct _ _ _ _ _ _ _ hτ,Buried.shock_sum _ _ _ _ _ _ _ _ (allowed_time hτ),grossTotal]
  unfold physical sheet assemble timeError
  change Components.mk (_-4*τ.sum*total heat T.points-_) _ _ _ _ _ = _
  congr 1
  ring

theorem model (hx : X∈Domain P a b) (hτ : Schedule A τ) :
    exactTerms D₀ α₀ L hL B₀ y₀ (trainOf hI hx) τ=physical A P.length τ X := by
  rw [measured_terms _ _ _ _ _ _ _ hτ]
  change physical A X.length τ X=_
  rw [hx.1.length_eq]

def balancedSheet (A : Buried.Range) (n : ℕ) (τ : List ℝ) (u : Components) :=
  u.friction=n*(16*τ.sum) ∧ u.time=n*timeError A τ ∧ u.iterate=n*iterError A τ ∧
  closeSum u=n*changeU A predictor τ

theorem sheet_iff (ht : 0<τ.sum) : balancedSheet A n τ (sheet A n τ x y z) ↔ z=x-y := by
  simp only [balancedSheet,sheet,closeSum,timeError,iterError,true_and]
  constructor
  · intro h
    apply mul_left_cancel₀ ht.ne'
    linarith only [h]
  intro hz
  rw [hz];ring

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.grossTotal
#print axioms Kasumi.PressureBox.measured_terms
#print axioms Kasumi.PressureBox.model
#print axioms Kasumi.PressureBox.sheet_iff
