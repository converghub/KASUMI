import BoxSlack

/-! An exact test for the individual observation, involving the width of each endpoint section only. -/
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


def thickness (P : List (Span K)) (s : K) :=
  total heat (pack P s)-total heat (flat P s)

def widestEnd (P : List (Span K)) (a b : K) :=
  max (thickness P a) (thickness P b)

theorem radius_identity (P : List (Span K)) (a b : K) :
    worst P a b = max (free (envelope P a b)) ((b-a+widestEnd P a b)/3) := by
  unfold worst coherent widestEnd
  rw [max_comm (thickness P a),←max_add_add_left,←max_div_div_right (by norm_num : (0:K)≤3)]
  congr 1
  simp only [envelope,balanced,segments,complementRange,thickness]
  congr 1 <;> ring

theorem penalty_test :
    free (envelope P a b)<worst P a b ↔
      3*free (envelope P a b)-(b-a)<widestEnd P a b := by
  rw [radius_identity,lt_max_iff,or_iff_right (lt_irrefl _),lt_div_iff₀ (by norm_num : (0:ℝ)<3)]
  constructor <;> intro h <;> linarith only [h]

include H
theorem always_free (h : a=b) :
    worst P a b=free (envelope P a b) := by
  exact at_fixed_sum (profile H) h

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.radius_identity
#print axioms Kasumi.PressureBox.penalty_test
#print axioms Kasumi.PressureBox.always_free
