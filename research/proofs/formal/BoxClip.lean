import BoxSigned
import BoxExample

/-! Intersect the observation on the sum with the interval of possible sums, and return a sharp enclosure for the aggregate numerical error. -/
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


theorem intersect_sum (P : List (Span ℝ)) (a b : ℝ) :
    Domain P a b=Domain P (max a (base P)) (min b (top P)) := by
  ext X
  constructor
  · rintro ⟨hx,ha,hb⟩
    have hh := sum_allowed hx
    exact ⟨hx,max_le ha hh.1,le_min hb hh.2⟩
  rintro ⟨hx,ha,hb⟩
  exact ⟨hx,(le_max_left _ _).trans ha,hb.trans (min_le_left _ _)⟩

theorem clipped_sumQ (P : List (Span ℚ)) (a b : ℚ) :
    Domain (boxes P) (a:ℝ) b =
    Domain (boxes P) ((max a (base P):ℚ):ℝ) ((min b (top P):ℚ):ℝ) := by
  rw [Rat.cast_max,Rat.cast_min,baseQ,topQ,intersect_sum (boxes P) (a:ℝ) b]

theorem empty_sum (h : min b (top P)<max a (base P)) :
    Domain P a b=∅ := by
  rw [intersect_sum]
  ext X
  exact ⟨fun hx => (not_le.mpr h (hx.2.1.trans hx.2.2)).elim, fun hx => hx.elim⟩

def combinedRange (q : QInput) (a b : ℚ) : Span ℚ :=
  let F := q.count*(qHeat q 0).predictorHeat
  let c := 4*q.steps.sum
  ⟨F-c*(b+3*q.count),F-c*(a+3*q.count)⟩

include i
theorem combinedQ :
    Exact (Domain (boxes P₁) a₁ b₁) (fun X =>
      subTotal (asRange q₁ i.valid) (boxes P₁).length (qSteps q₁) X.sum)
        (liftSpan (combinedRange q₁ a₁ b₁)) := by
  have ht := (allowed_time (qSchedule q₁ i.valid)).1
  have hh := signed_limits i.range (asRange q₁ i.valid) ht
  simpa [liftSpan,combinedRange,subTotal,i.n,(qHeat_cast q₁ i.valid 0).predictorHeat,qSteps] using hh

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.intersect_sum
#print axioms Kasumi.PressureBox.clipped_sumQ
#print axioms Kasumi.PressureBox.empty_sum
#print axioms Kasumi.PressureBox.combinedQ
