import BoxCasts

/-! Rational extrema and radii equal their exact real definitions. -/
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


theorem flatQ (P : List (Span ℚ)) (s : ℚ) :
    vector (flat P s) = flat (boxes P) (s:ℝ) := by
  rw [flat,flat,←solveQ]
  simp [vector,rowAt,boxes,pin,liftSpan,Function.comp_def]

theorem drainQ (P : List (Span ℚ)) (d : ℚ) :
    vector (drain P d) = drain (boxes P) (d:ℝ) := by
  induction P generalizing d with
  | nil => rfl
  | cons I P ih =>
    simp only [drain,boxes,List.map_cons,liftSpan,vector] at ih ⊢
    rw [ih]
    simp

theorem packQ (P : List (Span ℚ)) (s : ℚ) :
    vector (pack P s) = pack (boxes P) (s:ℝ) := by
  simp [pack,drainQ,topQ]

theorem totalQ (X : List ℚ) :
    ((total heat X:ℚ):ℝ) = total heat (vector X) := by
  rw [total,sumQ]
  simp [total,vector,Function.comp_def,heat]

theorem envelopeQ (P : List (Span ℚ)) (a b : ℚ) :
    liftLimits (envelope P a b)=envelope (boxes P) (a:ℝ) (b:ℝ) := by
  simp only [liftLimits,envelope,balanced,segments,complementRange,liftSpan,Rat.cast_sub,
    totalQ,flatQ,packQ]

theorem freeQ (C : Limits ℚ) :
    ((free C:ℚ):ℝ)=free (liftLimits C) := by
  simp [free,liftLimits,Span.radius,liftSpan]

theorem coherentQ (C : Limits ℚ) :
    ((coherent 1 C:ℚ):ℝ)=coherent 1 (liftLimits C) := by
  simp [coherent,liftLimits,freeQ,liftSpan]

theorem worstQ (P : List (Span ℚ)) (a b : ℚ) :
    ((worst P a b:ℚ):ℝ)=worst (boxes P) (a:ℝ) (b:ℝ) := by
  rw [worst,coherentQ,envelopeQ]
  rfl

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.flatQ
#print axioms Kasumi.PressureBox.drainQ
#print axioms Kasumi.PressureBox.packQ
#print axioms Kasumi.PressureBox.totalQ
#print axioms Kasumi.PressureBox.envelopeQ
#print axioms Kasumi.PressureBox.freeQ
#print axioms Kasumi.PressureBox.coherentQ
#print axioms Kasumi.PressureBox.worstQ
