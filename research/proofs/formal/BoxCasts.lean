import BoxTest

/-! Transfer the exact sorted water-level computation, including zero slope and coinciding events, into the real model. -/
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


def liftSpan (I : Span ℚ) : Span ℝ := ⟨I.lo,I.hi⟩
def liftLimits (C : Limits ℚ) : Limits ℝ := ⟨liftSpan C.load,liftSpan C.heat,liftSpan C.work⟩
def boxes (P : List (Span ℚ)) := P.map liftSpan
def liftJump (k : ℚ × ℚ) : ℝ × ℝ := (k.1,k.2)
def vector (X : List ℚ) := X.map (Rat.cast (K:=ℝ))

theorem sumQ (X : List ℚ) : (X.sum : ℝ)=(vector X).sum := by
  induction X with
  | nil => simp [vector]
  | cons x X ih => simp [vector] at ih ⊢

theorem eventsQ (P : List (Span ℚ)) :
    (events P).map liftJump=events (boxes P) := by
  induction P with
  | nil => rfl
  | cons I P ih =>
    change (_:: _:: _).map _=events (liftSpan I::boxes P)
    simp [events,liftSpan,liftJump,ih]

theorem sortedQ (P : List (Span ℚ)) :
    (sortedEvents P).map liftJump=sortedEvents (boxes P) := by
  unfold sortedEvents
  rw [List.map_mergeSort (s:=ascending),eventsQ]
  intro a _ b _
  simp [ascending,liftJump]

theorem firstQ (P : List (Span ℚ)) : ((first P:ℚ):ℝ)=first (boxes P) := by
  induction P with
  | nil => norm_num [boxes,first]
  | cons I P ih => simp [boxes,first,liftSpan] at ih ⊢;rw [ih]

theorem baseQ (P : List (Span ℚ)) : ((base P:ℚ):ℝ)=base (boxes P) := by
  rw [base,sumQ]
  simp [base,boxes,vector,liftSpan,Function.comp_def]

theorem topQ (P : List (Span ℚ)) : ((top P:ℚ):ℝ)=top (boxes P) := by
  rw [top,sumQ]
  simp [top,boxes,vector,liftSpan,Function.comp_def]

theorem sweepQ (T : Jumps ℚ) (s c m y : ℚ) :
    ((sweep s T c m y:ℚ):ℝ)=sweep (s:ℝ) (T.map liftJump) c m y := by
  induction T generalizing c m y with
  | nil => simp [sweep,root,apply_ite Rat.cast]
  | cons e T ih =>
    simp only [sweep,List.map_cons,liftJump]
    by_cases h : s≤c+m*e.1
    · have h₁ : (s:ℝ)≤(c:ℝ)+m*(e.1:ℝ) := by exact_mod_cast h
      simp [h,h₁,root,apply_ite Rat.cast]
    · have h₁ : ¬ (s:ℝ)≤(c:ℝ)+m*(e.1:ℝ) := by exact_mod_cast h
      rw [if_neg h,if_neg h₁,ih];push_cast;rfl

theorem solveQ (P : List (Span ℚ)) (s : ℚ) :
    ((solve P s:ℚ):ℝ)=solve (boxes P) (s:ℝ) := by
  rw [solve,sweepQ,sortedQ,baseQ,firstQ,Rat.cast_zero];rfl

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.sumQ
#print axioms Kasumi.PressureBox.eventsQ
#print axioms Kasumi.PressureBox.sortedQ
#print axioms Kasumi.PressureBox.firstQ
#print axioms Kasumi.PressureBox.baseQ
#print axioms Kasumi.PressureBox.topQ
#print axioms Kasumi.PressureBox.sweepQ
#print axioms Kasumi.PressureBox.solveQ
