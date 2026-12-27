import BoxOrder

/-! The exact rational reader returns a first acceptable order for every positive allowance, and can also accept zero allowance. Its actual six terms, balance and error bounds refer to the original measured flow. -/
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


def selectReceipt (q : QInput) (P : List (Span ℚ)) (a b ε : ℚ) : Option Receipt :=
  if permitted q P a b && decide (0≤ε) then
    let o := run P a b
    if 0<budget q a b o ε then some (issue q a b o (order q a b o ε))
    else if costAt q 0 ≤ budget q a b o ε then some (issue q a b o 0)
    else none
  else none

structure Minimal (q : QInput) (P : List (Span ℚ)) (a b ε : ℚ) (u : Receipt) : Prop where
  ok : Issuable q P a b
  issued : u=receipt q P a b u.order
  meets : u.bound≤u.exactRisk+ε
  first : ∀ m, m<u.order → u.exactRisk+ε < (receipt q P a b m).bound

theorem minimal {u : Receipt} (hs : selectReceipt q₁ P₁ a₁ b₁ η₀=some u) :
    Minimal q₁ P₁ a₁ b₁ η₀ u := by
  simp only [selectReceipt,Bool.and_eq_true,decide_eq_true_eq,permit] at hs
  split at hs
  · rename_i hh
    simp only [Bool.and_eq_true,decide_eq_true_eq,permit] at hh
    split at hs
    · rename_i hm
      obtain ⟨_,hp,hf⟩ := first_order _ _ _ hh.1.valid hm
      apply Option.some.inj at hs
      subst u
      refine ⟨hh.1,rfl,(goal_iff _ _ _ _ hh.2).mpr hp,?_⟩
      intro m h
      exact lt_of_not_ge (fun hu => (not_le.mpr (hf m h)) ((goal_iff _ _ _ m hh.2).mp hu))
    split at hs
    · rename_i hm
      apply Option.some.inj at hs
      subst u
      exact ⟨hh.1,rfl,(goal_iff _ _ _ _ hh.2).mpr hm,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    contradiction
  contradiction

include i
theorem returns (h : 0<η₀) :
    ∃ u, selectReceipt q₁ P₁ a₁ b₁ η₀=some u := by
  have hp := (permit _ _ _ _).mpr i
  simp [selectReceipt,hp,h.le,extra_room _ _ _ _ i h]

theorem honest {u : Receipt} (hs : selectReceipt q₁ P₁ a₁ b₁ η₀=some u) :
    let e := asTerms u.estimate
    (∀ X (hx : X∈Domain (boxes P₁) (a₁:ℝ) (b₁:ℝ)), Within u.bound
      (exactTerms D₀ α₀ L hL B₀ y₀ (trainOf i.subs hx) (qSteps q₁)) e) ∧
    closeSum e=q₁.count*changeU (asRange q₁ i.valid) predictor (qSteps q₁) ∧
    (u.exactRisk:ℝ)=4*(qSteps q₁).sum*worst (boxes P₁) (a₁:ℝ) b₁ ∧
    u.exactRisk≤u.bound ∧ u.bound≤u.exactRisk+η₀ := by
  have hp := minimal _ _ _ _ hs
  dsimp only
  refine ⟨?_,?_,?_,?_,hp.meets⟩
  · rw [hp.issued]
    exact six_device D₀ α₀ L hL B₀ y₀ _ _ _ _ i _
  · rw [hp.issued]
    exact (optimal_receipt _ _ _ _ i _).2.2.2.2
  · rw [hp.issued]
    exact (boundQ _ _ _ _ _).2.1
  rw [hp.issued]
  exact (solver_cost _ _ _ _ i _).2.2.1

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.minimal
#print axioms Kasumi.PressureBox.returns
#print axioms Kasumi.PressureBox.honest
