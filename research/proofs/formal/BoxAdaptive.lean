import BoxTube

/-! Exact optimal risk in the mixed pressure and solver-interval model. A clipped shift attains the larger of two lower bounds. This gives a sharp early stopping rule. -/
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


variable {E V η ρ : ℝ}

theorem adjusted_closes (P : List (Span ℝ)) (a b : ℝ) (A : Buried.Range)
    (τ : List ℝ) (V η : ℝ) :
    closeSum (adjusted P a b A τ V η)=P.length*changeU A predictor τ := by
  rw [adjusted,vary_closes]
  exact (sheet_closes _ _ _ _ _).2.2.2

include H

theorem adjusted_possible (A : Buried.Range) (ht : 0≤τ.sum) (V : ℝ) (he : 0≤η) :
    compatible P a b A τ V η (adjusted P a b A τ V η) := by
  obtain ⟨X,hX,hp⟩ := (six_attain H A ht).1
  have hf := interval_guard H ht he (z:=0) (by rwa [abs_zero]) hX.2
  refine ⟨X,hX,V+offsetEnergy P a b τ.sum η,by rw [add_sub_cancel_left];exact hf.1,?_⟩
  rw [adjusted,hp];rfl

theorem adjusted_bound (A : Buried.Range) (ht : 0≤τ.sum) (V : ℝ) (he : 0≤η)
    (hR : robustRadius P a b τ.sum η≤R) :
    robust P a b A τ V η (adjusted P a b A τ V η) R := by
  intro X hX E hE
  have hr := (show 4*τ.sum*worst P a b≤robustRadius P a b τ.sum η from le_max_left _ _).trans hR
  have hp := (six_attain H A ht).2.2 X hX
  have hg := interval_guard H ht he hE hX.2
  refine ⟨hp.work.trans hr,hp.shock.trans hr,hp.friction.trans hr,?_,?_,hp.iterate.trans hr⟩
  · apply le_trans _ hR
    apply le_of_eq_of_le _ hg.2.2
    congr 1
    simp only [atEnergy,adjusted,vary,bestSheet,physical,sheet];ring
  · apply le_trans _ hR
    rw [abs_sub_comm]
    apply le_of_eq_of_le _ hg.2.1
    congr 1
    simp only [atEnergy,adjusted,vary,bestSheet,physical,sheet];ring

theorem robust_iff (ht : 0≤τ.sum) (he : 0≤η) :
    (∃ u, compatible P a b A τ V η u ∧ robust P a b A τ V η u R) ↔
      robustRadius P a b τ.sum η≤R :=
  ⟨fun ⟨_,hc,hp⟩ => tube_lower H ht hc hp,
    fun hr => ⟨_,adjusted_possible H _ ht V he, adjusted_bound H _ ht V he hr⟩⟩

omit H in
theorem stop_exactly :
    robustRadius P a b t η=4*t*worst P a b ↔
    η≤4*t*(worst P a b-(b-a)/2) := by
  rw [robustRadius,max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.adjusted_closes
#print axioms Kasumi.PressureBox.adjusted_possible
#print axioms Kasumi.PressureBox.adjusted_bound
#print axioms Kasumi.PressureBox.robust_iff
#print axioms Kasumi.PressureBox.stop_exactly
