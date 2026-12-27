import BoxShock

/-! The estimator uses only rational operations at rational inputs. It need not construct the individual pressures realizing the estimates. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable (H : Range P a b)
include H

theorem realizable : ∃ X∈Domain P a b, X.sum=chooseLoad P a b ∧
    total heat X=chooseHeat P a b ∧ Common (Domain P a b) List.sum (total heat) 1
      (chooseLoad P a b) (chooseHeat P a b) (chooseLoad P a b-chooseHeat P a b) (worst P a b) := by
  obtain ⟨X,hX,h₁,h₂,h⟩ := attain H convex_heat continuous_heat gentle_heat _ (profile H)
  rw [h₁,h₂,one_mul] at h
  exact ⟨X,hX,h₁,h₂,h⟩

theorem optimum :
    (∃ x y, Common (Domain P a b) List.sum (total heat) 1 x y (x-y) r) ↔
      worst P a b≤r := by
  simpa only [one_mul] using (exact (r:=r) (profile H))

theorem actual_optimum :
    physicalCenter (Domain P a b) heat 1 r ↔ worst P a b≤r :=
  constrained H convex_heat continuous_heat gentle_heat _ (profile H)

theorem nonneg : 0≤worst P a b :=
  (price_nonneg (profile H)).trans (price (profile H)).1

theorem price_one : free (envelope P a b)≤worst P a b ∧
    worst P a b≤4/3*free (envelope P a b) :=
  ⟨(price (profile H)).1,universal (profile H)⟩

theorem diagnostic (h : x∈Icc a b) :
    (∃ X∈Domain P a b, X.sum=x ∧ total heat X=y) ↔
    y∈Icc (total heat (flat P x)) (total heat (pack P x)) := by
  have hv := values H convex_heat continuous_heat h
  exact ⟨fun ⟨X,hX,h₁,h₂⟩ => h₂ ▸ hv.1.encloses X ⟨hX,h₁⟩,
    fun hy => by
      obtain ⟨X,⟨hX,h₁⟩,h₂⟩ := hv.2 y hy
      exact ⟨X,hX,h₁,h₂⟩⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.realizable
#print axioms Kasumi.PressureBox.optimum
#print axioms Kasumi.PressureBox.actual_optimum
#print axioms Kasumi.PressureBox.nonneg
#print axioms Kasumi.PressureBox.price_one
#print axioms Kasumi.PressureBox.diagnostic
