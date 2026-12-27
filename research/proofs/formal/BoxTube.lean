import BoxGuard

/-! An independent interval for the total semidiscrete increment. The same latent value enters the spatial and temporal contributions with opposite signs. -/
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

def vary (u : Components) (e : ℝ) : Components :=
  { u with space := u.space+e, time := u.time-e }

def atEnergy (A : Buried.Range) (n : ℕ) (τ : List ℝ) (X : List ℝ) (E : ℝ) :=
  vary (physical A n τ X) (E-n*changeExact A τ.sum)

def robust (P : List (Span ℝ)) (a b : ℝ) (A : Buried.Range)
    (τ : List ℝ) (V η : ℝ) (u : Components) (R : ℝ) :=
  ∀ X∈Domain P a b, ∀ E, |E-V|≤η → Within R (atEnergy A P.length τ X E) u

def compatible (P : List (Span ℝ)) (a b : ℝ) (A : Buried.Range)
    (τ : List ℝ) (V η : ℝ) (u : Components) :=
  ∃ X∈Domain P a b, ∃ E, |E-V|≤η ∧ atEnergy A P.length τ X E=u

def adjusted (P : List (Span ℝ)) (a b : ℝ) (A : Buried.Range) (τ : List ℝ) (V η : ℝ) :=
  vary (bestSheet P a b A τ) (V+offsetEnergy P a b τ.sum η-P.length*changeExact A τ.sum)

theorem vary_closes (u : Components) (e : ℝ) : closeSum (vary u e)=closeSum u := by
  simp only [closeSum,vary];ring

theorem vary_same (u v : Components) (e : ℝ) :
    Within R (vary u e) (vary v e) ↔ Within R u v := by
  constructor <;> intro h
  all_goals
    have hs := h.space
    have ht := h.time
    refine ⟨h.work,h.shock,h.friction,?_,?_,h.iterate⟩
    · simpa only [vary,add_sub_add_right_eq_sub] using hs
    · simpa only [vary,sub_sub_sub_cancel_right] using ht

theorem space_value (A : Buried.Range) (n : ℕ) (τ : List ℝ) (X : List ℝ) (E : ℝ) :
    (atEnergy A n τ X E).space=E-4*τ.sum*(X.sum+3*n) := by
  simp only [atEnergy,vary,physical,sheet];ring

include H
theorem width_lower (he : 0≤η) (hh : robust P a b A τ V η u₀ R) :
    4*τ.sum*((b-a)/2)+η≤R := by
  obtain ⟨X,hX,hx⟩ := (load_extremes H).low
  obtain ⟨Y,hY,hy⟩ := (load_extremes H).high
  have h₁ := (abs_le.mp (hh X hX (V+η) (by rw [add_sub_cancel_left,abs_of_nonneg he])).space).2
  have h₂ := (abs_le.mp (hh Y hY (V-η) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he])).space).1
  rw [space_value,hx] at h₁
  rw [space_value,hy] at h₂
  linarith only [h₁,h₂]

theorem tube_lower (ht : 0≤τ.sum) (hc : compatible P a b A τ V η u₀)
    (hh : robust P a b A τ V η u₀ R) : robustRadius P a b τ.sum η≤R := by
  obtain ⟨Y,hY,E,hE,rfl⟩ := hc
  refine max_le ((physical_iff (A:=A) H ht).mp ⟨Y,hY,?_⟩) (width_lower H ((abs_nonneg _).trans hE) hh)
  exact fun X hx => (vary_same _ _ _).mp (hh X hx E hE)

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.vary_closes
#print axioms Kasumi.PressureBox.vary_same
#print axioms Kasumi.PressureBox.space_value
#print axioms Kasumi.PressureBox.width_lower
#print axioms Kasumi.PressureBox.tube_lower
