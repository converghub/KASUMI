import BoxDecode

/-! Sharp radius among all six-term reports retaining the three known terms and the balance, or among reports of a single feasible pressure train. Zero integration time is included. -/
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


theorem sheet_closes (A : Buried.Range) (n : ℕ) (τ : List ℝ) (x y : ℝ) :
    balancedSheet A n τ (sheet A n τ x y (x-y)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold sheet closeSum timeError iterError
  simp only;ring

def bestSheet (P : List (Span ℝ)) (a b : ℝ) (A : Buried.Range) (τ : List ℝ) :=
  sheet A P.length τ (chooseLoad P a b) (chooseHeat P a b)
    (chooseLoad P a b-chooseHeat P a b)

include H

theorem six_lower (ht : 0≤τ.sum) (he : protects P a b A τ u₀ R) :
    4*τ.sum*free (envelope P a b)≤R ∧
    (balancedSheet A P.length τ u₀ → 4*τ.sum*worst P a b≤R) := by
  rcases ht.eq_or_lt with h|h
  · obtain ⟨X,hX,_⟩ := realizable H
    have hr := (abs_nonneg _).trans (he X hX).work
    rw [←h,mul_zero,zero_mul,zero_mul]
    exact ⟨hr,fun _ => hr⟩
  have hp : 0<4*τ.sum := by positivity
  have hh := unpack h he
  constructor
  · rw [mul_comm,←le_div_iff₀ hp]
    exact (unconstrained (profile H)).mp ⟨_,_,_,hh⟩
  intro hs
  rw [mul_comm,←le_div_iff₀ hp]
  rw [decode_balance h hs] at hh
  exact (optimum H).mp ⟨_,_,hh⟩

theorem six_attain (A : Buried.Range) (ht : 0≤τ.sum) :
    (∃ X∈Domain P a b, bestSheet P a b A τ=physical A P.length τ X) ∧
    balancedSheet A P.length τ (bestSheet P a b A τ) ∧
    protects P a b A τ (bestSheet P a b A τ) (4*τ.sum*worst P a b) := by
  obtain ⟨X,hX,h₁,h₂,hh⟩ := realizable H
  refine ⟨⟨X,hX,?_⟩,sheet_closes _ _ _ _ _,repack A ht hh le_rfl⟩
  rw [physical,h₁,h₂]
  rfl

theorem physical_iff (ht : 0≤τ.sum) :
    (∃ X∈Domain P a b, protects P a b A τ (physical A P.length τ X) R) ↔
    4*τ.sum*worst P a b≤R := by
  constructor
  · rintro ⟨_,_,hp⟩
    exact (six_lower H ht hp).2 (sheet_closes _ _ _ _ _)
  intro h
  obtain ⟨X,hX,h₁,h₂,hh⟩ := realizable H
  refine ⟨X,hX,?_⟩
  rw [physical,h₁,h₂]
  exact repack _ ht hh h

theorem balanced_iff (ht : 0≤τ.sum) :
    (∃ u, balancedSheet A P.length τ u ∧ protects P a b A τ u R) ↔
    4*τ.sum*worst P a b≤R := by
  refine ⟨fun ⟨_,hb,h⟩ => (six_lower H ht h).2 hb,fun h => ?_⟩
  obtain ⟨_,_,hp⟩ := (physical_iff (A:=A) H ht).mpr h
  exact ⟨_,sheet_closes _ _ _ _ _,hp⟩

include hI hτ
theorem all_six :
    (∃ u, balancedSheet A P.length τ u ∧ ∀ (X) (hx : X∈Domain P a b),
      Within R (exactTerms D₀ α₀ L hL B₀ y₀ (trainOf hI hx) τ) u) ↔
    4*τ.sum*worst P a b≤R := by
  simp only [←protects_iff D₀ α₀ L hL B₀ y₀ hI hτ]
  exact balanced_iff H (allowed_time hτ).1

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.sheet_closes
#print axioms Kasumi.PressureBox.six_lower
#print axioms Kasumi.PressureBox.six_attain
#print axioms Kasumi.PressureBox.physical_iff
#print axioms Kasumi.PressureBox.balanced_iff
#print axioms Kasumi.PressureBox.all_six
