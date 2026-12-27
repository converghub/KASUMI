import HermiteNumerator

/-! The two semidefinite endpoints determine the entire heat interval, every intermediate value and the error of every point estimate. -/
noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}
open SlipShock (I)
variable {A : Train a} (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (hn : 0 < N) (hs : 0 ≤ s)
variable {c d : ℝ} (h₀ : R 0=4*N)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) {t : ℝ}
  (ht : t ∈ Set.Icc 0 (window a)) (hn₂ : 2 ≤ N)

open Set

structure Limits (a : Range) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) (l u : ℝ) : Prop where
  ordered : l ≤ u
  exact : ∀ c, Slice a N s ε R c ↔ c ∈ Icc l u

variable {l u : ℝ} (h : Limits a N s ε R l u)
include h
theorem limits_bounds :
    floorP a N ≤ l ∧ u ≤ ceilingP a N :=
  ⟨((h.exact l).mpr (left_mem_Icc.mpr h.ordered)).1.1,
   ((h.exact u).mpr (right_mem_Icc.mpr h.ordered)).1.2⟩

theorem limits_first : 0 < l :=
  (floor_pos ..).trans_le (limits_bounds h).1

theorem limits_factor (ht₀ : 0 ≤ t) (hn : 0 < N) : 0 ≤ numerator a N s t R := by
  have hv := positive_factor ((h.exact l).mpr (left_mem_Icc.mpr h.ordered)) hn
  unfold numerator
  positivity

omit h in
theorem available (hn : 0 < N) (hs : 0 ≤ s) :
    (∃ x, Slice a N s ε R x) ↔ ∃ l u, Limits a N s ε R l u := by
  constructor
  · intro h₁
    obtain ⟨x,z,hx,hz⟩ := interval_of_inputs hn hs h₁
    exact ⟨x,z,⟨hx,hz⟩⟩
  rintro ⟨x,z,h₁⟩
  exact ⟨x,(h₁.exact x).mpr (left_mem_Icc.mpr h₁.ordered)⟩

include h₀ hn₂ hs ht
theorem range_exact (q : ℝ) :
    (∃ A : Train a, FitsScan D b y α A N s ε R ∧ q=readShock D b y α L hL A t) ↔
      q ∈ Icc (heat a N s t R u) (heat a N s t R l) := by
  rw [heat_range D b y α hs h₀ L hL ht hn₂,←combined (limits_first h) h.ordered (limits_factor h ht.1 (by omega))]
  simp_rw [h.exact]

theorem conditional (x K : ℝ) :
    (∀ A : Train a, FitsScan D b y α A N s ε R → |readShock D b y α L hL A t-x| ≤ K) ↔
     (heat a N s t R l-heat a N s t R u)/2+
       |x-(heat a N s t R l+heat a N s t R u)/2| ≤ K := by
  have he := range_exact D b y α hs h₀ L hL ht hn₂ h
  have hu := decreasing (limits_first h) h.ordered (limits_factor h ht.1 (by omega))
  constructor
  · intro hx
    obtain ⟨A,hA,ha⟩ := (he _).mpr (left_mem_Icc.mpr hu)
    obtain ⟨B,hB,hb⟩ := (he _).mpr (right_mem_Icc.mpr hu)
    have h₁ := (abs_le.mp (hx A hA)).1
    have h₂ := (abs_le.mp (hx B hB)).2
    rw [←le_sub_iff_add_le',abs_le]
    constructor <;> linarith only [ha,hb,h₁,h₂]
  intro hx A hA
  have hq := (he _).mp ⟨A,hA,rfl⟩
  rw [←le_sub_iff_add_le',abs_le] at hx
  exact abs_le.mpr ⟨by linarith only [hx.2,hq.1],by linarith only [hx.1,hq.2]⟩

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.limits_bounds
#print axioms Kasumi.Buried.Hermite.limits_first
#print axioms Kasumi.Buried.Hermite.limits_factor
#print axioms Kasumi.Buried.Hermite.available
#print axioms Kasumi.Buried.Hermite.range_exact
#print axioms Kasumi.Buried.Hermite.conditional
