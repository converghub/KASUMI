import GeneralFibre

/-! Exact deterministic minimax radius with one extra tagged thermal
measurement. The upper bound is realized by an actual family member. -/
noncomputable section
namespace Kasumi.General.Active
open Coupled Set

def decode (D k ε y : ℝ) :=
  if D/2 ≤ ε/k then D/2 else min D (max 0 ((y-2)/k))

theorem feasible {D : ℝ} (hD : 0 ≤ D) (k ε y : ℝ) : decode D k ε y ∈ Icc 0 D := by
  unfold decode
  split
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨le_min hD (le_max_left _ _), min_le_left _ _⟩

theorem accuracy {D k ε u y : ℝ} (hk : 0 < k) (hu : u ∈ Icc 0 D)
    (hy : |y-(2+k*u)| ≤ ε) :
    |decode D k ε y - u| ≤ min (D/2) (ε/k) := by
  unfold decode
  split
  · rename_i he
    rw [min_eq_left he, abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  · rename_i he
    rw [min_eq_right (le_of_not_ge he), abs_le]
    have h : 0 ≤ ε/k := div_nonneg ((abs_nonneg _).trans hy) hk.le
    have a : u - ε/k ≤ (y-2)/k := by
      rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
      linarith only [(abs_le.mp hy).1]
    have b : (y-2)/k ≤ u + ε/k := by
      rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne']
      linarith only [(abs_le.mp hy).2]
    have h₁ := le_min ((sub_le_self u h).trans hu.2) (a.trans (le_max_right 0 _))
    have h₂ := min_le_of_right_le (a := D) (max_le (add_nonneg hu.1 h) b)
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

variable (p : Flow Bool Vec (Unit ⊕ Bool)) {φ : Scalar} (M : ℝ) {D : ℝ}

theorem distance (h : Admissible p φ) (w : 0 < p.geo.window φ)
    (d : Readouts) {u v : ℝ} (hu : u ∈ Icc 0 D) (hv : v ∈ Icc 0 D) (i : Fin 8) :
    |(family p φ M D u).eight φ d i - (family p φ M D v).eight φ d i| ≤ |u-v| := by
  obtain ⟨u₂,u₃⟩ := allocation p M h w d u hu
  obtain ⟨v₂,v₃⟩ := allocation p M h w d v hv
  by_cases h₂ : i = 2
  · rw [h₂, u₂, v₂, add_sub_add_left_eq_sub]
  by_cases h₃ : i = 3
  · rw [h₃, u₃, v₃, sub_sub_sub_cancel_left, abs_sub_comm]
  rw [(indistinguishable p M w d u v hu hv).2.2.2.2 i h₂ h₃, sub_self, abs_zero]
  exact abs_nonneg _

theorem minimax (h : Admissible p φ) (w : 0 < p.geo.window φ) (d : Readouts)
    {x : X} (ht : 0 < x 0) (hD : 0 ≤ D) {ε : ℝ} (he : 0 ≤ ε) (B : ℝ) :
    (∃ g : ℝ → Fin 8 → ℝ, ∀ u ∈ Icc 0 D, ∀ y : ℝ,
      |y - sensor x (family p φ M D u)| ≤ ε →
        ∀ i, |g y i - (family p φ M D u).eight φ d i| ≤ B) ↔
      min (D/2) (ε / (x 0 / p.geo.window φ)) ≤ B := by
  let k := x 0 / p.geo.window φ
  have hk : 0 < k := div_pos ht w
  constructor
  · rintro ⟨g,hg⟩
    let R := min (D/2) (ε/k)
    have hn : 0 ≤ R := le_min (by positivity) (by positivity)
    have ha : 0 ∈ Icc 0 D := ⟨le_rfl,hD⟩
    have hb : 2*R ∈ Icc 0 D :=
      ⟨by positivity, by linarith only [show R ≤ D/2 from min_le_left _ _]⟩
    let y := 2 + k*R
    have l : 0 ≤ k*R := mul_nonneg hk.le hn
    have z : k*R ≤ ε := by
      rw [mul_comm, ← le_div_iff₀ hk]
      exact min_le_right _ _
    have err (u : ℝ) (hu : u ∈ Icc 0 D) (v : u = 0 ∨ u = 2*R) :
        |y - sensor x (family p φ M D u)| ≤ ε := by
      rw [reading _ _ w u x hu, abs_le]
      change -ε ≤ 2+k*R - (2+k*u) ∧ 2+k*R - (2+k*u) ≤ ε
      rcases v with rfl|rfl <;> constructor <;> linarith only [l,z]
    have u := (abs_le.mp (hg 0 ha y (err _ ha (Or.inl rfl)) 2)).2
    have v := (abs_le.mp (hg (2*R) hb y (err _ hb (Or.inr rfl)) 2)).1
    rw [(allocation p M h w d _ ha).1] at u
    rw [(allocation p M h w d _ hb).1] at v
    change R ≤ B
    linarith only [u,v]
  · intro hb
    refine ⟨fun y => (family p φ M D (decode D k ε y)).eight φ d, ?_⟩
    intro u hu y hy i
    rw [reading _ _ w u x hu] at hy
    exact (distance _ M h w d (feasible hD k ε y) hu i).trans ((accuracy hk hu hy).trans hb)

end Kasumi.General.Active
#print axioms Kasumi.General.Active.feasible
#print axioms Kasumi.General.Active.accuracy
#print axioms Kasumi.General.Active.distance
#print axioms Kasumi.General.Active.minimax
