import ImpactAdaptiveHistory

/-! A local strict bound on a star-shaped set rules out an escape in any target coordinate. The set of physical states itself need not be star-shaped. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


def Star (P : (J → ℝ) → Prop) :=
  ∀ v, P v → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → P (t • v)

theorem trap {P : (J → ℝ) → Prop} (ha : 0 < a) (hs : Star P)
    (h : ∀ v, P v → (∀ j, |G j v| ≤ a) → ∀ j, |G j v| < a)
    (hv : P v) : ∀ j, |G j v| ≤ a := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |G i v|) univ_nonempty
  by_cases hn : |G i v| ≤ a
  · exact fun j => (hi j (mem_univ _)).trans hn
  have hp := ha.trans (lt_of_not_ge hn)
  let t := a / |G i v|
  have ht : 0 ≤ t := (div_pos ha hp).le
  have hu : t ≤ 1 := (div_le_one hp).mpr (le_of_not_ge hn)
  have he (j) : |G j (t • v)| = t * |G j v| := by
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg ht]
  have hr : t * |G i v| = a := div_mul_cancel₀ _ hp.ne'
  have hb (j) : |G j (t • v)| ≤ a := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hi j (mem_univ _)) ht).trans_eq hr
  have hf := h _ (hs _ hv t ht hu) hb i
  rw [he,hr] at hf
  exact (lt_irrefl _ hf).elim

theorem balance {s t R : ℝ} (hu : |s-t| ≤ R) (hl : |(-s)-t| ≤ R) :
    |s|+|t| ≤ R := by
  rcases abs_le.mp hu with ⟨h₁,h₂⟩
  rcases abs_le.mp hl with ⟨h₃,h₄⟩
  rcases le_total 0 s with hs|hs <;> rcases le_total 0 t with ht|ht <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hs,ht] <;> linarith

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.trap
#print axioms Kasumi.Impact.Port.Adaptive.balance
