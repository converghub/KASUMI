import ImpactFluxSeries

/-! The next ratio lies between this ratio and the limiting ratio. Both finite and fixed-exponent uniform convergence follow. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem rate_update (α : ℝ) (n : ℕ) :
    rate α (n+1) = ((n+4:ℝ)*rate α n+α)/((n+4:ℝ)+1) := by
  unfold rate
  push_cast
  field_simp
  ring

theorem rate_le (hu : α ≤ u) (hv : rate α n ≤ u) : rate α (n+1) ≤ u := by
  rw [rate_update,div_le_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ n+4 by positivity)]

theorem rate_ge (hu : u ≤ α) (hv : u ≤ rate α n) : u ≤ rate α (n+1) := by
  rw [rate_update,le_div_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ n+4 by positivity)]

def common (α : ℝ) := max α (rate α 0)

theorem common_mem (ha : α ∈ Ioo (0:ℝ) 1) : common α ∈ Ioo (0:ℝ) 1 :=
  ⟨ha.1.trans_le (le_max_left _ _),max_lt ha.2 (rate_mem (Ioo_subset_Icc_self ha) 0).2⟩

theorem common_le (α : ℝ) (n : ℕ) : rate α n ≤ common α := by
  induction n with
  | zero => exact le_max_right _ _
  | succ n ih => exact rate_le (le_max_left _ _) ih

theorem geometric (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    coeff α n ≤ 2*(common α)^n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,pow_succ,← mul_assoc]
    exact mul_le_mul ih (common_le α n) (rate_mem (Ioo_subset_Icc_self ha) n).1.le
      ((coeff_pos (Ioo_subset_Icc_self ha) n).le.trans ih)

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.rate_update
#print axioms Kasumi.Impact.CubicFlux.rate_le
#print axioms Kasumi.Impact.CubicFlux.rate_ge
#print axioms Kasumi.Impact.CubicFlux.common_mem
#print axioms Kasumi.Impact.CubicFlux.common_le
#print axioms Kasumi.Impact.CubicFlux.geometric
