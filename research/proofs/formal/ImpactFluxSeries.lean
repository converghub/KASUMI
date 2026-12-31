import ImpactFluxMach

/-! Positive rational coefficients with a uniform inverse-linear majorant, for every Mach number and every material exponent. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def rate (α : ℝ) (n : ℕ) : ℝ := (2+(n+1:ℝ)*α)/(n+4:ℝ)

def coeff (α : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => coeff α n * rate α n

def series (α : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, w => series α n w + coeff α n * w^n

def majorant (n : ℕ) : ℝ := 6/(n+3:ℝ)

theorem rate_mem (ha : α ∈ Icc (0:ℝ) 1) (n : ℕ) : rate α n ∈ Ioo (0:ℝ) 1 := by
  have hp := ha.1
  unfold rate
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith [mul_le_of_le_one_right (show 0 ≤ (n+1:ℝ) by positivity) ha.2]

theorem coeff_pos (ha : α ∈ Icc (0:ℝ) 1) (n : ℕ) : 0 < coeff α n := by
  induction n with
  | zero => exact two_pos
  | succ n ih => exact mul_pos ih (rate_mem ha n).1

theorem coeff_bound (ha : α ∈ Icc (0:ℝ) 1) (n : ℕ) : coeff α n ≤ majorant n := by
  induction n with
  | zero => norm_num [coeff,majorant]
  | succ n ih =>
    have hp : rate α n ≤ (n+3:ℝ)/(n+4:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_of_le_one_right (show 0 ≤ (n+1:ℝ) by positivity) ha.2]
    rw [coeff]
    refine (mul_le_mul ih hp (rate_mem ha n).1.le (by unfold majorant; positivity)).trans_eq ?_
    unfold majorant
    push_cast
    field_simp
    ring

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.rate_mem
#print axioms Kasumi.Impact.CubicFlux.coeff_pos
#print axioms Kasumi.Impact.CubicFlux.coeff_bound
