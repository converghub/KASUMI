import ImpactFluxSeries
import ImpactFluxODE

/-! Exact residual of the truncation. Its entire defect is the next monomial. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def base (α : ℝ) (n : ℕ) (w : ℝ) :=
  start α w + foundation α*w^3 * series α n w

def step (α : ℝ) (n : ℕ) (w : ℝ) :=
  foundation α*coeff α n*w^(n+3)

theorem base_step (α : ℝ) (n : ℕ) :
    base α (n+1) = fun w => base α n w + step α n w := by
  ext w
  rw [base,series,base,step,pow_add]
  ring

theorem base_zero (α : ℝ) (n : ℕ) : base α n 0 = 1 := by
  simp [base,start]

theorem step_d (α : ℝ) (n : ℕ) (w : ℝ) :
    HasDerivAt (step α n)
      (foundation α*coeff α n*((n+3:ℝ)*w^(n+2))) w := by
  convert (((hasDerivAt_id' w).pow (n+3)).const_mul (foundation α*coeff α n)) using 1
  push_cast
  simp

theorem base_residual (α w : ℝ) (n : ℕ) :
    ∃ v, HasDerivAt (base α n) v w ∧
      residual α w (base α n w) v =
        -(n+3:ℝ)*foundation α*coeff α n*w^(n+2) := by
  induction n with
  | zero =>
    have he : base α 0 = start α := by ext; simp [base,series]
    have hd := hasDerivAt_id' w
    rw [he]
    refine ⟨_,(((hd.const_mul (2*(1-α))).const_add 1).add
      ((hd.pow 2).const_mul (3*foundation α))),?_⟩
    rw [residual,start,coeff,foundation]
    push_cast
    ring
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih
    rw [base_step]
    refine ⟨_,hv.add (step_d α n w),?_⟩
    have hc : ((n+1:ℝ)+3)*coeff α (n+1) = (2+(n+1:ℝ)*α)*coeff α n := by
      rw [coeff,rate]
      field_simp
      ring
    simp only [residual,step,show n+1+2 = n+3 by rfl, pow_succ w (n+2)]
    push_cast
    rw [residual] at he
    linear_combination he + foundation α*w^(n+2)*w*hc

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.base_step
#print axioms Kasumi.Impact.CubicFlux.base_zero
#print axioms Kasumi.Impact.CubicFlux.step_d
#print axioms Kasumi.Impact.CubicFlux.base_residual
