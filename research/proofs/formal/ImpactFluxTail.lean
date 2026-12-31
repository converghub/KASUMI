import ImpactFluxDeficit

/-! A single rational tail. The sign of the differential residual does not require evaluating a real power. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def liftTail (α : ℝ) (n : ℕ) (t w : ℝ) :=
  base α n w + step α n w/(1-t*w)

def factor (α : ℝ) (n : ℕ) (t w : ℝ) :=
  ((n+4:ℝ)*(t-rate α n)*(1-t*w) + t*(t-α)*w)

theorem tail_residual (α : ℝ) (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Ico (0:ℝ) 1) :
    ∃ v, HasDerivAt (liftTail α n t) v w ∧
      residual α w (liftTail α n t w) v = step α n w/(1-t*w)^2 * factor α n t w := by
  obtain ⟨v,hv,he⟩ := base_residual α w n
  have hz := denom_pos ht hw
  refine ⟨_,hv.add ((step_d α n w).div
    (((hasDerivAt_id' w).const_mul t).const_sub 1) hz.ne'),?_⟩
  have hrate : (n+4:ℝ)*(t-rate α n) = (n+4:ℝ)*t-(2+(n+1:ℝ)*α) := by
    rw [mul_sub,rate,mul_div_cancel₀ _ (by positivity)]
  rw [factor,hrate,liftTail,residual,step,pow_succ w (n+2)]
  rw [residual] at he
  field_simp
  linear_combination (1-t*w)^5*he

theorem step_pos (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : 0 < w) :
    0 < step α n w :=
  mul_pos (mul_pos (foundation_pos ha) (coeff_pos (Ioo_subset_Icc_self ha) n))
    (pow_pos hw _)

theorem tail_test (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ Ioo 0 w, ∃ c > (0:ℝ), liftTail α n t w-kernel α w = c*factor α n t x := by
  have h0 : liftTail α n t 0 = 1 := by simp [liftTail,base_zero,step]
  obtain ⟨x,hx,c,hc,he⟩ := residual_test ha hw h0 (fun z hz => by
    obtain ⟨v,hv,_⟩ := tail_residual α n ht hz
    exact ⟨v,hv⟩)
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hw.2⟩
  obtain ⟨v,hv,h⟩ := tail_residual α n ht hx'
  refine ⟨x,hx,c*(step α n x/(1-t*x)^2),mul_pos hc (div_pos (step_pos ha n hx.1)
    (sq_pos_of_pos (denom_pos ht hx'))),?_⟩
  rw [he,hv.deriv,h,mul_assoc]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.tail_residual
#print axioms Kasumi.Impact.CubicFlux.step_pos
#print axioms Kasumi.Impact.CubicFlux.tail_test
