import ImpactFluxMach

/-! An ODE comparison principle. The residual of a polynomial or rational candidate controls its relation to the sole transcendental factor. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem kernel_d (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ico (0:ℝ) 1) :
    HasDerivAt (kernel α) (2*(1-α)*kernel α w/(1-α*w)) w := by
  have hz := denom_pos (Ioo_subset_Icc_self ha) hw
  have h := (power_deriv (2-2/α) hz).comp w (((hasDerivAt_id' w).const_mul α).const_sub 1)
  have hp := ha.1
  convert h using 1
  rw [kernel,rpow_sub_one hz.ne']
  field_simp
  ring

def residual (α w f d : ℝ) := (1-α*w)*d - 2*(1-α)*f

theorem quotient_d (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ico (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : HasDerivAt f v w) :
    HasDerivAt (fun t => f t/kernel α t)
      (residual α w (f w) v / ((1-α*w)*kernel α w)) w := by
  have hk := kernel_pos ha hw
  have hz := denom_pos (Ioo_subset_Icc_self ha) hw
  convert hf.div (kernel_d ha hw) hk.ne' using 1
  rw [residual]
  field_simp
  ring

theorem residual_test (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (h₀ : f 0 = 1)
    (hd : ∀ z ∈ Ico (0:ℝ) 1, ∃ v, HasDerivAt f v z) :
    ∃ x ∈ Ioo 0 w, ∃ c > (0:ℝ), f w - kernel α w = c * residual α x (f x) (deriv f x) := by
  have h (z : ℝ) (hz : z ∈ Icc 0 w) : HasDerivAt (fun t => f t/kernel α t)
      (residual α z (f z) (deriv f z) / ((1-α*z)*kernel α z)) z := by
    have hz' : z ∈ Ico (0:ℝ) 1 := ⟨hz.1,hz.2.trans_lt hw.2⟩
    obtain ⟨v,hv⟩ := hd z hz'
    exact quotient_d ha hz' (by rw [hv.deriv]; exact hv)
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hw.1
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => h z (Ioo_subset_Icc_self hz)) (fun z => z) (fun _ => 1)
    (fun z _ => continuousAt_id.continuousWithinAt) (fun z _ => hasDerivAt_id' z)
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hw.2⟩
  have hk := kernel_pos ha (Ioo_subset_Ico_self hw)
  have hxk := kernel_pos ha hx'
  have hz := denom_pos (Ioo_subset_Icc_self ha) hx'
  have hp := hw.1
  refine ⟨x,hx,w*kernel α w/((1-α*x)*kernel α x),by positivity,?_⟩
  have h1 : kernel α 0 = 1 := by simp [kernel]
  rw [sub_zero,h₀,h1,div_one] at he
  field_simp at he ⊢
  linarith only [he]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.kernel_d
#print axioms Kasumi.Impact.CubicFlux.quotient_d
#print axioms Kasumi.Impact.CubicFlux.residual_test
