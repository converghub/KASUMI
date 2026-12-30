import ImpactFluxEnclose

/-! Uniform absolute error in the correction and a geometric estimate at any fixed exponent. No compact pressure, Mach or exponent interval enters the inverse-linear rate. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def anchor (α : ℝ) (n : ℕ) (w : ℝ) := 3-(1-w)*series α n w

theorem enclosure_estimate (ha : α ∈ Icc (0:ℝ) 1) (n : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    estimate α n t w ∈ Icc (anchor α n w-coeff α n*w^n) (anchor α n w) := by
  have he := denom_pos ht (Ioo_subset_Ico_self hw)
  have hd := mul_pos (coeff_pos ha n) (pow_pos hw.1 n)
  have hq := sub_pos.mpr hw.2
  have h : (1-w)*(coeff α n*w^n/(1-t*w)) ≤ coeff α n*w^n := by
    rw [← mul_div_assoc,div_le_iff₀ he,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_of_le_one_left hw.1.le ht.2) _) hd.le
  rw [estimate,mul_add,← sub_sub,← anchor]
  exact ⟨sub_le_sub_left h _,sub_le_self _ (by positivity)⟩

theorem width_estimate (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1) :
    upperFlux α n w - lowerFlux α n w ≤ coeff α n*w^n := by
  have hp := Ioo_subset_Icc_self ha
  have hr := rate_mem hp n
  have h1 : max α (rate α n) ∈ Icc (0:ℝ) 1 :=
    ⟨hp.1.trans (le_max_left _ _),max_le hp.2 hr.2.le⟩
  have h2 : min α (rate α n) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min hp.1 hr.1.le,(min_le_left _ _).trans hp.2⟩
  rw [lowerFlux,upperFlux]
  linarith only [(enclosure_estimate hp n h1 hw).1,(enclosure_estimate hp n h2 hw).2]

theorem uniform_error (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1) :
    upperFlux α n w - lowerFlux α n w ≤ 6/(n+3:ℝ) :=
  (width_estimate ha n hw).trans ((mul_le_of_le_one_right
    (coeff_pos (Ioo_subset_Icc_self ha) n).le (pow_le_one₀ hw.1.le hw.2.le)).trans
    (coeff_bound (Ioo_subset_Icc_self ha) n))

theorem sum_error (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1) :
    anchor α n w - value α w ∈ Icc 0 (majorant n) := by
  have hp := Ioo_subset_Icc_self ha
  have hr := rate_mem hp n
  have h1 : max α (rate α n) ∈ Icc (0:ℝ) 1 :=
    ⟨hp.1.trans (le_max_left _ _),max_le hp.2 hr.2.le⟩
  have h2 : min α (rate α n) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min hp.1 hr.1.le,(min_le_left _ _).trans hp.2⟩
  have hl := (enclosure_estimate hp n h1 hw).1.trans (certified ha n hw).1
  have hu := (certified ha n hw).2.trans (enclosure_estimate hp n h2 hw).2
  have he : coeff α n*w^n ≤ majorant n := (mul_le_of_le_one_right (coeff_pos hp n).le
    (pow_le_one₀ hw.1.le hw.2.le)).trans (coeff_bound hp n)
  exact ⟨sub_nonneg.mpr hu,by linarith only [hl,he]⟩

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.enclosure_estimate
#print axioms Kasumi.Impact.CubicFlux.width_estimate
#print axioms Kasumi.Impact.CubicFlux.uniform_error
#print axioms Kasumi.Impact.CubicFlux.sum_error
