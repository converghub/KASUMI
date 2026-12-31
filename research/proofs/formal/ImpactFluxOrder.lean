import ImpactFluxExponent

/-! At fixed shock-relative Mach, the cubic correction strictly increases with γ. Its dependence on α is globally Lipschitz. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem anchor_limit (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => anchor α n w) atTop (𝓝 (value α w)) := by
  have he := (coefficient_limit ha).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hw.1.le hw.2)
  have ht := (poly_limit ha (Ioo_subset_Icc_self hw)).add he
  simpa only [zero_mul,add_zero,poly,sub_add_cancel,closed,if_neg hw.1.ne'] using ht

theorem quantitative (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h : u ≤ v) (hw : w ∈ Ioo (0:ℝ) 1) :
    value u w - value v w ∈ Icc ((1-w)*((v-u)/2*w)) (6*(v-u)*w) := by
  have ht := ((anchor_limit hu hw).sub (anchor_limit hv hw)).comp (tendsto_add_atTop_nat 2)
  have h₁ (n : ℕ) := series_order (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) h hw n
  have he (n : ℕ) : anchor u (n+2) w - anchor v (n+2) w =
      (1-w)*(series v (n+2) w - series u (n+2) w) := by rw [anchor,anchor]; ring
  constructor
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      (fun n => (h₁ n).1.trans_eq (he n).symm)
  exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds (fun n =>
    (he n).le.trans ((h₁ n).2.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (pow_nonneg hw.1.le _)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h)))))

theorem anti (hw : w ∈ Ioo (0:ℝ) 1) :
    StrictAntiOn (fun a => value a w) (Ioo 0 1) := by
  intro u hu v hv h
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hw.2)
    (mul_pos (div_pos (sub_pos.mpr h) two_pos) hw.1)).trans_le
      (quantitative hu hv h.le hw).1)

theorem by_gamma (hw : w ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun g => value (alpha g) w) (Ioi 1) := by
  intro u hu v hv h
  change 1 < u at hu
  exact anti hw (alpha_mem hv) (alpha_mem hu)
    (div_lt_div_of_pos_left two_pos (by linarith) (by linarith))

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.anchor_limit
#print axioms Kasumi.Impact.CubicFlux.quantitative
#print axioms Kasumi.Impact.CubicFlux.anti
#print axioms Kasumi.Impact.CubicFlux.by_gamma
