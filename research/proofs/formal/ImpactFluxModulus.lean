import ImpactFluxPolynomial

/-! Exact monotonicity at every order of approximation. A single lower slope holds uniformly up to both limiting regimes. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem weight_zero (α : ℝ) : weight α 0 = 1-α/2 := by
  simp [weight,coeff,rate]
  ring

theorem poly_gap (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hu : 0 ≤ u) (h : u ≤ v) :
    (1-α/2)*(v-u) ≤ poly α (n+1) v - poly α (n+1) u := by
  induction n with
  | zero =>
    rw [poly_step,poly_step,poly_zero,poly_zero,weight_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [poly_step α v (n+1),poly_step α u (n+1)]
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h (n+1+1))
      (weight_pos (Ioo_subset_Icc_self ha) (n+1)).le
    linarith only [he,ih]

theorem slope_lower (ha : α ∈ Ioo (0:ℝ) 1) (hu : 0 ≤ u) (hv : v ≤ 1) (h : u ≤ v) :
    (1-α/2)*(v-u) ≤ closed α v - closed α u := by
  have h₁ := (poly_limit ha ⟨hu.trans h,hv⟩).comp (tendsto_add_atTop_nat 1)
  have h₂ := (poly_limit ha ⟨hu,h.trans hv⟩).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (h₁.sub h₂) (fun n => poly_gap ha n hu h)

theorem closed_strict (ha : α ∈ Ioo (0:ℝ) 1) : StrictMonoOn (closed α) (Icc 0 1) := by
  intro u hu v hv h
  exact sub_pos.mp ((mul_pos (show 0 < 1-α/2 by linarith [ha.2])
    (sub_pos.mpr h)).trans_le (slope_lower ha hu.1 hv.2 h.le))

theorem inverse_bound (ha : α ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (1-α/2)*|v-u| ≤ |closed α v - closed α u| := by
  rcases le_total u v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (slope_lower ha hu.1 hv.2 h).trans (le_abs_self _)
  rw [abs_sub_comm v,abs_sub_comm (closed α v),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (slope_lower ha hv.1 hu.2 h).trans (le_abs_self _)

theorem inverse_uniform (ha : α ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    |v-u| ≤ 2*|closed α v - closed α u| := by
  nlinarith [inverse_bound ha hu hv,ha.2,abs_nonneg (v-u)]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.weight_zero
#print axioms Kasumi.Impact.CubicFlux.poly_gap
#print axioms Kasumi.Impact.CubicFlux.slope_lower
#print axioms Kasumi.Impact.CubicFlux.closed_strict
#print axioms Kasumi.Impact.CubicFlux.inverse_bound
#print axioms Kasumi.Impact.CubicFlux.inverse_uniform
