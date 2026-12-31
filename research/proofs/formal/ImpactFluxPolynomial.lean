import ImpactFluxNested

/-! A positive polynomial approximation including the two limits. The omitted mass has a uniform bound, including γ approaching one and unbounded Mach numbers. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def closed (α w : ℝ) := if w = 0 then (1:ℝ) else value α w

def poly (α : ℝ) (n : ℕ) (w : ℝ) := anchor α n w - coeff α n*w^n

def weight (α : ℝ) (n : ℕ) := coeff α n - coeff α (n+1)

theorem closed_start (α : ℝ) : closed α 0 = 1 := if_pos rfl

theorem closed_end (α : ℝ) : closed α 1 = 3 := by simp [closed,value]

theorem weight_pos (ha : α ∈ Icc (0:ℝ) 1) (n : ℕ) : 0 < weight α n := by
  rw [weight,coeff,sub_pos]
  exact mul_lt_of_lt_one_right (coeff_pos ha n) (rate_mem ha n).2

theorem poly_zero (α w : ℝ) : poly α 0 w = 1 := by
  norm_num [poly,anchor,series,coeff]

theorem poly_step (α w : ℝ) (n : ℕ) :
    poly α (n+1) w = poly α n w + weight α n*w^(n+1) := by
  rw [poly,poly,anchor,anchor,series,weight,pow_succ]
  ring

theorem poly_start (α : ℝ) (n : ℕ) : poly α n 0 = 1 := by
  induction n with
  | zero => exact poly_zero _ _
  | succ n ih => simp [poly_step,ih]

theorem poly_end (α : ℝ) (n : ℕ) : poly α n 1 = 3-coeff α n := by simp [poly,anchor]

theorem difference (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (n : ℕ) :
    closed α w - poly α n w ∈ Icc 0 (coeff α n * w^n) := by
  rcases hw.1.eq_or_lt with h|hp
  · subst w
    rw [closed_start,poly_start,sub_self]
    exact ⟨le_rfl,mul_nonneg (coeff_pos (Ioo_subset_Icc_self ha) n).le (by positivity)⟩
  rcases hw.2.eq_or_lt with h|hq
  · subst w
    rw [closed_end,poly_end,one_pow,mul_one,sub_sub_cancel]
    exact ⟨(coeff_pos (Ioo_subset_Icc_self ha) n).le,le_rfl⟩
  have he : w ∈ Ioo (0:ℝ) 1 := ⟨hp,hq⟩
  have hi := Ioo_subset_Icc_self ha
  have hl := (enclosure_estimate hi n (upper_rate_mem ha n) he).1.trans (certified ha n he).1
  have hu := (sum_error ha n he).1
  rw [closed,if_neg hp.ne',poly]
  exact ⟨sub_nonneg.mpr hl,by linarith only [hu]⟩

theorem coefficient_limit (ha : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (coeff α) atTop (𝓝 0) := by
  have hc := common_mem ha
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).const_mul (2:ℝ)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (coeff_pos (Ioo_subset_Icc_self ha) n).le) (geometric ha)

theorem poly_limit (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => poly α n w) atTop (𝓝 (closed α w)) := by
  have ht := (coefficient_limit ha).const_sub (closed α w)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_
    (fun n => sub_nonneg.mp (difference ha hw n).1)
  intro n
  rw [sub_le_comm]
  exact (difference ha hw n).2.trans (mul_le_of_le_one_right
    (coeff_pos (Ioo_subset_Icc_self ha) n).le (pow_le_one₀ hw.1 hw.2))

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.closed_start
#print axioms Kasumi.Impact.CubicFlux.closed_end
#print axioms Kasumi.Impact.CubicFlux.weight_pos
#print axioms Kasumi.Impact.CubicFlux.poly_zero
#print axioms Kasumi.Impact.CubicFlux.poly_step
#print axioms Kasumi.Impact.CubicFlux.poly_start
#print axioms Kasumi.Impact.CubicFlux.poly_end
#print axioms Kasumi.Impact.CubicFlux.difference
#print axioms Kasumi.Impact.CubicFlux.coefficient_limit
#print axioms Kasumi.Impact.CubicFlux.poly_limit
