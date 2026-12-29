import SlipClock

/-! Two perturbations of the same slip law. Both preserve the drag floor. -/
noncomputable section
namespace Kasumi.ContinuumSelect
open SlipClock Set Filter
open scoped Topology

def slow (ε x w : ℝ) := 1 + 2 * (Real.sqrt (|w * (x-w)| + ε^2*w^2) - ε*|w|)
def fast (ε x w : ℝ) := 1 + 2 * Real.sqrt (|w * (x-w)| + ε^2*w^2)
def branch (ε t : ℝ) := d t / (1 + (1-d t)^2 + 2*ε*(1-d t))

theorem root_floor (ε x w : ℝ) : ε * |w| ≤ Real.sqrt (|w * (x-w)| + ε^2*w^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem slow_ge (ε x w : ℝ) : 1 ≤ slow ε x w :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr (root_floor ε x w)))

theorem fast_ge (ε x w : ℝ) : 1 ≤ fast ε x w :=
  le_add_of_nonneg_right (by positivity)

theorem sandwich (ε x w : ℝ) (he : 0 < ε) : slow ε x w ≤ gain x w ∧ gain x w ≤ fast ε x w := by
  unfold slow gain fast
  constructor
  · have h : Real.sqrt (|w * (x-w)| + ε^2*w^2) ≤ Real.sqrt |w * (x-w)| + ε * |w| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (abs_nonneg _), mul_pow, sq_abs]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
    linarith only [h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) (by norm_num))

theorem gain_errors (ε x w : ℝ) (he : 0 < ε) :
    |slow ε x w - gain x w| ≤ 2*ε*|w| ∧ |fast ε x w - gain x w| ≤ 2*ε*|w| := by
  obtain ⟨hs, hf⟩ := sandwich ε x w he
  have h : fast ε x w - slow ε x w = 2*ε*|w| := by unfold fast slow; ring
  rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonneg (sub_nonneg.mpr hf)]
  constructor <;> linarith only [hs, hf, h]

theorem slow_diag (ε x : ℝ) (he : 0 < ε) : slow ε x x = 1 := by
  simp [slow, ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos he]

theorem slow_rate (ε t : ℝ) (he : 0 < ε) :
    HasDerivAt d (-(slow ε (d t) (d t)) * d t) t := by
  rw [slow_diag ε _ he, neg_mul, one_mul]
  exact d_rate t

theorem branch_zero (ε : ℝ) : branch ε 0 = 1 := by simp [branch, d_zero]

theorem denominator (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    1 ≤ 1 + (1-d t)^2 + 2*ε*(1-d t) := by
  have hu := sub_nonneg.mpr (d_le t ht)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem branch_pos (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) : 0 < branch ε t :=
  div_pos (d_pos t) (zero_lt_one.trans_le (denominator ε t he ht))

theorem branch_le (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) : branch ε t ≤ d t :=
  div_le_self (d_pos t).le (denominator ε t he ht)

theorem fast_branch (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    fast ε (d t) (branch ε t) = 1 + 2 * (branch ε t * (1-d t + ε)) := by
  have hb := branch_pos ε t he ht
  have hu := sub_nonneg.mpr (d_le t ht)
  have hd := zero_lt_one.trans_le (denominator ε t he ht)
  have hs : |branch ε t * (d t - branch ε t)| + ε^2 * (branch ε t)^2 =
      (branch ε t * (1-d t + ε))^2 := by
    rw [abs_of_nonneg (mul_nonneg hb.le (sub_nonneg.mpr (branch_le ε t he ht)))]
    unfold branch
    field_simp
    ring
  rw [fast, hs, Real.sqrt_sq (by positivity)]

theorem branch_rate (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (branch ε) (-(fast ε (d t) (branch ε t)) * branch ε t) t := by
  have hd := zero_lt_one.trans_le (denominator ε t he ht)
  have hu := (d_rate t).const_sub 1
  have hq := ((hu.pow 2).const_add 1).add (hu.const_mul (2*ε))
  rw [fast_branch ε t he ht]
  convert (d_rate t).div hq hd.ne' using 1
  simp only [branch, neg_neg]
  field_simp
  ring

theorem branch_le_slip (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    branch ε t ≤ slip 1 t := by
  have hu := sub_nonneg.mpr (d_le t ht)
  rw [slip, max_eq_left hu]
  exact div_le_div_of_nonneg_left (d_pos t).le (by positivity)
    (le_add_of_nonneg_right (by positivity))

theorem branch_error (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    |branch ε t - slip 1 t| ≤ ε / 2 := by
  have hu := sub_nonneg.mpr (d_le t ht)
  have hb := branch_pos ε t he ht
  have hd := zero_lt_one.trans_le (denominator ε t he ht)
  have hd' : 0 < 1 + (1-d t)^2 := by positivity
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (branch_le_slip ε t he ht))]
  calc
    slip 1 t - branch ε t =
        2*ε*((1-d t) * branch ε t) / (1+(1-d t)^2) := by
      rw [slip, max_eq_left hu, branch]
      field_simp
      ring
    _ ≤ 2*ε*((1-d t) * branch ε t) :=
      div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ 2*ε*((1-d t) * d t) := by gcongr; exact branch_le ε t he ht
    _ ≤ 2*ε*(1/4) := by gcongr; nlinarith only [sq_nonneg (d t - 1/2)]
    _ = ε/2 := by ring

theorem branch_limit : TendstoUniformlyOn branch (slip 1) (𝓝[>] 0) (Ici 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε he t ht
  rw [dist_comm, Real.dist_eq]
  exact (branch_error ε t he.1 ht).trans_lt (by linarith only [he.2, hr])

theorem gains_limit :
    TendstoUniformlyOn (fun ε p => slow ε p.1 p.2) (fun p => gain p.1 p.2)
      (𝓝[>] 0) {p : ℝ × ℝ | |p.2| ≤ 1} ∧
    TendstoUniformlyOn (fun ε p => fast ε p.1 p.2) (fun p => gain p.1 p.2)
      (𝓝[>] 0) {p : ℝ × ℝ | |p.2| ≤ 1} := by
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε he p hp
    rw [dist_comm, Real.dist_eq]
    exact (gain_errors ε p.1 p.2 he.1).1.trans_lt
      ((mul_le_of_le_one_right (mul_nonneg (by norm_num) he.1.le) hp).trans_lt
        (by linarith only [he.2]))
  refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε he p hp
  rw [dist_comm, Real.dist_eq]
  exact (gain_errors ε p.1 p.2 he.1).2.trans_lt
    ((mul_le_of_le_one_right (mul_nonneg (by norm_num) he.1.le) hp).trans_lt
      (by linarith only [he.2]))

theorem heat_bounds (ε t : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ accumulated (branch ε t) - accumulated (slip 1 t) ∧
    accumulated (branch ε t) - accumulated (slip 1 t) ≤ 2*ε := by
  have hb := branch_pos ε t he ht
  have hs := slip_pos 1 t
  have hu := (slip_le 1 t).trans (d_le t ht)
  have hl := branch_le_slip ε t he ht
  have he' := (abs_le.mp (branch_error ε t he ht)).1
  rw [show accumulated (branch ε t) - accumulated (slip 1 t) =
    2*(slip 1 t - branch ε t)*(slip 1 t + branch ε t) by unfold accumulated; ring]
  have hp := sub_nonneg.mpr hl
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 2*(ε/2)*2 := by gcongr <;> linarith only [he', hl, hu]
    _ = 2*ε := by ring

theorem heat_separation (ε : ℝ) (he : 0 < ε) :
    9/50 ≤ accumulated (branch ε (Real.log 2)) - accumulated (d (Real.log 2)) := by
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h := (heat_bounds ε (Real.log 2) he ht).1
  have hd : d (Real.log 2) = 1/2 := by rw [d, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hs : slip 1 (Real.log 2) = 2/5 := by norm_num [slip, hd]
  rw [hs] at h
  rw [hd]
  unfold accumulated at *
  linarith only [h]

end Kasumi.ContinuumSelect
#print axioms Kasumi.ContinuumSelect.root_floor
#print axioms Kasumi.ContinuumSelect.slow_ge
#print axioms Kasumi.ContinuumSelect.fast_ge
#print axioms Kasumi.ContinuumSelect.sandwich
#print axioms Kasumi.ContinuumSelect.gain_errors
#print axioms Kasumi.ContinuumSelect.slow_diag
#print axioms Kasumi.ContinuumSelect.slow_rate
#print axioms Kasumi.ContinuumSelect.branch_zero
#print axioms Kasumi.ContinuumSelect.denominator
#print axioms Kasumi.ContinuumSelect.branch_pos
#print axioms Kasumi.ContinuumSelect.branch_le
#print axioms Kasumi.ContinuumSelect.fast_branch
#print axioms Kasumi.ContinuumSelect.branch_rate
#print axioms Kasumi.ContinuumSelect.branch_le_slip
#print axioms Kasumi.ContinuumSelect.branch_error
#print axioms Kasumi.ContinuumSelect.branch_limit
#print axioms Kasumi.ContinuumSelect.gains_limit
#print axioms Kasumi.ContinuumSelect.heat_bounds
#print axioms Kasumi.ContinuumSelect.heat_separation
