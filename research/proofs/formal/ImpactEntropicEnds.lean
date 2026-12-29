import ImpactEntropicShape

/-! Two endpoint tests in the compression variable. The larger exponent
has larger production for sufficiently weak shots, but its flux vanishes
at the formal cap. The latter is always outside the material domain. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Real Set Echo Filter
open scoped Topology

variable {g h x t : ℝ}

theorem small_log (hx : |x| < 1) : |x * log x| ≤ 2 * Real.sqrt |x| := by
  rcases (abs_nonneg x).eq_or_lt with he|hp
  · rw [abs_eq_zero.mp he.symm]
    simp
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hp.le] at he
  have hv : |x| * (Real.sqrt |x|)⁻¹ = Real.sqrt |x| := by
    rw [←div_eq_mul_inv,div_eq_iff hs.ne',Real.mul_self_sqrt hp.le]
  rw [abs_mul,←Real.log_abs x,abs_of_nonpos (Real.log_nonpos hp.le hx.le)]
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hv,hp]

theorem continuous_weighted_log : Continuous (fun x => x * Real.log x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases ne_or_eq x 0 with h|rfl
  · exact (continuousAt_id' x).mul (Real.continuousAt_log h)
  rw [ContinuousAt,zero_mul,tendsto_zero_iff_abs_tendsto_zero]
  have hv : Tendsto (fun x : ℝ => 2 * Real.sqrt |x|) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,Real.sqrt_zero,mul_zero] using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).abs.sqrt.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · exact Eventually.of_forall (fun _ => abs_nonneg _)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one] with t ht
  exact small_log (abs_lt.mpr ht)

theorem F_continuous (hg : 1 < g) (hx : 0 ≤ x) (hu : x < 1) : ContinuousAt (F g) x := by
  have hp := zero_lt_one.trans hg
  have hm : ContinuousAt (fun t => 1-g*t) x :=
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_id' x))
  have h₀ : ContinuousAt (fun t => 1+g*t) x :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_id' x))
  have hn := h₀.log (by positivity)
  have hL := (L_deriv hx hu).continuousAt
  have hi := continuous_weighted_log.continuousAt.comp (f := fun t => 1-g*t) hm
  have he : F g = fun t =>
      (((1-g*t)*log (1+g*t) - (1-g*t)*log (1-g*t))/g - (1-g*t)*L t)/(g-1) := by
    funext t
    unfold F J L
    ring
  rw [he]
  exact ((((hm.mul hn).sub hi).div_const g).sub (hm.mul hL)).div_const (g-1)

theorem kernel_order (p : Range g h x) (hw : (1+g+h)*x ≤ 1) (ht : t ∈ Ioo 0 x) :
    (1-g*x)*kernel g t < (1-h*x)*kernel h t := by
  have hg := zero_lt_one.trans p.first
  have hh := hg.trans p.order
  have hq := (mul_lt_mul_of_pos_left ht.2 hh).trans p.sound
  have hp := (mul_lt_mul_of_pos_right p.order ht.1).trans hq
  have hx := sub_pos.mpr (width_lt p.first ht.1.le hp)
  have hd := (mul_lt_mul_of_pos_right p.order p.width).trans p.sound
  have hn : (1-g*x)*(g+1) ≤ (1-h*x)*(h+1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr p.order.le) (sub_nonneg.mpr hw)]
  have ht₀ := ht.1
  have hw₀ := sub_pos.mpr hd
  have hj : 0 < (1-g*x)*(2*(g+1)*t^2) := by positivity
  have hy : (1-g*x)*(2*(g+1)*t^2) ≤ (1-h*x)*(2*(h+1)*t^2) := by
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg t)]
  have hd' : (1-h*t)*(1+h*t) < (1-g*t)*(1+g*t) := by
    linarith only [pow_lt_pow_left₀ (mul_lt_mul_of_pos_right p.order ht.1)
      (mul_pos hg ht.1).le (by decide : 2 ≠ 0)]
  have hc := sub_pos.mpr hq
  have hs := sub_pos.mpr hp
  rw [kernel,kernel,←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hj)
    (mul_le_mul_of_nonneg_right hy (by positivity))
  rw [mul_assoc _ (1-h*t),mul_assoc _ (1-g*t)]
  exact mul_lt_mul_of_pos_left hd' (by positivity)

theorem weak_order (p : Range g h x) (hw : (1+g+h)*x ≤ 1) : F g x < F h x := by
  have hg := zero_lt_one.trans p.first
  have hh := hg.trans p.order
  have he := (mul_lt_mul_of_pos_right p.order p.width).trans p.sound
  have hd (t) (ht : t ∈ Icc 0 x) :=
    ((J_deriv (p.first.trans p.order) ht.1
      ((mul_le_mul_of_nonneg_left ht.2 hh.le).trans_lt p.sound)).const_mul (1-h*x)).sub
        ((J_deriv p.first ht.1
          ((mul_le_mul_of_nonneg_left ht.2 hg.le).trans_lt he)).const_mul (1-g*x))
  have k := inc p.width hd (fun _ ht => sub_pos.mpr (kernel_order p hw ht))
  rw [J_zero,J_zero,mul_zero,mul_zero,sub_zero] at k
  exact sub_pos.mp k

def weakEdge (g h : ℝ) := 1/(1+g+h)

theorem edges (hg : 1 < g) (hh : g < h) :
    0 < weakEdge g h ∧ weakEdge g h < 1/h ∧
    F g (weakEdge g h) < F h (weakEdge g h) ∧ F h (1/h) < F g (1/h) := by
  have hp := zero_lt_one.trans hg
  have ht := hp.trans hh
  have hn : 0 < 1+g+h := by positivity
  have hi : 0 < weakEdge g h := one_div_pos.mpr hn
  have hs : weakEdge g h < 1/h := one_div_lt_one_div_of_lt ht (by linarith only [hp])
  refine ⟨hi,hs,weak_order ⟨hg,hh,hi,?_⟩ (mul_one_div_cancel hn.ne').le,?_⟩
  · exact (mul_lt_mul_of_pos_left hs ht).trans_eq (mul_one_div_cancel ht.ne')
  rw [F_cap (hg.trans hh)]
  exact F_positive hg (one_div_pos.mpr ht) ((mul_lt_mul_of_pos_right hh
    (one_div_pos.mpr ht)).trans_eq (mul_one_div_cancel ht.ne'))

theorem root_exists (hg : 1 < g) (hh : g < h) :
    ∃ x ∈ Ioo (weakEdge g h) (1/h), F g x = F h x := by
  obtain ⟨hp,ho,hl,hr⟩ := edges hg hh
  have hh' := hg.trans hh
  have hu := one_div_lt_one_div_of_lt zero_lt_one hh'
  rw [div_one] at hu
  have hc : ContinuousOn (fun t => F g t - F h t) (Icc (weakEdge g h) (1/h)) := by
    intro t ht
    exact ((F_continuous hg (hp.le.trans ht.1) (ht.2.trans_lt hu)).sub
      (F_continuous hh' (hp.le.trans ht.1) (ht.2.trans_lt hu))).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc ho.le hc
    (show (0:ℝ) ∈ Icc (F g (weakEdge g h)-F h (weakEdge g h)) (F g (1/h)-F h (1/h))
      from ⟨sub_nonpos.mpr hl.le,sub_nonneg.mpr hr.le⟩)
  have eq := sub_eq_zero.mp he
  exact ⟨t,⟨ht.1.lt_of_ne (fun e => hl.ne (e.symm ▸ eq)),
    ht.2.lt_of_ne (fun e => hr.ne' (e ▸ eq))⟩,eq⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.small_log
#print axioms Kasumi.Impact.Entropic.continuous_weighted_log
#print axioms Kasumi.Impact.Entropic.F_continuous
#print axioms Kasumi.Impact.Entropic.kernel_order
#print axioms Kasumi.Impact.Entropic.weak_order
#print axioms Kasumi.Impact.Entropic.edges
#print axioms Kasumi.Impact.Entropic.root_exists
