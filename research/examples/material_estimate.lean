import material_pulse

/-! The two derivatives of the high-frequency mode cannot be estimated
separately in the force. Cancelling the quadratic-frequency terms first
retains the small forcing factor. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Real Set

variable {n t z : ℝ}

theorem bounded_product {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem cut_bounds (hz : z ∈ Icc (-2) 0) :
    |cut z| ≤ 1 ∧ |cutD z| ≤ 4 ∧ |cutDD z| ≤ 8 := by
  have hx : |z+1| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hq : (z+1)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hh : |1-(z+1)^2| ≤ 1 :=
    abs_le.mpr ⟨by linarith,by linarith [sq_nonneg (z+1)]⟩
  refine ⟨?_,?_,?_⟩
  · rw [cut,abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  · have h4 : |(-4:ℝ)| ≤ 4 := by norm_num
    simpa only [cutD,mul_one] using bounded_product (bounded_product h4 hx) hh
  · rw [cutDD,abs_le]
    constructor <;> linarith [sq_nonneg (z+1)]

theorem mode_bounds (hn : 1 ≤ n) (hz : z ∈ Icc (-2) 0) :
    |mode n z| ≤ 1 ∧ |modeD n z| ≤ 5*n ∧ |remD n z| ≤ 16*n := by
  obtain ⟨hc,hc',hc''⟩ := cut_bounds hz
  have hcos := abs_cos_le_one (n*(z+1))
  have hsin := abs_sin_le_one (n*(z+1))
  have h1 : |n| ≤ n := (abs_of_nonneg (zero_le_one.trans hn)).le
  have h2 : |2*n| ≤ 2*n := (abs_of_nonneg (by linarith)).le
  refine ⟨?_,?_,?_⟩
  · simpa only [mode,mul_one] using bounded_product hc hcos
  · refine (abs_sub _ _).trans ((add_le_add (bounded_product hc' hcos)
      (bounded_product (bounded_product h1 hc) hsin)).trans ?_)
    linarith
  · refine (abs_sub _ _).trans ((add_le_add (bounded_product hc'' hcos)
      (bounded_product (bounded_product h2 hc') hsin)).trans ?_)
    linarith

theorem envelope_bounds (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) :
    0 < env n t ∧ env n t ≤ 1 := by
  exact ⟨exp_pos _,exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hn) (sub_nonpos.mpr ht.2))⟩

theorem gain_bound (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) :
    |gain n t| ≤ env n t / n^2 := by
  have hp := (envelope_bounds hn ht).1
  have hq : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  rw [gain,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hp.le hq) (sq_nonneg _)

theorem strain_bound (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) (hz : z ∈ Icc (-2) 0) :
    |slope n t z| ≤ 5 * env n t / n := by
  have h : 0 < n := zero_lt_one.trans_le hn
  refine (bounded_product (gain_bound hn ht) (mode_bounds hn hz).2.1).trans_eq ?_
  field_simp
  ring

theorem curvature_bound (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) (hz : z ∈ Icc (-2) 0) :
    |curve n t z| ≤ 17 * env n t := by
  obtain ⟨hm,_,hr⟩ := mode_bounds hn hz
  have h : 0 < n := zero_lt_one.trans_le hn
  have hh : |modeDD n z| ≤ 17*n^2 := by
    have hn2 : |n^2| ≤ n^2 := (abs_of_nonneg (sq_nonneg _)).le
    exact (abs_sub _ _).trans ((add_le_add hr (bounded_product hn2 hm)).trans
      (by nlinarith))
  refine (bounded_product (gain_bound hn ht) hh).trans_eq ?_
  field_simp
  ring

theorem cancelled_bound (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) (hz : z ∈ Icc (-2) 0) :
    |accel n t z + curve n t z| ≤ 22 * env n t / n := by
  obtain ⟨hm,_,hr⟩ := mode_bounds hn hz
  have h : 0 < n := zero_lt_one.trans_le hn
  have hc : accel n t z + curve n t z =
      (env n t / n^2) * ((2+4*n*t)*mode n z + t^2*remD n z) := by
    unfold accel curve gainDD gain modeDD
    ring
  have h1 : |2+4*n*t| ≤ 6*n := by
    rw [abs_le]
    constructor <;> nlinarith [ht.1,ht.2]
  have h2 : |t^2| ≤ 1 := by
    simpa [abs_of_nonneg (sq_nonneg t)] using pow_le_pow_left₀ ht.1 ht.2 2
  have ha : |(2+4*n*t)*mode n z + t^2*remD n z| ≤ 22*n :=
    (abs_add_le _ _).trans ((add_le_add (bounded_product h1 hm)
      (bounded_product h2 hr)).trans (by linarith))
  have hp : |env n t/n^2| ≤ env n t/n^2 := (abs_of_nonneg
    (div_nonneg (envelope_bounds hn ht).1.le (sq_nonneg _))).le
  rw [hc]
  refine (bounded_product hp ha).trans_eq ?_
  field_simp
  ring

theorem force_bound (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) (hz : z ∈ Icc (-2) 0) :
    |forceY n t z| + |forceZ n t z| ≤ 2048 * env n t / n := by
  have h : 0 < n := zero_lt_one.trans_le hn
  obtain ⟨he,he'⟩ := envelope_bounds hn ht
  have hs := strain_bound hn ht hz
  have hc : |curve n t z| ≤ 17 := (curvature_bound hn ht hz).trans
    (mul_le_of_le_one_right (by norm_num) he')
  have hs' : |slope n t z| ≤ 5 :=
    hs.trans ((div_le_iff₀ h).mpr (by linarith))
  have h1 := bounded_product (show |(128/9:ℝ)| ≤ 128/9 by rw [abs_of_pos (by norm_num : (0:ℝ) < 128/9)]) (cancelled_bound hn ht hz)
  have h2 := bounded_product (bounded_product (show |(8/3:ℝ)| ≤ 8/3 by rw [abs_of_pos (by norm_num : (0:ℝ) < 8/3)])
    (bounded_product hs hs')) hc
  have h3 := bounded_product (bounded_product (show |-(16/9:ℝ)| ≤ 16/9 by rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 16/9)]) hs) hc
  rw [forceY,forceZ,pow_two]
  refine (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans ?_
  simp only [mul_div_assoc]
  linarith only [div_pos he h]

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.bounded_product
#print axioms Kasumi.FreeBoundary.Material.Pulse.cut_bounds
#print axioms Kasumi.FreeBoundary.Material.Pulse.mode_bounds
#print axioms Kasumi.FreeBoundary.Material.Pulse.envelope_bounds
#print axioms Kasumi.FreeBoundary.Material.Pulse.gain_bound
#print axioms Kasumi.FreeBoundary.Material.Pulse.strain_bound
#print axioms Kasumi.FreeBoundary.Material.Pulse.curvature_bound
#print axioms Kasumi.FreeBoundary.Material.Pulse.cancelled_bound
#print axioms Kasumi.FreeBoundary.Material.Pulse.force_bound
