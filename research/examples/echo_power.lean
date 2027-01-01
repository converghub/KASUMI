import echo_stability

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


open Kasumi.Antiplane
variable {t : ℝ}

theorem boost_error (d : Program) (w z : History) (t : ℝ) :
    |boost d w t - boost d z t| ≤ dist w z := by
  rw [boost,boost,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg d.enabled.1 (clipped t).1)]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (clipped t).1 d.enabled.2).trans (clipped t).2)).trans ?_
  exact (clip_error 0 (w (clipAt t)) (z (clipAt t))).trans
    (by rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _)

theorem signal_error (d : Program) (w z : History) :
    Close (signal d w) (signal d z) (dist w z) := by
  intro s
  simp only [signal,add_sub_add_left_eq_sub]
  exact boost_error _ _ _ _

theorem power_range (d : Program) (w : History) (t : ℝ) :
    power d w t ∈ Icc 0 (boost d w t / 20) := by
  have hc : ret d.base t (-lag) ∈ Icc (0:ℝ) 1 := echo_range (d.base.range _)
  have ha := (signal d w).range (t+lag)
  have hb := (boost_bounds d w t).1
  unfold power velocity offset
  constructor <;> linarith only [hb,mul_le_mul_of_nonneg_left hc.1 hb,
    mul_le_mul_of_nonneg_left hc.2 hb,mul_le_mul_of_nonneg_left ha.1 hb,
    mul_le_mul_of_nonneg_left ha.2 hb]

theorem power_error (d : Program) (w z : History) (t : ℝ) :
    |power d w t-power d z t| ≤ 0.05 * dist w z := by
  have hc : ret d.base t (-lag) ∈ Icc (0:ℝ) 1 := echo_range (d.base.range _)
  have hw := boost_bounds d w t
  have hz := boost_bounds d z t
  have hb := d.base.range (t+lag)
  have hk : d.base.a (t+lag) + boost d w t + boost d z t + ret d.base t (-lag) ∈
      Icc (0:ℝ) 6 := by
    constructor <;> linarith only [hb.1,d.top (t+lag),hw.1,hw.2,hz.1,hz.2,hc.1,hc.2]
  have he : power d w t - power d z t =
      (boost d w t-boost d z t)*(d.base.a (t+lag)+boost d w t+boost d z t+ret d.base t (-lag))/128 := by
    simp only [power,signal,add_sub_cancel_right,velocity,offset]
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg hk.1,abs_of_pos (by norm_num : (0:ℝ)<128)]
  linarith only [mul_le_mul (boost_error d w z t) hk.2 hk.1 dist_nonneg,
    show (0:ℝ) ≤ dist w z from dist_nonneg]

theorem input_cont (d : Program) (w : History) : Continuous (input d w) :=
  (shock_cont _).sub (continuous_iff_continuousAt.mpr
    (fun t => (integral_rate (power_cont d w) t).continuousAt))

theorem input_error (d : Program) (w z : History) (ht : t ∈ slab) :
    |input d w t-input d z t| ≤ dist w z/8 := by
  have hm : 0 ≤ dist w z := dist_nonneg
  have hp := integral_error ht.1 ((power_cont d w).intervalIntegrable 0 t (μ := volume))
    ((power_cont d z).intervalIntegrable 0 t) (fun s _ => power_error d w z s)
  rw [input,input,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (shock_error (signal_error d w z) ht) hp).trans ?_)
  linarith only [hm,mul_le_of_le_one_left hm ht.2]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.boost_error
#print axioms Kasumi.Echo.signal_error
#print axioms Kasumi.Echo.power_range
#print axioms Kasumi.Echo.power_error
#print axioms Kasumi.Echo.input_cont
#print axioms Kasumi.Echo.input_error
