import echo_mechanics
import echo_drive
import echo_jump

/-! The change of normal mechanical energy on the right of a fixed
solid cut, together with heat at the moving shock, accounts for the
whole incoming work. The characteristic histories need only be continuous. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

theorem moving_interval {f g h : ℝ → ℝ} (hf : Continuous f) {t a b : ℝ}
    (hg : HasDerivAt g a t) (hh : HasDerivAt h b t) :
    HasDerivAt (fun z => ∫ s in g z..h z, f s) (f (h t)*b-f (g t)*a) t := by
  let F := fun x : ℝ => ∫ s in (0:ℝ)..x, f s
  have hd (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  apply (((hd _).comp t hh).sub ((hd _).comp t hg)).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun z => ?_
  change (∫ s in g z..h z, f s) = F (h z)-F (g z)
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (g z) (μ := volume)) (hf.intervalIntegrable (g z) (h z)))))

theorem front_energy_rate {a : ℝ} (ha : a ∈ Icc (2:ℝ) 4) :
    kineticScale * (a^2 * (1/(1+a)) - (echo a)^2 * (1+ratio a)) -
      offset^2/6 * ratio a = generation a * (1/(1+a)) := by
  have h : 0 < a := by linarith only [ha.1]
  rw [generation_eq]
  unfold kineticScale ratio echo offset
  field_simp
  ring

theorem normal_rate (w : Signal) (L t : ℝ) :
    HasDerivAt (fun z => normalE w L z + shock w z) (flux w L t) t := by
  have hp := foot_deriv w (by norm_num : (0:ℝ) ≤ 1) t
  have hf := front_deriv w t
  have hd := hasDerivAt_id' t
  have hi := moving_interval (w.cont.pow 2) hp (hd.add_const L)
  have ho := moving_interval (((echo_cont w).comp
    (foot_cont w (by norm_num : (0:ℝ) ≤ 2))).pow 2) (hd.sub_const L) (hd.add hf)
  have hq := moving_interval (generation_cont w) (hasDerivAt_const t (0:ℝ)) hp
  apply ((((hi.add ho).const_mul kineticScale).add
    (hf.const_mul (offset^2/6))).add hq).congr_deriv
  simp only [Function.comp_apply,id,one_mul,mul_one,mul_zero,sub_zero,return_front]
  have ha := front_energy_rate (w.range (foot w 1 t))
  unfold flux vel stress velocity load inc ret
  rw [sub_neg_eq_add,← sub_eq_add_neg]
  unfold kineticScale at ha ⊢
  linear_combination -ha

theorem flux_continuous (w : Signal) (L : ℝ) : Continuous (flux w L) :=
  ((local_cont w).2.comp (continuous_id.prodMk continuous_const)).mul
    ((local_cont w).1.comp (continuous_id.prodMk continuous_const))

theorem normal_balance (w : Signal) (L t : ℝ) :
    normalE w L t - normalE w L 0 + shock w t = ∫ s in (0:ℝ)..t, flux w L s := by
  have h0 : foot w 1 0 = 0 := by
    simpa only [clock_zero] using foot_clock w (by norm_num : (0:ℝ) ≤ 1) 0
  have hs : shock w 0 = 0 := by rw [shock,h0,intervalIntegral.integral_same]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => normal_rate w L s)
    ((flux_continuous w L).intervalIntegrable _ _),hs]
  ring

end Kasumi.Echo
end
#print axioms Kasumi.Echo.moving_interval
#print axioms Kasumi.Echo.front_energy_rate
#print axioms Kasumi.Echo.normal_rate
#print axioms Kasumi.Echo.flux_continuous
#print axioms Kasumi.Echo.normal_balance
