import echo_solid

/-! The work at the left end supplies the initial solid wave. Along the
segment to the sheet, transport of each squared invariant gives the exact
balance of stored and kinetic energy. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

def leftE (d : Program) (w : History) (t : ℝ) :=
  kineticScale * ((∫ s in (t+lag)..(t+1/2), (d.base.a s)^2) +
    ∫ s in (t-1/2)..(t-lag), (leftBack d w s)^2)

theorem leftBack_cont (d : Program) (w : History) : Continuous (leftBack d w) := by
  have hret : Continuous (fun s => ret d.base s 0) :=
    (echo_cont d.base).comp ((foot_cont d.base (by norm_num : (0:ℝ) ≤ 2)).comp
      (continuous_id.add continuous_const))
  exact hret.add ((boost_cont d w).comp (continuous_id.add continuous_const))

theorem leftFlux_cont (d : Program) (w : History) (x : ℝ) :
    Continuous (leftFlux d w x) := by
  have ha := d.base.cont
  have hb := leftBack_cont d w
  unfold leftFlux leftVel leftStress load velocity
  fun_prop

theorem advected_integral {f : ℝ → ℝ} (hf : Continuous f) (a b t : ℝ) :
    (∫ s in (t+a)..(t+b), f s) - (∫ s in a..b, f s) =
      ∫ s in (0:ℝ)..t, (f (s+b) - f (s+a)) := by
  have hc (x : ℝ) : Continuous (fun s => f (s+x)) :=
    hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub ((hc b).intervalIntegrable _ _)
    ((hc a).intervalIntegrable _ _),intervalIntegral.integral_comp_add_right f,
    intervalIntegral.integral_comp_add_right f,zero_add,zero_add]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a (t+a) (μ := volume)) (hf.intervalIntegrable (t+a) (t+b))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b (μ := volume)) (hf.intervalIntegrable b (t+b))
  linarith only [h₁,h₂]

theorem tail_balance (d : Program) (w : History) (t : ℝ) :
    leftE d w t - leftE d w 0 =
      ∫ s in (0:ℝ)..t, (leftFlux d w (-1/2) s - leftFlux d w (-lag) s) := by
  let f (s : ℝ) := (d.base.a s)^2
  let g (s : ℝ) := (leftBack d w s)^2
  have hf : Continuous f := d.base.cont.pow 2
  have hg : Continuous g := (leftBack_cont d w).pow 2
  have hc : Continuous (fun s => f (s+1/2) - f (s+lag)) :=
    (hf.comp (continuous_id.add continuous_const)).sub (hf.comp (continuous_id.add continuous_const))
  have hd : Continuous (fun s => g (s + -lag) - g (s + -(1/2))) :=
    (hg.comp (continuous_id.add continuous_const)).sub (hg.comp (continuous_id.add continuous_const))
  rw [leftE,leftE,← mul_sub,add_sub_add_comm,zero_add,zero_add,zero_sub,zero_sub,
    sub_eq_add_neg t (1/2),sub_eq_add_neg t lag]
  rw [advected_integral hf lag (1/2) t,advected_integral hg (-(1/2)) (-lag) t,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [leftFlux,leftStress,leftVel,load,velocity,kineticScale,f,g,
    neg_div,sub_neg_eq_add]
  ring

theorem tail_inventory (d : Program) (w : History) (t : ℝ) :
    leftE d w t =
      ∫ x in (-(1/2):ℝ)..(-lag), ((leftVel d w t x)^2 + (leftStress d w t x)^2)/2 := by
  let f (s : ℝ) := (d.base.a s)^2
  let g (s : ℝ) := (leftBack d w s)^2
  have hf : Continuous (fun x => f (t-x)) :=
    (d.base.cont.pow 2).comp (continuous_const.sub continuous_id)
  have hg : Continuous (fun x => g (t+x)) :=
    ((leftBack_cont d w).pow 2).comp (continuous_const.add continuous_id)
  calc
    _ = ∫ x in (-(1/2):ℝ)..(-lag), kineticScale * (f (t-x) + g (t+x)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        intervalIntegral.integral_comp_sub_left f t,intervalIntegral.integral_comp_add_left g t,
        sub_neg_eq_add,sub_neg_eq_add,← sub_eq_add_neg,← sub_eq_add_neg]
      rfl
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      unfold leftVel leftStress velocity load kineticScale f g
      ring

end Kasumi.Echo
end
#print axioms Kasumi.Echo.leftBack_cont
#print axioms Kasumi.Echo.leftFlux_cont
#print axioms Kasumi.Echo.advected_integral
#print axioms Kasumi.Echo.tail_balance
#print axioms Kasumi.Echo.tail_inventory
