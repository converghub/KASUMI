import horizon_work

/-! Relative energy along an ambient comparison field. The pressure and elastic
terms reduce by testing the stress on the respective material supports.
The path law leaves only a quadratic velocity mismatch in the transport term. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open MeasureTheory Set Traction

variable {m : Motion} {b : Body} {c T t L : ℝ} {v : Vec → Vec} {W : ℝ × Vec → Vec}

theorem elastic_power (hl : Laws m b c W t) :
    (∫ x, m.tension (fun y => W (t,y)) t x ∂b.shear) = 4*rate c t*m.stored b t := by
  have hs (F : Mat) (a : ℝ) : work F (a • eye) = a * work F eye := by
    simp only [work,contract,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [Motion.stored,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Drift.shear_mem b] with x hx
  simp only [Motion.tension,hl.solid x hx,hs,work_eye,Motion.strain]
  ring

theorem pressure_power (hr : m.Regular b c t) (hl : Laws m b c W t) :
    (∫ x, m.traction b c (fun y => W (t,y)) t x ∂b.vol) =
      3*rate c t*(m.internal b t - m.load b c t) := by
  rw [Motion.internal,Motion.load,← integral_sub hr.compress hr.outside,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [b.vol_inside] with x hx
  simp only [Motion.traction,hl.pressure x hx]
  exact mul_comm _ _

theorem transport_point {q : ℝ × Vec} (u : Vec)
    (ha : fderiv ℝ W q (1,W q) = 0) :
    pair (W q - u) (fderiv ℝ W q (1,u)) ≤ normD W q * sq (u - W q) := by
  let A := (fderiv ℝ W q).comp (ContinuousLinearMap.inr ℝ ℝ Vec)
  have he : A (u - W q) = fderiv ℝ W q (1,u) := by
    change fderiv ℝ W q (0,u - W q) = _
    rw [show ((0,u - W q) : ℝ × Vec) = (1,u) - (1,W q) by ext <;> simp,
      map_sub,ha,sub_zero]
  rw [← he,← neg_sub]
  have hn (x y : Vec) : pair (-x) y = -pair x y := by
    simp only [pair,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  rw [hn]
  exact Motion.quadratic_le A _

theorem transport_integral (hr : m.Regular b c t) (hw : ContDiff ℝ 1 W)
    (hl : Laws m b c W t) (hb : ∀ x ∈ b.region, normD W (t,m.pos t x) ≤ L) :
    (∫ x, pair (W (t,m.pos t x) - m.vel t x)
        (fderiv ℝ W (t,m.pos t x) (1,m.vel t x)) ∂b.mass) ≤ L*kineticError m b W t := by
  have hc : Continuous (fun x => W (t,m.pos t x)) :=
    hw.continuous.comp (continuous_const.prodMk hr.position)
  have hd : Continuous (fun x => fderiv ℝ W (t,m.pos t x) (1,m.vel t x)) :=
    ((hw.continuous_fderiv le_rfl).comp (continuous_const.prodMk hr.position)).clm_apply
      (continuous_const.prodMk hr.velocity)
  have ia := on_compact_integrable b.compact b.mass_inside
    (Motion.pair_continuity (hc.sub hr.velocity) hd)
  have ib : Integrable (fun x => sq (m.vel t x - W (t,m.pos t x))) b.mass :=
    on_compact_integrable b.compact b.mass_inside
      (Motion.sq_c1.continuous.comp (hr.velocity.sub hc))
  rw [kineticError,← integral_const_mul]
  apply integral_mono_ae ia (ib.const_mul L)
  filter_upwards [b.mass_inside] with x hx
  exact (transport_point _ (hl.path x hx)).trans
    (mul_le_mul_of_nonneg_right (hb x hx) (Motion.sq_pos _))

theorem work_rate (h : Evolution m b c T v) (hw : ContDiff ℝ 1 W) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) (hl : Laws m b c W t)
    (hb : ∀ x ∈ b.region, normD W (t,m.pos t x) ≤ L) :
    ∃ z, HasDerivAt (relative m b c W) z t ∧ z ≤ L*kineticError m b W t +
      4*rate c t*m.stored b t - 3*rate c t*m.volumeGap b c t := by
  obtain ⟨z,hz,hz'⟩ := relative_rate h hw ht hp
  have hr := h.regular t ht
  rw [elastic_power hl,pressure_power hr hl] at hz'
  refine ⟨z,hz,?_⟩
  simp only [Motion.volumeGap,div_eq_mul_inv] at hz' ⊢
  linarith only [hz',transport_integral hr hw hl hb]

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.elastic_power
#print axioms Kasumi.FreeBoundary.Horizon.pressure_power
#print axioms Kasumi.FreeBoundary.Horizon.transport_point
#print axioms Kasumi.FreeBoundary.Horizon.transport_integral
#print axioms Kasumi.FreeBoundary.Horizon.work_rate
