import medium_vf_shock_flux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Material integrals along a particle path. The local heat input is
weighted by the current specific volume. The sharp jump uses the final
volume throughout. These weights yield different positive totals. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Set

def bulkPrimitive (M v : ℝ) :=
  3*M^2/2 * (v^2/2 - (1+down M)*v + down M*Real.log v)

variable {M κ s t : ℝ}

theorem bulk_rate (M : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (bulkPrimitive M) (residual M v / v) v := by
  have h := hasDerivAt_id' v
  refine (((((h.pow 2).div_const 2).sub (h.const_mul (1+down M))).add
    ((Real.hasDerivAt_log hv.ne').const_mul (down M))).const_mul (3*M^2/2)).congr_deriv ?_
  unfold residual
  field_simp
  ring

theorem heat_continuous (hM : 1 < M) (hκ : 0 < κ) :
    Continuous (fun r => κ * slope M κ r ^ 2) := by
  have hv : Continuous (vol M κ) := continuous_iff_continuousAt.mpr
    fun r => (vol_rate hM hκ r).continuousAt
  unfold slope residual
  fun_prop

theorem heating_interval (hM : 1 < M) (hκ : 0 < κ) (s t : ℝ) :
    (∫ r in s..t, κ * slope M κ r ^ 2) =
      adiabatic M (vol M κ t) - adiabatic M (vol M κ s) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => heating_rate hM hκ r) ((heat_continuous hM hκ).intervalIntegrable s t)

theorem bulk_interval (hM : 1 < M) (hκ : 0 < κ) (s t : ℝ) :
    (∫ r in s..t, κ * slope M κ r ^ 2 / vol M κ r) =
      bulkPrimitive M (vol M κ t) - bulkPrimitive M (vol M κ s) := by
  have hd (r : ℝ) :
      HasDerivAt (fun u => bulkPrimitive M (vol M κ u))
        (κ * slope M κ r ^ 2 / vol M κ r) r := by
    refine ((bulk_rate M (vol_pos hM κ r)).comp r (vol_rate hM hκ r)).congr_deriv ?_
    have := vol_pos hM κ r
    unfold slope
    field_simp
    ring
  have hv : Continuous (vol M κ) := continuous_iff_continuousAt.mpr
    fun r => (vol_rate hM hκ r).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (((heat_continuous hM hκ).div hv (fun r => (vol_pos hM κ r).ne')).intervalIntegrable s t)

theorem residual_neg (hM : 1 < M) {v : ℝ} (hv : v ∈ Ioo (down M) 1) :
    residual M v < 0 := by
  have := one_pos.trans hM
  unfold residual
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hv.2)) (sub_pos.mpr hv.1)

/-- Comparison on every compressed volume range, including both traces. -/
theorem heat_gap (hM : 1 < M) {a b : ℝ} (ha : down M ≤ a) (hb : b ≤ 1) (hab : a < b) :
    0 < bulkPrimitive M a - bulkPrimitive M b ∧
    bulkPrimitive M a - bulkPrimitive M b < (adiabatic M a - adiabatic M b) / down M := by
  have hd := down_pos hM
  have hp {v : ℝ} (hv : v ∈ Icc (down M) 1) : 0 < v := hd.trans_le hv.1
  have hm : StrictAntiOn (bulkPrimitive M) (Icc (down M) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun v h => (bulk_rate M (hp h)).continuousAt.continuousWithinAt) ?_
    intro v hv
    rw [interior_Icc] at hv
    have h := hd.trans hv.1
    rw [(bulk_rate M h).deriv]
    exact div_neg_of_neg_of_pos (residual_neg hM hv) h
  have hg : StrictAntiOn (fun v => adiabatic M v / down M - bulkPrimitive M v)
      (Icc (down M) 1) := by
    have hh (v : ℝ) (hv : 0 < v) :=
      ((adiabatic_rate hM v).div_const (down M)).sub (bulk_rate M hv)
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun v h => (hh v (hp h)).continuousAt.continuousWithinAt) ?_
    intro v hv
    rw [interior_Icc] at hv
    have h := hd.trans hv.1
    rw [(hh v h).deriv]
    apply sub_neg.mpr
    rw [div_lt_div_iff₀ hd h]
    exact mul_lt_mul_of_neg_left hv.1 (residual_neg hM hv)
  have ha' : a ∈ Icc (down M) 1 := ⟨ha,hab.le.trans hb⟩
  have hb' : b ∈ Icc (down M) 1 := ⟨ha.trans hab.le,hb⟩
  refine ⟨sub_pos.mpr (hm ha' hb' hab),?_⟩
  rw [sub_div]
  linarith only [hg ha' hb' hab]

theorem bulk_bounds (hM : 1 < M) (hκ : 0 < κ) (hst : s < t) :
    0 < (∫ r in s..t, κ * slope M κ r ^ 2 / vol M κ r) ∧
    (∫ r in s..t, κ * slope M κ r ^ 2 / vol M κ r) <
      (∫ r in s..t, κ * slope M κ r ^ 2) / down M := by
  have hm : StrictAnti (vol M κ) := strictAnti_of_deriv_neg fun r => by
    rw [(vol_rate hM hκ r).deriv]
    exact slope_neg hM hκ r
  rw [bulk_interval hM hκ,heating_interval hM hκ]
  exact heat_gap hM (vol_bounds hM κ t).1.le (vol_bounds hM κ s).2.le (hm hst)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.bulk_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.heat_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.heating_interval
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.bulk_interval
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.residual_neg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.heat_gap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.bulk_bounds
