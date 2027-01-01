import free_estimate
import free_bound
import free_flight

/-! The frame probes remove the drift. Pressure contributes no residual
because the drift is solenoidal. The remaining elastic test vanishes
only during an interval of zero drift gradient on the current solid. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {b : Body} {d : Drift} {c T t L : ℝ}

theorem integrated_flux (hr : m.Regular b c t)
    (hL : ∀ x ∈ b.region, 6 * ‖tangent d c t (m.Y c t x)‖ ≤ L) :
    (∫ x, fderiv ℝ (sq ∘ d.U) (m.Y c t x) (m.Z c t x) / dilation c t ^ 2 ∂b.mass) -
      (∫ x, m.flux d.U c t x ∂b.mass) ≤
      L * ∫ x, sq (m.Z c t x - d.U (m.Y c t x)) ∂b.mass := by
  have hy : Continuous (m.Y c t) := hr.position.const_smul _
  have hz := hr.drift_continuous
  have ia : Integrable (fun x =>
      fderiv ℝ (sq ∘ d.U) (m.Y c t x) (m.Z c t x) / dilation c t ^ 2) b.mass :=
    on_compact_integrable b.compact b.mass_inside
      (((((sq_c1.comp d.smooth).continuous_fderiv le_rfl).comp hy).clm_apply hz).div_const _)
  have ib : Integrable (m.flux d.U c t) b.mass :=
    on_compact_integrable b.compact b.mass_inside
      ((continuous_pair hz (((d.smooth.continuous_fderiv le_rfl).comp hy).clm_apply hz)).div_const _)
  have ie : Integrable (fun x => sq (m.Z c t x - d.U (m.Y c t x))) b.mass :=
    on_compact_integrable b.compact b.mass_inside
      (sq_c1.continuous.comp (hz.sub (hr.profile_continuous d)))
  rw [← integral_sub ia ib, ← integral_const_mul]
  apply integral_mono_ae (ia.sub ib) (ie.const_mul L)
  filter_upwards [b.mass_inside] with x hx
  simp only [Pi.sub_apply,flux,flux_difference]
  exact (quadratic_le _ _).trans (mul_le_mul_of_nonneg_right (hL x hx) (sq_pos _))

theorem frame_work_zero (hq : ∀ x ∈ b.solid, spatial d.U (m.Y c t x) = 0) :
    (∫ x, m.frameWork d.U c t x ∂b.shear) = 0 := by
  refine Eq.trans (b := (∫ _ : Vec, (0:ℝ) ∂b.shear)) ?_ (by simp)
  apply integral_congr_ae
  filter_upwards [Drift.shear_mem b] with x hx
  simp [frameWork,hq x hx,work,contract]

namespace Flow
theorem corr_rate (h : m.Flow b d c T) (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t)
    (hq : ∀ x ∈ b.solid, spatial d.U (m.Y c t x) = 0)
    (hL : ∀ x ∈ b.region, 6 * ‖tangent d c t (m.Y c t x)‖ ≤ L) :
    ∃ v, HasDerivAt (m.corr b d c) v t ∧ v ≤ -2 * rate c t * m.corr b d c t +
      L * (m.excess b c t + m.corr b d c t) := by
  have ha := h.frameMass t ht hp _ (sq_c1.comp d.smooth)
  have hb := (h.frameMomentum t ht hp _ d.smooth).2.2
  have hz : m.frameLoad b d.U c t = fun _ => 0 := by
    funext x
    rw [frameLoad,d.div,mul_zero]
  rw [frame_work_zero hq,hz,integral_zero,sub_zero,add_zero] at hb
  have hi := integrated_flux (h.regular t ht) hL
  obtain ⟨u,hu,hu'⟩ : ∃ u, HasDerivAt
      (fun s => (∫ x, sq (d.U (m.Y c s x)) ∂b.mass) -
        ∫ x, pair (m.Z c s x) (d.U (m.Y c s x)) ∂b.mass) u t ∧
      u ≤ L * ∫ x, sq (m.Z c t x - d.U (m.Y c t x)) ∂b.mass := ⟨_,ha.sub hb,hi⟩
  refine ⟨-2 * rate c t * m.corr b d c t + u / dilation c t ^ 2,?_,?_⟩
  · refine (hu.div ((dilation_rate c t).pow 2) (pow_ne_zero _ hp.ne')).congr_deriv ?_
    simp only [corr,rate]
    field_simp
    ring
  · rw [(h.regular t ht).adjusted d hp,← mul_div_assoc]
    exact add_le_add_left (div_le_div_of_nonneg_right hu' (sq_nonneg _)) _

theorem match_drift (h : m.Flow b d c T) (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s)
    (hq : ∀ s ∈ Icc 0 T, ∀ x ∈ b.solid, spatial d.U (m.Y c s x) = 0)
    (ht : t ∈ Icc 0 T) : ∀ x ∈ b.region, m.Z c t x = d.U (m.Y c t x) := by
  obtain ⟨B,hB,hs⟩ := h.tangent_bound hp
  have he : m.gap b c t + m.corr b d c t = 0 :=
    (h.toBalance.virial hp).corrected_zero (q := m.corr b d c) hp hB
      (fun s hu => (h.regular s hu).adjusted_nonneg d (hp s hu))
      (fun s hu => h.corr_rate hu (hp s hu) (hq s hu) (hs s hu))
      (h.zero_start (ht.1.trans ht.2)) ht
  rw [gap_split] at he
  apply ((h.regular t ht).adjusted_zero d (hp t ht)).mp
  linarith only [he,(h.regular t ht).adjusted_nonneg d (hp t ht),
    stored_nonneg (m := m) (b := b) (t := t),(h.regular t ht).volume_nonneg (hp t ht)]

end Flow
end Kasumi.FreeBoundary.Motion
end

#print axioms Kasumi.FreeBoundary.Motion.integrated_flux
#print axioms Kasumi.FreeBoundary.Motion.frame_work_zero
#print axioms Kasumi.FreeBoundary.Motion.Flow.corr_rate
#print axioms Kasumi.FreeBoundary.Motion.Flow.match_drift
