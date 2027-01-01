import free_profile

/-! Correction by a translating profile in the expanding frame.
Kinetic discrepancy is taken at each actual particle position. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {b : Body} {d : Drift} {c T t : ℝ}

def corr (m : Motion) (b : Body) (d : Drift) (c t : ℝ) :=
  ((∫ x, sq (d.U (m.Y c t x)) ∂b.mass) -
    ∫ x, pair (m.Z c t x) (d.U (m.Y c t x)) ∂b.mass) / dilation c t ^ 2

theorem continuous_pair {f g : Vec → Vec} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair (f x) (g x)) := by
  unfold pair
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

theorem shifted_sq (v x u : Vec) {l : ℝ} (hl : 0 < l) (c : ℝ) :
    sq (v - (c/l) • x) + (sq u - pair (l • v - c • x) u) / l^2 =
      sq (l • v - c • x - u) / l^2 := by
  simp only [sq,pair,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

namespace Regular

variable (hr : m.Regular b c t)
include hr

theorem profile_continuous (d : Drift) : Continuous (fun x => d.U (m.Y c t x)) :=
  d.smooth.continuous.comp (hr.position.const_smul _)

theorem drift_continuous : Continuous (m.Z c t) :=
  (hr.velocity.const_smul _).sub (hr.position.const_smul _)

theorem adjusted (d : Drift) (hp : 0 < dilation c t) :
    m.excess b c t + m.corr b d c t =
      (∫ x, sq (m.Z c t x - d.U (m.Y c t x)) ∂b.mass) / dilation c t ^ 2 := by
  have hu := hr.profile_continuous d
  have hi {f : Vec → ℝ} := @on_compact_integrable b.mass _ b.region b.compact b.mass_inside f
  have ha := hi (sq_c1.continuous.comp hu)
  have hb := hi (continuous_pair hr.drift_continuous hu)
  have hv := hi (sq_c1.continuous.comp
    (hr.velocity.sub (hr.position.const_smul (rate c t))))
  dsimp only [Function.comp_def] at ha hv
  have hd : Integrable (fun x => sq (d.U (m.Y c t x)) -
      pair (m.Z c t x) (d.U (m.Y c t x))) b.mass := ha.sub hb
  rw [hr.excess_eq, corr, ← integral_sub ha hb, ← integral_div, ← integral_div,
    ← integral_add hv (hd.div_const _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    shifted_sq (m.vel t x) (m.pos t x) (d.U (m.Y c t x)) hp c)

theorem adjusted_nonneg (d : Drift) (hp : 0 < dilation c t) :
    0 ≤ m.excess b c t + m.corr b d c t := by
  rw [hr.adjusted d hp]
  exact div_nonneg (integral_nonneg fun _ => sq_pos _) (sq_nonneg _)

theorem adjusted_zero (d : Drift) (hp : 0 < dilation c t) :
    m.excess b c t + m.corr b d c t = 0 ↔ ∀ x ∈ b.region, m.Z c t x = d.U (m.Y c t x) := by
  have hc := sq_c1.continuous.comp (hr.drift_continuous.sub (hr.profile_continuous d))
  rw [hr.adjusted d hp,div_eq_zero_iff,or_iff_left (pow_ne_zero _ hp.ne'),
    integral_eq_zero_iff_of_nonneg (fun x => sq_pos _)
      (on_compact_integrable b.compact b.mass_inside hc)]
  constructor
  · intro hz x hx
    exact sub_eq_zero.mp ((sq_eq_zero _).mp
      (b.detect hc.continuousOn continuousOn_const hz hx))
  · intro hv
    filter_upwards [b.mass_inside] with x hx
    exact (sq_eq_zero _).mpr (sub_eq_zero.mpr (hv x hx))

end Regular

namespace Flow
theorem zero_start (h : m.Flow b d c T) (hT : 0 ≤ T) :
    m.gap b c 0 + m.corr b d c 0 = 0 := by
  have hr := h.regular 0 (left_mem_Icc.mpr hT)
  have hf : ∀ᵐ x ∂b.vol, m.F 0 x = dilation c 0 • eye :=
    gradient_of_eq hr (fun x hx => by simp [h.start x hx,dilation])
  obtain ⟨he,hv⟩ := reference_energy hf
  have hk := (hr.adjusted_zero d (by simp [dilation])).mpr (fun x hx => by
    simp [Z,Y,h.speed x hx,h.start x hx,dilation,Drift.launch])
  rw [gap_split,he,hv,add_zero,add_zero,hk]
end Flow
end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.continuous_pair
#print axioms Kasumi.FreeBoundary.Motion.shifted_sq
#print axioms Kasumi.FreeBoundary.Motion.Regular.profile_continuous
#print axioms Kasumi.FreeBoundary.Motion.Regular.drift_continuous
#print axioms Kasumi.FreeBoundary.Motion.Regular.adjusted
#print axioms Kasumi.FreeBoundary.Motion.Regular.adjusted_nonneg
#print axioms Kasumi.FreeBoundary.Motion.Regular.adjusted_zero
#print axioms Kasumi.FreeBoundary.Motion.Flow.zero_start
