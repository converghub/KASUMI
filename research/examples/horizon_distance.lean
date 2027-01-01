import horizon_start
import horizon_work

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

theorem split (hr : m.Regular b c t) (hw : ContDiff ℝ 1 W) :
    relative m b c W t = kineticError m b W t + m.stored b t + m.volumeGap b c t := by
  have hi {f : Vec → ℝ} := @on_compact_integrable b.mass _ b.region b.compact b.mass_inside f
  have hu : Continuous (fun x => W (t,m.pos t x)) :=
    hw.continuous.comp (continuous_const.prodMk hr.position)
  have hv := hi (Motion.sq_c1.continuous.comp hr.velocity)
  have hp := hi (Motion.continuous_pair hr.velocity hu)
  have hq := hi (Motion.sq_c1.continuous.comp hu)
  dsimp only [Function.comp_def] at hv hq
  have he : kineticError m b W t = m.kinetic b t -
      (∫ x, pair (m.vel t x) (W (t,m.pos t x)) ∂b.mass) + ∫ x, sq (W (t,m.pos t x)) ∂b.mass := by
    have hd : Integrable (fun x => sq (m.vel t x) - pair (m.vel t x) (W (t,m.pos t x))) b.mass :=
      hv.sub hp
    rw [Motion.kinetic,← integral_sub hv hp,← integral_add hd hq]
    apply integral_congr_ae
    filter_upwards with x
    simp only [sq,pair,Fin.sum_univ_three,Pi.sub_apply]
    ring
  rw [he,relative,Motion.volumeGap,Motion.total]
  ring

theorem zero_iff (hr : m.Regular b c t) (hw : ContDiff ℝ 1 W) :
    kineticError m b W t = 0 ↔ ∀ x ∈ b.region, m.vel t x = W (t,m.pos t x) := by
  have hu : Continuous (fun x => W (t,m.pos t x)) :=
    hw.continuous.comp (continuous_const.prodMk hr.position)
  have hc := Motion.sq_c1.continuous.comp (hr.velocity.sub hu)
  rw [kineticError,integral_eq_zero_iff_of_nonneg (fun x => Motion.sq_pos _)
    (on_compact_integrable b.compact b.mass_inside hc)]
  constructor
  · intro hz x hx
    exact sub_eq_zero.mp ((Motion.sq_eq_zero _).mp
      (b.detect hc.continuousOn continuousOn_const hz hx))
  · intro hv
    filter_upwards [b.mass_inside] with x hx
    exact (Motion.sq_eq_zero _).mpr (sub_eq_zero.mpr (hv x hx))

theorem comparison_bound (h : Evolution m b c T v) (hw : ContDiff ℝ 1 W)
    (hp : ∀ s ∈ Icc a d, 0 < dilation c s) :
    ∃ L : ℝ, ∀ s ∈ Icc a d, 4 * |rate c s| ≤ L ∧
      ∀ x ∈ b.region, normD W (s,m.pos s x) ≤ L := by
  have hf : ContinuousOn (rate c) (Icc a d) :=
    continuousOn_const.div (show Continuous (dilation c) by unfold dilation; fun_prop).continuousOn
      (fun s hs => (hp s hs).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod b.compact).exists_bound_of_continuousOn
    ((normD_cont hw).comp (continuous_fst.prodMk h.pos)).continuousOn (α := ℝ × Vec)
  refine ⟨max (4*C) B,fun s hs => ⟨?_,fun x hx => ?_⟩⟩
  · have hc := hC s hs
    rw [Real.norm_eq_abs] at hc
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)).trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((hB (s,x) ⟨hs,hx⟩).trans (le_max_right _ _))

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.split
#print axioms Kasumi.FreeBoundary.Horizon.zero_iff
#print axioms Kasumi.FreeBoundary.Horizon.comparison_bound
