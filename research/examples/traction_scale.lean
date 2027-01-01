import traction_chain
import reaction_material

/-! Scaling a test by the observation time. Joint continuity of placement
and velocity suffices. Only the homogeneous parameter is differentiated
under the integral sign. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m : Motion} {b : Body} {c t : ℝ}

def dotMap (z : Vec) : Vec →L[ℝ] ℝ :=
  ∑ i, z i • (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ)

theorem dot_apply (z v : Vec) : dotMap z v = pair z v := by
  simp [dotMap,pair,ContinuousLinearMap.sum_apply]

theorem dot_cont : Continuous dotMap := by
  unfold dotMap
  exact continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).smul continuous_const

theorem scale_combine (hr : m.Regular b c t) (ht : 0 < dilation c t)
    {A : Vec → Vec →L[ℝ] ℝ} (hA : Continuous A) :
    (∫ x, A x ((dilation c t)⁻¹ • m.vel t x) ∂b.mass) +
      (-c / dilation c t ^ 2) * (∫ x, A x (m.pos t x) ∂b.mass) =
      ∫ x, A x (m.Z c t x) / dilation c t ^ 2 ∂b.mass := by
  have ha := on_compact_integrable b.compact b.mass_inside
    (hA.clm_apply (hr.velocity.const_smul (dilation c t)⁻¹))
  have hb := on_compact_integrable b.compact b.mass_inside (hA.clm_apply hr.position)
  rw [← integral_const_mul,← integral_add ha (hb.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Motion.Z,map_sub,map_smul,smul_eq_mul]
  field_simp
  ring

theorem scaled_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec → E} (hf : ContDiff ℝ 1 f) (q : ℝ) (x : Vec) :
    HasDerivAt (fun r : ℝ => f (r • x)) (fderiv ℝ f (q • x) x) q := by
  have hr : HasDerivAt (fun r : ℝ => r • x) x q := by
    simpa using (hasDerivAt_id' q).smul_const x
  exact (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt q hr

theorem Z_cont (m : Motion) (c : ℝ) (hc : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2))
    (hv : Continuous (fun p : ℝ × Vec => m.vel p.1 p.2)) :
    Continuous (fun p : ℝ × Vec => m.Z c p.1 p.2) :=
  ((continuous_const.add (continuous_const.mul continuous_fst)).smul hv).sub (hc.const_smul c)

theorem parameter_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2))
    {f : Vec → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : (ℝ × ℝ) × Vec =>
      fderiv ℝ f (p.1.2 • m.pos p.1.1 p.2) (m.pos p.1.1 p.2)) := by
  have hp : Continuous (fun p : (ℝ × ℝ) × Vec => m.pos p.1.1 p.2) :=
    hc.comp (continuous_fst.fst.prodMk continuous_snd)
  exact ((hf.continuous_fderiv le_rfl).comp (continuous_fst.snd.smul hp)).clm_apply hp

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.dot_apply
#print axioms Kasumi.FreeBoundary.Traction.dot_cont
#print axioms Kasumi.FreeBoundary.Traction.scale_combine
#print axioms Kasumi.FreeBoundary.Traction.scaled_deriv
#print axioms Kasumi.FreeBoundary.Traction.Z_cont
#print axioms Kasumi.FreeBoundary.Traction.parameter_cont
