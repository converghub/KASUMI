import medium_swell_sample_mass

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set
open scoped RealInnerProductSpace NNReal

theorem swell_norm (w : Duo) (c : ℝ) :
    ordinary swellL lake (swellPut (w,c)) (swellPut (w,c)) =
      axialMass * (w 0)^2 + mass2 lake * (w 1)^2 + c^2 := by
  let y := swellPut (w,c)
  have he : streamPick y = w := congrArg Prod.fst (swell_left (w,c))
  have ht : ordinary swellL lake transverse y = c := congrArg Prod.snd (swell_left (w,c))
  change ordinary swellL lake (streamEmbed w + c • transverse) y = _
  rw [map_add,ContinuousLinearMap.add_apply,swell_mass,he,axial_mass,map_smul,
    ContinuousLinearMap.smul_apply,ht,smul_eq_mul]
  ring

theorem swell_sample_gap (s a b c : ℝ) :
    massGap lake (displ swellL (s • transverse)) (displ swellL (swellPut (vec2 a b,c))) ≤
      Real.sqrt (5/8 * a^2 + 70/3 * b^2 + (s-c)^2) := by
  have he : s • transverse = swellPut (0,s) := by
    change _ = oceanEmbed 0 + s • transverse
    rw [map_zero,zero_add]
  rw [massGap,he]
  simp_rw [gap_from_mass]
  rw [← ordinary_integral,← map_sub]
  apply Real.sqrt_le_sqrt
  change ordinary swellL lake (swellPut (0-vec2 a b,s-c)) (swellPut (0-vec2 a b,s-c)) ≤ _
  rw [swell_norm]
  simp only [zero_sub,PiLp.neg_apply,neg_sq,vec2_zero,vec2_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right sample_moments.1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right sample_moments.2 (sq_nonneg _))) le_rfl

/-- Six-decimal coordinates of the numerical endpoint, in the mass-normalized basis. -/
def sampleQ := swellPut (vec2 (-32274/1000000) (82874/1000000),103266/1000000)
def sampleV := swellPut (vec2 (1112/1000000) (40965/1000000),63491/1000000)

theorem swell_sample {x : ℝ → State Ocean} (hx : OrdinaryMotion (swell 2) 0 0 2 x) :
    massGap lake (displ swellL (x 2).1) (displ swellL sampleQ) ≤ 3939/1000 ∧
    massGap lake (displ swellL (x 2).2.1) (displ swellL sampleV) ≤ 1958/1000 := by
  have hc (w : Ocean) : Continuous (displ swellL w) :=
    continuous_pi fun i => (swellL.smooth i).continuous.inner continuous_const
  have hi (v w : Ocean) : Integrable (labelGap (displ swellL v) (displ swellL w)) lake.mass :=
    mass_integrable lake (continuous_finset_sum _ (fun i _ =>
      (((continuous_apply i).comp (hc v)).sub ((continuous_apply i).comp (hc w))).pow 2))
  obtain ⟨_,_,hq,hv⟩ := swell_trial_error hx (right_mem_Icc.mpr (by norm_num))
    _ _ (hc sampleQ).aestronglyMeasurable (hc sampleV).aestronglyMeasurable (hi _ _) (hi _ _)
  have hm : incident 2 = 1 := by norm_num [incident]
  rw [hm,abs_one,swellWind,smul_smul,hm,mul_one,sampleQ] at hq
  rw [hm,abs_one,swellWind,hm,sampleV] at hv
  constructor
  · refine hq.trans ((add_le_add le_rfl (swell_sample_gap _ _ _ _)).trans ?_)
    rw [← le_sub_iff_add_le',Real.sqrt_le_iff]
    norm_num
  · refine hv.trans ((add_le_add le_rfl (swell_sample_gap _ _ _ _)).trans ?_)
    rw [← le_sub_iff_add_le',Real.sqrt_le_iff]
    norm_num

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.swell_norm
#print axioms Kasumi.FreeBoundary.Medium.swell_sample_gap
#print axioms Kasumi.FreeBoundary.Medium.swell_sample
