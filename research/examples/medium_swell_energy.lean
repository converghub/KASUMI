import medium_axial
import medium_slice_moment
import medium_barrier

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Material.Sweep (root root_cube)

theorem lake_first {p : Vec} (hp : p ∈ lake.region) : |p 0| ≤ 1 := by
  change p ∈ Metric.closedBall (0 : Vec) 1 at hp
  rw [Metric.mem_closedBall,dist_zero_right] at hp
  exact (norm_le_pi_norm p 0).trans hp

theorem axial_good (a : Duo) : a ∈ Good axialL lake.region ↔ |a 0| < 1 := by
  constructor
  · intro h
    have hl := h (Benchmark.point (-1) 0) (Benchmark.label (by norm_num) (by norm_num))
    have hr := h (Benchmark.point 1 0) (Benchmark.label (by norm_num) (by norm_num))
    rw [axial_volume] at hl hr
    change 0 < 1 + a 0 * (-1) at hl
    change 0 < 1 + a 0 * 1 at hr
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro h p hp
    rw [axial_volume]
    exact slice_positive h (lake_first hp)

theorem swell_good (q : Ocean) : q ∈ Good swellL lake.region ↔ |streamPick q 0| < 1 := by
  rw [← axial_good]
  simp only [Good,mem_setOf_eq,swell_volume,axial_volume]

theorem swell_stored (q : Ocean) :
    stored swellL lake q = stored axialL lake (streamPick q) := by
  unfold stored
  apply congrArg₂ (· + ·)
  · simp only [density,quartic,swell_volume,axial_volume,zero_mul]
  · apply integral_congr_ae
    have hs : ∀ᵐ x ∂lake.shear, x ∈ lake.solid :=
      Measure.ae_smul_measure (ae_restrict_mem (lake.compact.measurableSet.inter lake.hard)) _
    filter_upwards [hs] with x hx
    have hn : x 0 < 0 := (Benchmark.under (x:=x) hx.2).1.trans_lt (by norm_num)
    have he : displ swellL q =ᶠ[𝓝 x] displ axialL (streamPick q) := by
      filter_upwards [(continuous_apply (0 : Axis)).continuousAt.eventually
        (gt_mem_nhds hn)] with y hy using swell_solid q y hy
    have ha : spatial (displ swellL q) x = spatial (displ axialL (streamPick q)) x := by
      unfold spatial
      rw [he.fderiv_eq]
    simp only [density,vol,matrix,← grad_displ,ha]

theorem swell_coercive {q : Ocean} (hq : q ∈ Good swellL lake.region) :
    max (16 + 8/3 * (streamPick q 0)^2) (8 + 4 * -Real.log (1 - |streamPick q 0|)) ≤
      stored swellL lake q := by
  have hs := (swell_good q).mp hq
  have hh := max_le (slice_quadratic _ hs) (slice_barrier_full _ hs)
  refine hh.trans ?_
  unfold stored
  have hn : 0 ≤ ∫ x, density swellL 1 0 q x ∂lake.shear :=
    integral_nonneg_of_ae (lake.shear_inside.mono fun x hx =>
      density_nonnegative 1 0 zero_le_one le_rfl (hq x hx))
  refine le_trans ?_ (le_add_of_nonneg_right hn)
  apply le_of_eq
  simp only [density,quartic,zero_mul,zero_add,root_cube,swell_volume,
    show lake.pressure = 1 from rfl,one_div,one_mul]

theorem swell_floor {q : Ocean} {D : ℝ} (hq : q ∈ Good swellL lake.region)
    (hd : stored swellL lake q ≤ D) :
    Real.exp ((8-D)/4) ≤ 1 - |streamPick q 0| := by
  apply (Real.exp_le_exp.mpr ?_).trans_eq
    (Real.exp_log (sub_pos.mpr ((swell_good _).mp hq)))
  linarith only [(le_max_right ..).trans ((swell_coercive hq).trans hd)]

theorem swell_rest : stored swellL lake 0 = 16 := by
  have hr : root 1 = 1 := by
    apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_inj.mp
    rw [root_cube,one_pow]
  have hi (p : Vec) : vol swellL 0 p = 1 := by simp [swell_volume]
  have hv (p : Vec) : density swellL 0 lake.pressure 0 p = 2 := by
    norm_num [density,quartic,hi,hr,show lake.pressure = 1 from rfl]
  have hs (p : Vec) : density swellL 1 0 0 p = 0 := by
    norm_num [density,quartic,hi,hr,excess,contract,Fin.sum_univ_three,matrix,eye,grad]
  simp only [stored,hv,hs,integral_zero,add_zero,slice_rest]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.lake_first
#print axioms Kasumi.FreeBoundary.Medium.axial_good
#print axioms Kasumi.FreeBoundary.Medium.swell_good
#print axioms Kasumi.FreeBoundary.Medium.swell_stored
#print axioms Kasumi.FreeBoundary.Medium.swell_coercive
#print axioms Kasumi.FreeBoundary.Medium.swell_floor
#print axioms Kasumi.FreeBoundary.Medium.swell_rest
