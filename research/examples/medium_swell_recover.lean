import medium_swell_energy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

theorem line_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : Kernel H} {b : Body} {q : H} (hq : q ∈ Good L b.region) (w : H) :
    HasDerivAt (fun s : ℝ => stored L b (q + s • w)) ⟪stress L b q,w⟫ 0 := by
  let f := fun s : ℝ => q + s • w
  have hd (s : ℝ) : HasDerivAt f w s :=
    ((hasDerivAt_id' s).smul_const w).const_add q |>.congr_deriv (one_smul _ _)
  have he : f 0 = q := by simp [f]
  have hg := (hd 0).continuousAt.eventually ((open_good L b.compact).mem_nhds
    (show f 0 ∈ Good L b.region by rwa [he]))
  have hr := stored_rate L b (t:=0) (q:=f) (v:=fun _ => w)
    (hg.mono fun s hs => ⟨hs,hd s,continuousAt_const⟩)
  rw [he] at hr
  exact hr

theorem swell_stress_zero : stress swellL lake 0 = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left]
  apply IsLocalMin.hasDerivAt_eq_zero _ (line_energy (rest_good swellL lake.region) w)
  have hc : Continuous (fun s : ℝ => (0:Ocean) + s • w) := by fun_prop
  filter_upwards [hc.continuousAt.eventually ((open_good swellL lake.compact).mem_nhds
    (show (0:Ocean) + (0:ℝ) • w ∈ Good swellL lake.region by
      simpa using rest_good swellL lake.region))] with t ht
  simp only [zero_smul,add_zero,swell_rest]
  exact le_trans (le_add_of_nonneg_right (by positivity))
    ((le_max_left ..).trans (swell_coercive ht))

theorem swell_pairing {q : Ocean} (hq : q ∈ Good swellL lake.region) (w : Ocean) :
    ⟪stress swellL lake q,w⟫ = ⟪stress axialL lake (streamPick q),streamPick w⟫ := by
  have hh := line_energy hq w
  simp only [swell_stored,map_add,map_smul] at hh
  exact hh.unique (line_energy ((axial_good _).mpr ((swell_good _).mp hq)) (streamPick w))

def axialCarrier := oceanEmbed.comp (solveMass (physical axial_visible))
def axialRead : Ocean →L[ℝ] Duo := ContinuousLinearMap.adjoint axialCarrier

theorem axial_test (d : Duo) (q : Ocean) :
    ordinary swellL lake (axialCarrier d) q = ⟪d,streamPick q⟫ := by
  rw [axialCarrier,ContinuousLinearMap.comp_apply,ocean_embed_apply,swell_mass,
    ordinary_integral,← physical_mass axial_visible,solve_work]

theorem axial_read (q : Ocean) : axialRead (gram swellL lake q) = streamPick q := by
  apply ext_inner_left ℝ
  intro d
  rw [axialRead,ContinuousLinearMap.adjoint_inner_right,gram_flip,axial_test]

def swellBarrier : Barrier swellL lake where
  visible := swell_visible
  domain := {u | |axialRead u 0| < 1}
  domain_iff q := by simp only [mem_setOf_eq,axial_read,swell_good]
  trap D := by
    refine ⟨{u | Real.exp ((8-D)/4) ≤ 1 - |axialRead u 0|},
      isClosed_le continuous_const (by fun_prop),fun u hu => ?_,fun q hq hd => ?_⟩
    · exact sub_pos.mp ((Real.exp_pos _).trans_le hu)
    · simp only [mem_setOf_eq,axial_read]
      exact swell_floor hq hd
  recover u := axialCarrier (stress axialL lake (axialRead u))
  lip u hu := by
    have h := stress_lip axialL lake ((axial_good (axialRead u)).mpr hu)
    have hc : NearLip axialRead u := smooth_lip axialRead.contDiff.contDiffAt
    exact (smooth_lip (f:=⇑axialCarrier) axialCarrier.contDiff.contDiffAt).comp (h.comp hc)
  force q hq := by
    apply ext_inner_right ℝ
    intro w
    rw [axial_read,gram_inner,axial_test,swell_pairing hq]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.line_energy
#print axioms Kasumi.FreeBoundary.Medium.swell_stress_zero
#print axioms Kasumi.FreeBoundary.Medium.swell_pairing
#print axioms Kasumi.FreeBoundary.Medium.axial_test
#print axioms Kasumi.FreeBoundary.Medium.axial_read
