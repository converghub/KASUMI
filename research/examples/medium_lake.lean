import medium_triangular
import free_benchmark

/-! A submerged spherical inclusion and a horizontal material water surface.
A transverse quadratic profile bends the surface and shears the solid. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Set MeasureTheory
open Benchmark (sphereBody sphere_closed radiusSq point label under)
open scoped RealInnerProductSpace

def lake := Contact.cube {x | x 1 ≤ 0} sphereBody
  (isClosed_le (continuous_apply _) continuous_const).measurableSet sphere_closed.measurableSet

theorem surface_line {z : ℝ} (hz : |z| ≤ 1) :
    point z 0 ∈ frontier lake.liquid ∩ frontier lake.gas := by
  have hw : point z 0 ∈ lake.liquid := by
    refine ⟨⟨label hz (by norm_num),by change (0:ℝ) ≤ 0; exact le_rfl⟩,fun hs => ?_⟩
    have hn := (under (x := point z 0) hs).2
    norm_num [point] at hn
  have hg : point z 0 ∈ closure lake.gas := by
    have hf : Continuous (point z) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [point] <;> fun_prop
    have ha : point z '' Ioc (0 : ℝ) 1 ⊆ lake.gas := by
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨label hz (by rw [abs_of_pos hy.1]; exact hy.2),?_⟩
      rintro (hle|hs)
      · exact (not_le.mpr hy.1) hle
      · have hh : y ≤ -1/4 := (under (x := point z y) hs).2
        linarith [hy.1]
    refine closure_mono ha (image_closure_subset_closure_image hf ⟨0,?_,rfl⟩)
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have hd := lake.partition.2.1
  rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure]
  exact ⟨⟨subset_closure hw,closure_mono (fun _ hx => Set.disjoint_left.mp hd hx) hg⟩,
    ⟨hg,subset_closure (Set.disjoint_left.mp hd.symm hw)⟩⟩

theorem shoreline : (0 : Vec) ∈ frontier lake.liquid ∩ frontier lake.gas := by
  have hz : point 0 0 = 0 := by
    funext i
    fin_cases i <;> simp [point]
  exact hz ▸ surface_line (z := 0) (by norm_num)

def profile (z : ℝ) := 1 + z^2

theorem profile_smooth : ContDiff ℝ 2 profile := by
  exact contDiff_const.add (contDiff_id.pow 2)

theorem profile_deriv (z : ℝ) : deriv profile z = 2 * z := by
  have ht : HasDerivAt profile (2 * z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using ((hasDerivAt_pow 2 z).const_add 1)
  exact ht.deriv

theorem immersed : 0 < lake.shear {x | deriv profile (x 0) ≠ 0} := by
  have hr : lake.rigidity = 1 := rfl
  rw [Body.shear,hr,one_smul,Body.solid,
    Measure.restrict_apply' (lake.compact.measurableSet.inter lake.hard),
    Body.vol,Measure.restrict_apply' lake.compact.measurableSet]
  have ho : IsOpen (Metric.ball (0 : Vec) 1 ∩ {x | radiusSq x < 1/16}) :=
    Metric.isOpen_ball.inter (isOpen_lt (by unfold radiusSq; fun_prop) continuous_const)
  have hp : point (-1/2) (-1/2) ∈ Metric.ball (0 : Vec) 1 ∩ {x | radiusSq x < 1/16} := by
    constructor
    · rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
      intro i
      fin_cases i <;> norm_num [point,Real.norm_eq_abs]
    · change ((-1/2 : ℝ) + 1/2)^2 + (-1/2 + 1/2)^2 + 0^2 < 1/16
      norm_num
  apply lt_of_lt_of_le (ho.measure_pos volume ⟨_,hp⟩) (measure_mono ?_)
  intro x hx
  have hk : x ∈ lake.region := Metric.ball_subset_closedBall hx.1
  have hs : x ∈ sphereBody := (show radiusSq x < 1/16 from hx.2).le
  refine ⟨⟨?_,hk,hs⟩,hk⟩
  change deriv profile (x 0) ≠ 0
  rw [profile_deriv]
  linarith [(under hs).1]

theorem surface_height (u : ℝ) :
    place (shearKernel profile profile_smooth) u 0 1 = u := by
  simp [place,displ,shearKernel,profile]

theorem curvature (u : ℝ) (x : Vec) :
    grad (shearKernel profile profile_smooth) u x 1 0 = (2 * x 0) * u := by
  have hh := simple_profile profile profile_smooth x 1 0
  simp [grad,profile_deriv] at hh
  simp [grad,hh,mul_comm]

theorem bent_surface (u : ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    point z (profile z * u) ∈
      frontier (place (shearKernel profile profile_smooth) u '' lake.liquid) ∩
      frontier (place (shearKernel profile profile_smooth) u '' lake.gas) := by
  have hi := triangular_injective _ (shear_triangular profile profile_smooth) u
  rw [disjoint_front (A := lake.liquid) (B := lake.gas) _ lake.compact hi.injOn
    (fun _ h => h.1.1) diff_subset lake.partition.2.1.symm]
  refine ⟨point z 0,surface_line hz,?_⟩
  funext i
  fin_cases i <;> simp [point,place,displ,shearKernel,mul_comm]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.surface_line
#print axioms Kasumi.FreeBoundary.Medium.shoreline
#print axioms Kasumi.FreeBoundary.Medium.profile_smooth
#print axioms Kasumi.FreeBoundary.Medium.profile_deriv
#print axioms Kasumi.FreeBoundary.Medium.immersed
#print axioms Kasumi.FreeBoundary.Medium.surface_height
#print axioms Kasumi.FreeBoundary.Medium.curvature
#print axioms Kasumi.FreeBoundary.Medium.bent_surface
