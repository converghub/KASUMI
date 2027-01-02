import medium_ribbon_work
import medium_feedback

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {L : Kernel H} (R : Ribbon L)

def shearProbe := carrier R (vec2 0 1)

theorem shear_observation (q : H) :
    ⟪shearProbe R,gram L lake q⟫ = R.pick q 1 := by
  rw [gram_flip,shearProbe,carrier_test,vec2_work,zero_mul,zero_add,one_mul]

def shearForce (u : H) :=
  (momentA lake * ⟪shearProbe R,u⟫ + momentB lake * ⟪shearProbe R,u⟫^3) • shearProbe R

omit [CompleteSpace H] in
theorem shear_force_lip (u : H) : NearLip (shearForce R) u := by
  have h : NearLip (fun v => ⟪shearProbe R,v⟫) u :=
    smooth_lip (innerSL ℝ (shearProbe R)).contDiff.contDiffAt
  unfold shearForce
  simp only [pow_succ,pow_zero,one_mul]
  exact (((NearLip.const _).mul h).add
    ((NearLip.const _).mul ((h.mul h).mul h))).smul (NearLip.const _)

theorem shear_recovery (q : H) : gram L lake (shearForce R (gram L lake q)) = stress L lake q := by
  have hg : q ∈ Good L lake.region := fun p _ => by
    rw [triangular_volume L R.triangular]
    exact one_pos
  apply ext_inner_right ℝ
  intro w
  rw [gram_inner,← gram_flip,shearForce,shear_observation,real_inner_smul_left,
    shear_observation,stress_work L lake hg,ribbon_work R]

def ribbonFeedback : Feedback L lake where
  visible := R.visible
  triangular := R.triangular
  recover := shearForce R
  lip := shear_force_lip R
  force := shear_recovery R

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.shear_observation
#print axioms Kasumi.FreeBoundary.Medium.shear_force_lip
#print axioms Kasumi.FreeBoundary.Medium.shear_recovery
