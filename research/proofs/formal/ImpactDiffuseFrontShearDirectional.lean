import ImpactDiffuseFrontShearSignal

/-!
A weak constant-direction transport principle for merely continuous profiles. Integration by
parts uses only the derivative along the characteristic direction. It imposes no
differentiability across the rays.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (s : ℝ) (f : Scalar) (x : X)

def direction : X := basis 0 + s • basis 1

def transportCurrent (k : Slot) (z : X) := f z * direction s k

theorem test_pair (φ : Scalar) :
    Wedge.work φ (transportCurrent s f) x = f x * fderiv ℝ φ x (direction s) := by
  rw [direction,map_add,map_smul]
  simp +decide [Wedge.work,Fin.sum_univ_four,transportCurrent,direction,basis,Pi.single_apply,
    dx,smul_eq_mul]
  ring

theorem stable_zero : Atlas.Stable 0 := by
  intro g a φ _ _
  exact tendsto_const_nhds

theorem directional_integral (h : Continuous f)
    (hd : ∀ z, HasLineDerivAt ℝ f 0 z (direction s)) (φ : Scalar) (ht : Test φ) :
    (∫ z, f z * fderiv ℝ φ z (direction s)) = 0 := by
  have hp : Integrable (fun z => f z * fderiv ℝ φ z (direction s)) volume :=
    (h.mul ((ht.smooth.continuous_fderiv le_rfl).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport (ht.cpt.fderiv_apply ℝ _).mul_left
  have hz : Integrable (fun z => (0:ℝ) * φ z) volume := by simp
  have hu : Integrable (fun z => f z * φ z) volume :=
    (h.mul ht.smooth.continuous).integrable_of_hasCompactSupport ht.cpt.mul_left
  have he : (∫ z, f z * fderiv ℝ φ z (direction s)) = -∫ z, (0:ℝ) * φ z :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B:=ContinuousLinearMap.mul ℝ ℝ) (f:=f) (f':=fun _ => 0) (g:=φ)
      (g':=fun z => fderiv ℝ φ z (direction s)) hz hp hu hd
      (fun z => ((ht.smooth.differentiable le_rfl z).hasFDerivAt.hasLineDerivAt _))
  simpa using he

theorem free_transport (h : Continuous f)
    (hinv : ∀ z (t : ℝ), f (z + t • direction s) = f z) :
    Weak (transportCurrent s f) 0 := by
  refine ⟨fun k => nice (h.mul (continuous_const (y:=direction s k))),stable_zero,?_⟩
  intro φ ht
  have hd (z : X) : HasLineDerivAt ℝ f 0 z (direction s) := by
    change HasDerivAt (fun t : ℝ => f (z+t • direction s)) 0 0
    simp only [hinv]
    exact hasDerivAt_const _ _
  simp only [test_pair,directional_integral s f h hd φ ht,Pi.zero_apply,add_zero]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.test_pair
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.stable_zero
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.directional_integral
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.free_transport
