import EvolveSolidParcel

/-! An expanding shear from the identity. Both a shear component and the
volume change, while the mass of every measurable finite parcel is fixed. -/
noncomputable section
namespace Kasumi.Evolve.Solid
open Coupled Set MeasureTheory Filter
open scoped NNReal

def shearStep : Vec →L[ℝ] Vec :=
  (ContinuousLinearMap.proj (1 : Axis) : Vec →L[ℝ] ℝ).smulRight (Pi.single 0 1)

def generator : Vec →L[ℝ] Vec := ContinuousLinearMap.id ℝ Vec + shearStep

def drift : Field := fun _ => generator

def expanding : Field := fun t a => Real.exp t • (a + t • shearStep a)

def medium : Density := fun t _ => Real.exp (-3 * t)

theorem expanding_initial : expanding 0 = id := by
  funext a
  simp [expanding]

theorem expanding_motion (t : ℝ) (a : Vec) : MotionAt expanding drift t a := by
  have h : ContDiff ℝ 2 (Function.uncurry expanding) :=
    contDiff_fst.exp.smul (contDiff_snd.add
      (contDiff_fst.smul (shearStep.contDiff.comp contDiff_snd)))
  refine ⟨h.contDiffAt,Eventually.of_forall fun b => ?_,generator.differentiableAt⟩
  have hn : shearStep (shearStep b) = 0 := by
    simp +decide [shearStep,Pi.single_apply]
  refine ((Real.hasDerivAt_exp t).smul
    (((hasDerivAt_id' t).smul_const (shearStep b)).const_add b)).congr_deriv ?_
  change _ = expanding t b + shearStep (expanding t b)
  simp only [expanding,map_smul,map_add,hn,smul_zero,add_zero,one_smul,add_comm,zero_add]

theorem expanding_gradient (t : ℝ) (a : Vec) :
    gradient expanding t a = Real.exp t • shearMap t := by
  let L : Vec →L[ℝ] Vec := Real.exp t • (ContinuousLinearMap.id ℝ Vec + t • shearStep)
  have h : HasFDerivAt (expanding t) L a := L.hasFDerivAt
  funext i j
  unfold gradient
  rw [h.fderiv]
  simp only [L,shearStep,shearMap,eye,shearGrad,Pi.single_apply,eq_comm (a := j),ite_and,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul]
  split_ifs <;> ring

theorem expanding_volume (t : ℝ) (a : Vec) :
    jac (gradient expanding t a) = Real.exp (3 * t) := by
  rw [expanding_gradient]
  change (Real.exp t • Matrix.of (shearMap t)).det = _
  rw [Matrix.det_smul,Fintype.card_fin,show (Matrix.of (shearMap t)).det = 1
    from shear_volume t,mul_one]
  simpa using (Real.exp_nat_mul t 3).symm

theorem drift_trace (t : ℝ) (x : Vec) : trace (gradient drift t x) = 3 := by
  have h : HasFDerivAt (drift t) generator x := generator.hasFDerivAt
  unfold trace gradient
  rw [h.fderiv]
  simp +decide [Fin.sum_univ_three,generator,shearStep,Pi.single_apply]
  norm_num

theorem expanding_continuity (t : ℝ) (x : Vec) : residual medium drift t x = 0 := by
  have hd : DifferentiableAt ℝ (medium t) x := differentiableAt_const _
  have ht : HasDerivAt (fun s => medium s x) (Real.exp (-3*t) * (-3)) t := by
    simpa [medium] using ((hasDerivAt_id' t).const_mul (-3)).exp
  rw [residual,flux_product hd generator.differentiableAt,ht.deriv,drift_trace]
  have hz : fderiv ℝ (medium t) x = 0 := (hasFDerivAt_const _ _).fderiv
  rw [hz,ContinuousLinearMap.zero_apply]
  unfold medium
  ring

theorem expanding_parcel {S : Set Vec} (hs : MeasurableSet S) (hf : volume S < ⊤)
    {q : ℝ} (hq : 0 ≤ q) :
    MeasurableSet (expanding q '' S) ∧ IntegrableOn (medium q) (expanding q '' S) ∧
      (∫ x in expanding q '' S, medium q x) = volume.real S := by
  have hi : InjOn (expanding 0) S := by rw [expanding_initial]; exact injOn_id S
  have hv : EvolveMotion.Spatial drift ‖generator‖₊ 0 q := fun _ _ => generator.lipschitz
  have h : ∀ a ∈ S, ∀ s ∈ uIcc 0 q, MotionAt expanding drift s a :=
    fun a _ s _ => expanding_motion s a
  have hd : ∀ a ∈ S, ContinuousOn (dilation expanding drift a) (uIcc 0 q) := by
    intro a _
    unfold dilation
    simp only [drift_trace]
    exact continuousOn_const
  have hρ : Differentiable ℝ (Function.uncurry medium) := by
    unfold Function.uncurry medium
    fun_prop
  have hm : IntegrableOn (medium 0) (expanding 0 '' S) := by
    rw [expanding_initial,image_id]
    exact integrableOn_const.mpr (Or.inr hf)
  obtain ⟨hi',hm'⟩ := parcel_mass hq hs hv hi
    (fun a _ => by rw [expanding_volume]; exact Real.exp_pos _) h hd
    (fun _ _ _ _ => hρ _) (fun _ _ _ _ => expanding_continuity _ _) hm
  refine ⟨parcel_measurable hq hs hv hi h,hi',?_⟩
  simpa only [expanding_initial,image_id,medium,mul_zero,Real.exp_zero,setIntegral_const,
    smul_eq_mul,mul_one] using hm'

end Kasumi.Evolve.Solid
#print axioms Kasumi.Evolve.Solid.expanding_initial
#print axioms Kasumi.Evolve.Solid.expanding_motion
#print axioms Kasumi.Evolve.Solid.expanding_gradient
#print axioms Kasumi.Evolve.Solid.expanding_volume
#print axioms Kasumi.Evolve.Solid.drift_trace
#print axioms Kasumi.Evolve.Solid.expanding_continuity
#print axioms Kasumi.Evolve.Solid.expanding_parcel
