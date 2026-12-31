import CoupledBulk
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual material derivatives in three dimensions. All kinematic hypotheses
are local near a single label. The motion need not have an inverse here. -/
noncomputable section
namespace Kasumi.Evolve.Solid
open Coupled Filter
open scoped Topology

abbrev Field := ℝ → Vec → Vec

def gradient (u : Field) (t : ℝ) (a : Vec) : Mat :=
  fun i j => fderiv ℝ (u t) a (Pi.single j 1) i

/-- A velocity equation only at the chosen label would not determine the
rate of a neighboring line element. Require the same equation near it. -/
structure MotionAt (χ v : Field) (t : ℝ) (a : Vec) : Prop where
  smooth : ContDiffAt ℝ 2 (Function.uncurry χ) (t,a)
  velocity : ∀ᶠ b in 𝓝 a, HasDerivAt (fun s => χ s b) (v t (χ t b)) t
  spatial : DifferentiableAt ℝ (v t) (χ t a)

variable {χ v : Field} {t : ℝ} {a : Vec}

theorem slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Vec → E} (h : DifferentiableAt ℝ (Function.uncurry u) (t,a)) :
    HasFDerivAt (u t)
      ((fderiv ℝ (Function.uncurry u) (t,a)).comp (ContinuousLinearMap.inr ℝ ℝ Vec)) a :=
  h.hasFDerivAt.comp (f := fun y : Vec => (t,y)) a
    ((hasFDerivAt_const t a).prodMk (hasFDerivAt_id a))

/-- Exchange one material direction with time, before taking coordinates. -/
theorem mixed_rate (h : ContDiffAt ℝ 2 (Function.uncurry χ) (t,a)) (u : Vec) :
    HasDerivAt (fun s => fderiv ℝ (χ s) a u)
      (fderiv ℝ (fun b => deriv (fun s => χ s b) t) a u) t := by
  let g := Function.uncurry χ
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (t,a) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have ht : ContinuousAt (fun s : ℝ => (s,a)) t := by fun_prop
  have ha : ContinuousAt (fun b : Vec => (t,b)) a := by fun_prop
  have hs : (fun s => fderiv ℝ (χ s) a u) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ g (s,a) (0,u)) := by
    filter_upwards [ht.tendsto.eventually (h.eventually (by simp))] with s hh
    rw [(slice (hh.differentiableAt (by norm_num))).fderiv]
    rfl
  have hb : (fun b => deriv (fun s => χ s b) t) =ᶠ[𝓝 a]
      (fun b => fderiv ℝ g (t,b) (1,0)) := by
    filter_upwards [ha.tendsto.eventually (h.eventually (by simp))] with b hh
    exact ((hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (s,b)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t b))).deriv
  have ht' := (hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,a)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))).clm_apply
      (hasDerivAt_const t ((0,u) : ℝ × Vec))
  have ha' := (hd.hasFDerivAt.comp (f := fun b => (t,b)) a
    ((hasFDerivAt_const t a).prodMk (hasFDerivAt_id a))).clm_apply
      (hasFDerivAt_const ((1,0) : ℝ × Vec) a)
  refine (ht'.congr_of_eventuallyEq hs).congr_deriv ?_
  simp only [Function.comp_apply] at ha'
  rw [hb.fderiv_eq,ha'.fderiv]
  simp only [map_zero,add_zero,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,zero_add]
  exact h.isSymmSndFDerivAt (by simp) _ _

/-- A material line evolves by the spatial velocity derivative. -/
theorem line_rate (h : MotionAt χ v t a) (u : Vec) :
    HasDerivAt (fun s => fderiv ℝ (χ s) a u)
      (fderiv ℝ (v t) (χ t a) (fderiv ℝ (χ t) a u)) t := by
  have hc := (slice (h.smooth.differentiableAt (by norm_num))).differentiableAt
  have he : (fun b => deriv (fun s => χ s b) t) =ᶠ[𝓝 a] v t ∘ χ t :=
    h.velocity.mono fun _ hb => hb.deriv
  refine (mixed_rate h.smooth u).congr_deriv ?_
  rw [he.fderiv_eq,fderiv_comp a h.spatial hc]
  rfl

theorem component (L : Vec →L[ℝ] Vec) (u : Vec) (i : Axis) :
    L u i = ∑ j, L (Pi.single j 1) i * u j := by
  have e : (∑ j, u j • (Pi.single j 1 : Vec)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem gradient_rate (h : MotionAt χ v t a) (i j : Axis) :
    HasDerivAt (fun s => gradient χ s a i j)
      (stretch (gradient v t (χ t a)) (gradient χ t a) i j) t := by
  refine (hasDerivAt_pi.mp (line_rate h (Pi.single j 1)) i).congr_deriv ?_
  exact component _ _ _

theorem determinant_rate (h : MotionAt χ v t a) :
    HasDerivAt (fun s => jac (gradient χ s a))
      (trace (gradient v t (χ t a)) * jac (gradient χ t a)) t :=
  jac_rate (F := fun s => gradient χ s a) (gradient_rate h)

theorem energy_rate (h : MotionAt χ v t a) {W : Mat → ℝ} {P : Mat → Mat}
    (hw : Potential W P) :
    HasDerivAt (fun s => W (gradient χ s a))
      (contract (elastic (P (gradient χ t a)) (gradient χ t a)) (gradient v t (χ t a))) t :=
  stored_rate (F := fun s => gradient χ s a) hw (gradient_rate h)

end Kasumi.Evolve.Solid
#print axioms Kasumi.Evolve.Solid.slice
#print axioms Kasumi.Evolve.Solid.mixed_rate
#print axioms Kasumi.Evolve.Solid.line_rate
#print axioms Kasumi.Evolve.Solid.component
#print axioms Kasumi.Evolve.Solid.gradient_rate
#print axioms Kasumi.Evolve.Solid.determinant_rate
#print axioms Kasumi.Evolve.Solid.energy_rate
