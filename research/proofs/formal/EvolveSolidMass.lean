import EvolveSolid

/-! Conservative continuity on actual fields. The mass defect identity also
applies when the Eulerian continuity equation has a nonzero residual. -/
noncomputable section
namespace Kasumi.Evolve.Solid
open Coupled Set

abbrev Density := ℝ → Vec → ℝ

def residual (ρ : Density) (v : Field) (t : ℝ) (x : Vec) : ℝ :=
  deriv (fun s => ρ s x) t + trace (gradient (fun s y => ρ s y • v s y) t x)

def referenceMass (χ : Field) (ρ : Density) (t : ℝ) (a : Vec) : ℝ :=
  ρ t (χ t a) * jac (gradient χ t a)

variable {χ v : Field} {ρ : Density} {t p q : ℝ} {a x : Vec}

theorem flux_product (hρ : DifferentiableAt ℝ (ρ t) x)
    (hv : DifferentiableAt ℝ (v t) x) :
    trace (gradient (fun s y => ρ s y • v s y) t x) =
      fderiv ℝ (ρ t) x (v t x) + ρ t x * trace (gradient v t x) := by
  have e : (∑ j, v t x j • (Pi.single j 1 : Vec)) = v t x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h := (hρ.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  unfold trace gradient
  rw [h]
  conv_rhs => lhs; rw [← e,map_sum]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,map_smul,
    smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem material_rate (h : MotionAt χ v t a)
    (hρ : DifferentiableAt ℝ (Function.uncurry ρ) (t,χ t a)) :
    HasDerivAt (fun s => ρ s (χ s a))
      (residual ρ v t (χ t a) - ρ t (χ t a) * trace (gradient v t (χ t a))) t := by
  have ht := (hρ.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,χ t a)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (χ t a)))).deriv
  have hx := slice hρ
  refine (hρ.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,χ s a)) t
    ((hasDerivAt_id' t).prodMk h.velocity.self_of_nhds)).congr_deriv ?_
  have e : ((1,v t (χ t a)) : ℝ × Vec) = (1,0) + (0,v t (χ t a)) := by simp
  change _ = deriv (Function.uncurry ρ ∘ fun s => (s,χ t a)) t + _ - _
  rw [e,map_add,ht,flux_product hx.differentiableAt h.spatial,hx.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,← add_assoc,add_sub_cancel_right]

theorem mass_product_rate (h : MotionAt χ v t a)
    (hρ : DifferentiableAt ℝ (Function.uncurry ρ) (t,χ t a)) :
    HasDerivAt (fun s => referenceMass χ ρ s a)
      (residual ρ v t (χ t a) * jac (gradient χ t a)) t := by
  refine ((material_rate h hρ).mul (determinant_rate h)).congr_deriv ?_
  ring

theorem mass_defect (h : ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hρ : ∀ s ∈ uIcc p q, DifferentiableAt ℝ (Function.uncurry ρ) (s,χ s a))
    (hi : IntervalIntegrable (fun s => residual ρ v s (χ s a) * jac (gradient χ s a))
      MeasureTheory.volume p q) :
    referenceMass χ ρ q a - referenceMass χ ρ p a =
      ∫ s in p..q, residual ρ v s (χ s a) * jac (gradient χ s a) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => referenceMass χ ρ s a)
    (fun s hs => mass_product_rate (h s hs) (hρ s hs)) hi).symm

theorem mass_constant (h : ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hρ : ∀ s ∈ uIcc p q, DifferentiableAt ℝ (Function.uncurry ρ) (s,χ s a))
    (hc : ∀ s ∈ uIcc p q, residual ρ v s (χ s a) = 0) :
    ρ q (χ q a) * jac (gradient χ q a) = ρ p (χ p a) * jac (gradient χ p a) := by
  refine mass_jac_constant (F := fun s => gradient χ s a) (G := fun s => gradient v s (χ s a))
    (ρ := fun s => ρ s (χ s a)) (fun s hs => gradient_rate (h s hs)) ?_
  intro s hs
  refine (material_rate (h s hs) (hρ s hs)).congr_deriv ?_
  rw [hc s hs,zero_sub,neg_mul]
  rfl

end Kasumi.Evolve.Solid
#print axioms Kasumi.Evolve.Solid.flux_product
#print axioms Kasumi.Evolve.Solid.material_rate
#print axioms Kasumi.Evolve.Solid.mass_product_rate
#print axioms Kasumi.Evolve.Solid.mass_defect
#print axioms Kasumi.Evolve.Solid.mass_constant
