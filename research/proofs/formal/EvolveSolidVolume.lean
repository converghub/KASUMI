import EvolveSolidMass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.ProjIcc

/-! Liouville's formula without a nonvanishing assumption on the Jacobian.
Even in vacuum, a finite continuous divergence history preserves orientation. -/
noncomputable section
namespace Kasumi.Evolve.Solid
open Coupled Set Filter
open scoped Topology

variable {χ v : Field} {ρ : Density} {t p q : ℝ} {a : Vec}

def dilation (χ v : Field) (a : Vec) (t : ℝ) := trace (gradient v t (χ t a))

theorem dilation_continuous (h : MotionAt χ v t a)
    (hv : ContDiffAt ℝ 1 (Function.uncurry v) (t,χ t a)) :
    ContinuousAt (dilation χ v a) t := by
  have hc := (continuousAt_id' t).prodMk h.velocity.self_of_nhds.continuousAt
  have hd (i : Axis) : ContinuousAt (fun s => gradient v s (χ s a) i i) t := by
    let u : ℝ × Vec := (0,Pi.single i 1)
    have hf := (hv.fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := u))
    refine (continuousAt_pi.mp (hf.continuousAt.comp (f := fun s => (s,χ s a)) hc) i).congr ?_
    filter_upwards [hc.tendsto.eventually (hv.eventually (by simp))] with s hs
    unfold gradient
    rw [(slice (hs.differentiableAt le_rfl)).fderiv]
    rfl
  unfold dilation trace
  simp only [Fin.sum_univ_three]
  exact ((hd 0).add (hd 1)).add (hd 2)

/-- The coefficient only needs to be continuous on the closed interval.
Clamping to the endpoints allows an ordinary antiderivative at both ends. -/
theorem scalar_exponential {J D : ℝ → ℝ}
    (hd : ContinuousOn D (uIcc p q))
    (hj : ∀ s ∈ uIcc p q, HasDerivAt J (D s * J s) s) :
    J q = J p * Real.exp (∫ s in p..q, D s) := by
  let g := (uIcc p q).restrict D ∘ projIcc (p ⊓ q) (p ⊔ q) inf_le_sup
  have hg : Continuous g :=
    (continuousOn_iff_continuous_restrict.mp hd).comp continuous_projIcc
  have he : EqOn g D (uIcc p q) := by
    intro s hs
    unfold g
    rw [Function.comp_apply,projIcc_of_mem _ hs]
    rfl
  let G := fun s => ∫ u in p..s, g u
  have hG (s : ℝ) : HasDerivAt G (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable p s)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hzero (s : ℝ) (hs : s ∈ uIcc p q) :
      HasDerivAt (fun u => J u * Real.exp (-G u)) 0 s := by
    refine ((hj s hs).mul (hG s).neg.exp).congr_deriv ?_
    rw [he hs]
    ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := p) (b := q) (f' := fun _ => 0) hzero intervalIntegrable_const
  have hprod : J q / Real.exp (∫ s in p..q, g s) = J p := by
    simpa [G,Real.exp_neg,div_eq_mul_inv] using sub_eq_zero.mp
      (show J q * Real.exp (-G q) - J p * Real.exp (-G p) = 0 by simpa using hconst.symm)
  rw [← intervalIntegral.integral_congr he]
  exact (div_eq_iff (Real.exp_pos _).ne').mp hprod

theorem liouville (h : ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hd : ContinuousOn (dilation χ v a) (uIcc p q)) :
    jac (gradient χ q a) =
      jac (gradient χ p a) * Real.exp (∫ s in p..q, dilation χ v a s) :=
  scalar_exponential (J := fun s => jac (gradient χ s a)) hd
    (fun s hs => determinant_rate (h s hs))

theorem orientation (h : ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hd : ContinuousOn (dilation χ v a) (uIcc p q))
    (hj : 0 < jac (gradient χ p a)) : 0 < jac (gradient χ q a) := by
  rw [liouville h hd]
  exact mul_pos hj (Real.exp_pos _)

theorem density_transport (h : ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hv : ∀ s ∈ uIcc p q, ContDiffAt ℝ 1 (Function.uncurry v) (s,χ s a))
    (hρ : ∀ s ∈ uIcc p q, DifferentiableAt ℝ (Function.uncurry ρ) (s,χ s a))
    (hc : ∀ s ∈ uIcc p q, residual ρ v s (χ s a) = 0) :
    ρ q (χ q a) = ρ p (χ p a) * Real.exp (-(∫ s in p..q, dilation χ v a s)) := by
  have hd : ContinuousOn (dilation χ v a) (uIcc p q) :=
    fun s hs => (dilation_continuous (h s hs) (hv s hs)).continuousWithinAt
  rw [← intervalIntegral.integral_neg]
  refine scalar_exponential (J := fun s => ρ s (χ s a)) hd.neg ?_
  intro s hs
  refine (material_rate (h s hs) (hρ s hs)).congr_deriv ?_
  rw [hc s hs,zero_sub,neg_mul,mul_comm]
  rfl

end Kasumi.Evolve.Solid
#print axioms Kasumi.Evolve.Solid.dilation_continuous
#print axioms Kasumi.Evolve.Solid.scalar_exponential
#print axioms Kasumi.Evolve.Solid.liouville
#print axioms Kasumi.Evolve.Solid.orientation
#print axioms Kasumi.Evolve.Solid.density_transport
