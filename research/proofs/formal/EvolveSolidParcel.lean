import EvolveSolidVolume
import EvolveMotion
import Mathlib.MeasureTheory.Function.Jacobian

/-! Mass conservation on arbitrary measurable label sets. Injectivity at
the final time follows from the velocity bound and injectivity at the start.
The conclusion carries integrability to avoid vacuous Bochner identities. -/
noncomputable section
namespace Kasumi.Evolve.Solid
open Coupled Set MeasureTheory
open scoped NNReal

variable {χ v : Field} {ρ : Density} {p q : ℝ} {S : Set Vec} {K : ℝ≥0}

theorem det_gradient (χ : Field) (t : ℝ) (a : Vec) :
    (fderiv ℝ (χ t) a).det = jac (gradient χ t a) := by
  let L := fderiv ℝ (χ t) a
  have h : LinearMap.toMatrix' L.toLinearMap = Matrix.of (gradient χ t a) := by
    ext i j
    have hcol : (Pi.single j 1 : Vec) = fun k => if k = j then 1 else 0 :=
      funext fun k => Pi.single_apply _ _ _
    rw [LinearMap.toMatrix'_apply,Matrix.of_apply,gradient,hcol]
    rfl
  rw [jac,← h,LinearMap.det_toMatrix']

theorem track {a : Vec} (h : ∀ s ∈ uIcc p q, MotionAt χ v s a) :
    EvolveMotion.Track v p q (fun s => χ s a) :=
  fun s hs => (h s (Icc_subset_uIcc hs)).velocity.self_of_nhds.hasDerivWithinAt

theorem parcel_injective (hpq : p ≤ q) (hv : EvolveMotion.Spatial v K p q)
    (h : ∀ a ∈ S, ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hi : InjOn (χ p) S) : InjOn (χ q) S := by
  intro a ha b hb hab
  apply hi ha hb
  apply dist_le_zero.mp
  have hd := EvolveMotion.backward hv (track (h a ha)) (track (h b hb)) (right_mem_Icc.mpr hpq)
  simpa only [hab,dist_self,zero_mul] using hd

theorem parcel_measurable (hpq : p ≤ q) (hs : MeasurableSet S)
    (hv : EvolveMotion.Spatial v K p q) (hi : InjOn (χ p) S)
    (h : ∀ a ∈ S, ∀ s ∈ uIcc p q, MotionAt χ v s a) :
    MeasurableSet (χ q '' S) := by
  refine measurable_image_of_fderivWithin (f' := fderiv ℝ (χ q)) hs ?_
    (parcel_injective hpq hv h hi)
  intro a ha
  have ha' := (h a ha q right_mem_uIcc).smooth.differentiableAt (by norm_num)
  exact (slice ha').differentiableAt.hasFDerivAt.hasFDerivWithinAt

theorem parcel_mass (hpq : p ≤ q) (hs : MeasurableSet S)
    (hv : EvolveMotion.Spatial v K p q) (hi : InjOn (χ p) S)
    (hj : ∀ a ∈ S, 0 < jac (gradient χ p a))
    (h : ∀ a ∈ S, ∀ s ∈ uIcc p q, MotionAt χ v s a)
    (hd : ∀ a ∈ S, ContinuousOn (dilation χ v a) (uIcc p q))
    (hρ : ∀ a ∈ S, ∀ s ∈ uIcc p q, DifferentiableAt ℝ (Function.uncurry ρ) (s,χ s a))
    (hc : ∀ a ∈ S, ∀ s ∈ uIcc p q, residual ρ v s (χ s a) = 0)
    (hm : IntegrableOn (ρ p) (χ p '' S)) :
    IntegrableOn (ρ q) (χ q '' S) ∧
      (∫ x in χ q '' S, ρ q x) = ∫ x in χ p '' S, ρ p x := by
  have hf (t : ℝ) (ht : t ∈ uIcc p q) (a : Vec) (ha : a ∈ S) :
      HasFDerivWithinAt (χ t) (fderiv ℝ (χ t) a) S a := by
    have ha' := (h a ha t ht).smooth.differentiableAt (by norm_num)
    exact (slice ha').differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hp := hf p left_mem_uIcc
  have hq := hf q right_mem_uIcc
  have hiq := parcel_injective hpq hv h hi
  have he : EqOn (fun a => |(fderiv ℝ (χ q) a).det| • ρ q (χ q a))
      (fun a => |(fderiv ℝ (χ p) a).det| • ρ p (χ p a)) S := by
    intro a ha
    dsimp only
    rw [det_gradient χ q,det_gradient χ p,abs_of_pos (orientation (h a ha) (hd a ha) (hj a ha)),
      abs_of_pos (hj a ha),smul_eq_mul,smul_eq_mul,mul_comm,
      mass_constant (h a ha) (hρ a ha) (hc a ha),mul_comm]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hq hiq,
    integrableOn_congr_fun he hs,← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hs hp hi,integral_image_eq_integral_abs_det_fderiv_smul volume hs hq hiq,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs hp hi]
  exact ⟨hm,setIntegral_congr_fun hs he⟩

end Kasumi.Evolve.Solid
#print axioms Kasumi.Evolve.Solid.det_gradient
#print axioms Kasumi.Evolve.Solid.track
#print axioms Kasumi.Evolve.Solid.parcel_injective
#print axioms Kasumi.Evolve.Solid.parcel_measurable
#print axioms Kasumi.Evolve.Solid.parcel_mass
