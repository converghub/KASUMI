import ImpactReinforcedBody

/-! For a smooth stored energy, the derivative recovered from any
pathwise Piola law is its genuine Fréchet derivative. Vanishing
nonnegative energies have a vanishing Piola stress as well. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff
open Finset

def probeMatrix (i j : Axis) : Mat := fun a b => if a = i ∧ b = j then 1 else 0

theorem probe_contract (B : Mat) (i j : Axis) : contract B (probeMatrix i j) = B i j := by
  simp [contract,probeMatrix,ite_and]

theorem first_derivative {S : Material} {F : Mat} (h : DifferentiableAt ℝ S.W F) (H : Mat) :
    fderiv ℝ S.W F H = contract (S.P F) H := by
  have ht : ∀ i j, HasDerivAt (fun t : ℝ => (F + t • H) i j) (H i j) 0 := by
    intro i j
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (H i j)).const_add (F i j))
  have hd := S.potential (fun t => F + t • H) 0 H ht
  simp only [zero_smul,add_zero] at hd
  exact (show HasDerivAt (fun t : ℝ => S.W (F + t • H)) (fderiv ℝ S.W F H) 0 from
    h.hasFDerivAt.hasLineDerivAt H).unique hd

theorem piola_derivative {S : Material} {F : Mat} (h : DifferentiableAt ℝ S.W F)
    (i j : Axis) : S.P F i j = fderiv ℝ S.W F (probeMatrix i j) :=
  ((first_derivative h _).trans (probe_contract _ _ _)).symm

theorem piola_smooth {S : Material} (h : ContDiff ℝ ∞ S.W) : ContDiff ℝ ∞ S.P := by
  have hd := h.differentiable (by simp)
  have hc : ContDiff ℝ ∞ (fderiv ℝ S.W) := h.fderiv_right (by simp)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [piola_derivative (S := S) (hd _)]
  exact hc.clm_apply contDiff_const

theorem piola_vanishes {S : Material} (h : ContDiff ℝ ∞ S.W)
    (hn : ∀ X, 0 ≤ S.W X) {F : Mat} (hf : S.W F = 0) : S.P F = 0 := by
  have he : IsLocalMin S.W F := Eventually.of_forall fun X => hf.trans_le (hn X)
  funext i j
  rw [piola_derivative (h.differentiable (by simp) F),he.fderiv_eq_zero]
  rfl

theorem piola_germ {S T : Material} (hS : ContDiff ℝ ∞ S.W) (hT : ContDiff ℝ ∞ T.W)
    {F : Mat} (hf : S.W =ᶠ[𝓝 F] T.W) : S.P =ᶠ[𝓝 F] T.P := by
  filter_upwards [hf.fderiv (𝕜 := ℝ)] with X hx
  funext i j
  rw [piola_derivative (hS.differentiable (by simp) X),
    piola_derivative (hT.differentiable (by simp) X),hx]

structure Physical (S : Material) : Prop where
  smooth : ContDiff ℝ ∞ S.W
  objective : ∀ Q F : Mat, gram Q Q = eye → jac Q = 1 → S.W (stretch Q F) = S.W F
  nonneg : ∀ F, 0 ≤ S.W F

def scaledAdd (A B : Material) (c : ℝ) : Material where
  W := fun X => A.W X + c * B.W X
  P := fun X => A.P X + c • B.P X
  potential := by
    intro F t H ht
    apply ((A.potential F t H ht).add ((B.potential F t H ht).const_mul c)).congr_deriv
    simp only [contract,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_sum,mul_assoc]

def product (A B : Material) : Material where
  W := fun X => A.W X * B.W X
  P := fun X => B.W X • A.P X + A.W X • B.P X
  potential := by
    intro F t H ht
    apply ((A.potential F t H ht).mul (B.potential F t H ht)).congr_deriv
    rw [mul_comm _ (B.W (F t))]
    simp only [contract,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_sum,mul_assoc]

def compose (f : ℝ → ℝ) (hf : Differentiable ℝ f) (A : Material) : Material where
  W := f ∘ A.W
  P := fun X => deriv f (A.W X) • A.P X
  potential := by
    intro F t H ht
    apply (((hf _).hasDerivAt.comp t (A.potential F t H ht))).congr_deriv
    simp only [contract,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

variable {A B : Material}

theorem physical_add (hA : Physical A) (hB : Physical B) {c : ℝ} (hc : 0 ≤ c) :
    Physical (scaledAdd A B c) := by
  refine ⟨hA.smooth.add (contDiff_const.mul hB.smooth),fun Q F hQ hJ => ?_,fun F => ?_⟩
  · simp only [scaledAdd,hA.objective Q F hQ hJ,hB.objective Q F hQ hJ]
  exact add_nonneg (hA.nonneg _) (mul_nonneg hc (hB.nonneg _))

theorem physical_product (hA : Physical A) (hB : Physical B) :
    Physical (product A B) := by
  refine ⟨hA.smooth.mul hB.smooth,fun Q F hQ hJ => ?_,fun F => ?_⟩
  · simp only [product,hA.objective Q F hQ hJ,hB.objective Q F hQ hJ]
  exact mul_nonneg (hA.nonneg _) (hB.nonneg _)

theorem physical_compose {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ≥ 0, 0 ≤ f x) (hA : Physical A) :
    Physical (compose f (hf.differentiable (by simp)) A) := by
  refine ⟨hf.comp hA.smooth,fun Q F hQ hJ => ?_,fun F => hn _ (hA.nonneg F)⟩
  simp only [compose,Function.comp_apply,hA.objective Q F hQ hJ]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.probe_contract
#print axioms Kasumi.Impact.Atlas.Reinforced.first_derivative
#print axioms Kasumi.Impact.Atlas.Reinforced.piola_derivative
#print axioms Kasumi.Impact.Atlas.Reinforced.piola_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.piola_vanishes
#print axioms Kasumi.Impact.Atlas.Reinforced.piola_germ
#print axioms Kasumi.Impact.Atlas.Reinforced.physical_add
#print axioms Kasumi.Impact.Atlas.Reinforced.physical_product
#print axioms Kasumi.Impact.Atlas.Reinforced.physical_compose
