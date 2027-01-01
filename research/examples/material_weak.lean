import material_profile
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! A stationary momentum test on all of three-dimensional material space.
The tangential columns can jump between layers. The traction on planes
normal to the third coordinate is common to all layers. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open MeasureTheory Filter

def Weak (P : Vec → Mat) : Prop :=
  ∀ (i j : Axis) (f : Vec → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
    Integrable (fun x => P x i j * fderiv ℝ f x (Pi.single j 1)) ∧
    (∫ x, P x i j * fderiv ℝ f x (Pi.single j 1)) = 0

theorem weak_layers {P : Vec → Mat} {A : ℝ → Mat} {N : Vec}
    (hm : ∀ i j, Measurable (fun z => A z i j))
    (hb : ∃ C, ∀ z i j, |A z i j| ≤ C)
    (hn : ∀ z i, A z i 2 = N i)
    (he : ∀ᵐ X : Vec, P X = A (X 2)) : Weak P := by
  intro i j f hf hc
  let v : Vec := Pi.single j 1
  let B := fun X : Vec => A (X 2) i j
  let D := fun X => fderiv ℝ f X v
  have hi : AEStronglyMeasurable B volume :=
    ((hm i j).comp (measurable_pi_apply 2)).aestronglyMeasurable
  obtain ⟨C,hC⟩ := hb
  have hB : ∃ c, ∀ x, ‖B x‖ ≤ c :=
    ⟨C,fun X => by rw [Real.norm_eq_abs]; exact hC _ _ _⟩
  have h₁ : Integrable (fun X => B X * f X) :=
    (hf.continuous.integrable_of_hasCompactSupport hc).bdd_mul hi hB
  have hD : Continuous D := (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have h₂ : Integrable (fun X => B X * D X) :=
    (hD.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)).bdd_mul hi hB
  have h₃ (x : Vec) : HasLineDerivAt ℝ B 0 x v := by
    have heq : (fun t : ℝ => B (x + t • v)) = (fun _ => B x) := by
      funext t
      by_cases hj : j = 2
      · simp only [B,hj,hn]
      · simp [B,v,Pi.single_apply,hj,Ne.symm hj]
    unfold HasLineDerivAt
    rw [heq]
    exact hasDerivAt_const 0 _
  have h₄ (x : Vec) : HasLineDerivAt ℝ f (D x) x v :=
    (hf.differentiable le_rfl x).hasFDerivAt.hasLineDerivAt v
  have hz := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f' := fun _ => (0:ℝ))
    (by simp) h₂ h₁ h₃ h₄
  have heq : (fun x => P x i j * fderiv ℝ f x (Pi.single j 1)) =ᵐ[volume]
      (fun X => B X * D X) := by
    filter_upwards [he] with X hX
    rw [hX]
  refine ⟨h₂.congr heq.symm,(integral_congr_ae heq).trans ?_⟩
  simpa using hz

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.weak_layers
