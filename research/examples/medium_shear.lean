import medium_stress

/-! The exact work of a nonuniform simple shear in the quartic material.
The test displacement is the deformation itself. The work is elastic. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Material MeasureTheory
open Material.Sweep (root root_cube)
open Impact.Solid (cofactor)
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def simple (L : Kernel H) (q : H) (d : Vec → ℝ) : Prop :=
  ∀ x i j, grad L q x i j = if i = 1 ∧ j = 0 then d x else 0

variable (L : Kernel H) {q : H} {d : Vec → ℝ}

theorem shear_volume (h : simple L q d) (x : Vec) : vol L q x = 1 := by
  unfold simple at h
  simp [vol,jac,Matrix.det_fin_three,matrix,eye,h]

theorem shear_valid (h : simple L q d) (K : Set Vec) : q ∈ Good L K := by
  intro x _
  rw [shear_volume L h x]
  exact one_pos

theorem shear_point (h : simple L q d) (k p : ℝ) (x : Vec) :
    contract (piola L k p q x) (spatial (displ L q) x) =
      k * ((2 + 4/3 * (d x)^2) * (d x)^2) := by
  have hr : root 1 = 1 := by
    apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_inj.mp
    rw [root_cube,one_pow]
  have hv := shear_volume L h x
  unfold simple at h
  rw [grad_displ]
  simp [contract, Fin.sum_univ_three, h]
  simp [piola,hv,hr,quarticPiola,cofactor,Matrix.adjugate_fin_three,
    contract,Fin.sum_univ_three,matrix,eye,h]
  ring

theorem shear_work (b : Body) (h : simple L q d) :
    (∫ x, contract (piola L 0 b.pressure q x) (spatial (displ L q) x) ∂b.vol) +
    (∫ x, contract (piola L 1 0 q x) (spatial (displ L q) x) ∂b.shear) =
    ∫ x, (2 + 4/3 * (d x)^2) * (d x)^2 ∂b.shear := by
  simp [shear_point L h]

theorem shear_positive (b : Body) (h : simple L q d)
    (hp : 0 < b.shear {x | d x ≠ 0}) :
    0 < ∫ x, (2 + 4/3 * (d x)^2) * (d x)^2 ∂b.shear := by
  have hd : Continuous d := by
    have he : d = fun x => ⟪basis L x 1 0,q⟫ := by
      funext x
      simpa [grad] using (h x 1 0).symm
    rw [he]
    exact (smooth_basis L 1 0).continuous.inner continuous_const
  have hc : Continuous (fun x => (2 + 4/3 * (d x)^2) * (d x)^2) := by fun_prop
  have hi := on_compact_integrable b.compact b.shear_inside hc
  refine (integral_pos_iff_support_of_nonneg (fun x => ?_) hi).mpr ?_
  · positivity
  · apply lt_of_lt_of_le hp (measure_mono ?_)
    intro x hx
    change d x ≠ 0 at hx
    change (2 + 4/3 * (d x)^2) * (d x)^2 ≠ 0
    exact mul_ne_zero (by positivity) (pow_ne_zero _ hx)

/-- A transverse displacement from any twice continuously differentiable profile. -/
def shearKernel (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : Kernel ℝ where
  e i x := if i = 1 then f (x 0) else 0
  smooth i := by
    by_cases hi : i = 1
    · simp only [if_pos hi]
      exact hf.comp (contDiff_apply ℝ ℝ (0 : Axis))
    · simp only [if_neg hi]
      exact contDiff_const

theorem simple_profile (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    simple (shearKernel f hf) 1 (fun x => deriv f (x 0)) := by
  intro x i j
  have hd := ((hf.differentiable (by norm_num) (x 0)).hasDerivAt.comp_hasFDerivAt
    (f := fun y : Vec => y 0) x (hasFDerivAt_apply (𝕜 := ℝ) 0 x))
  by_cases hi : i = 1
  · simp only [grad,basis,shearKernel,if_pos hi]
    rw [show (fun x : Vec => f (x 0)) = f ∘ (fun y : Vec => y 0) from rfl,hd.fderiv]
    by_cases hj : j = 0 <;> simp [hi,hj,Ne.symm,Pi.single_apply]
  · simp [grad,basis,shearKernel,hi]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.shear_volume
#print axioms Kasumi.FreeBoundary.Medium.shear_valid
#print axioms Kasumi.FreeBoundary.Medium.shear_point
#print axioms Kasumi.FreeBoundary.Medium.shear_work
#print axioms Kasumi.FreeBoundary.Medium.shear_positive
#print axioms Kasumi.FreeBoundary.Medium.simple_profile
