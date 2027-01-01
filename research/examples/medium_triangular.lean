import medium_interface
import medium_shear

/-! Triangular material displacements may depend nonlinearly on earlier
coordinates. Their amplitudes need no smallness bound. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Triangular (L : Kernel H) : Prop :=
  ∀ (i : Axis) (x y : Vec), (∀ j : Axis, j < i → x j = y j) → L.e i x = L.e i y

variable (L : Kernel H) (h : Triangular L)
include h

theorem triangular_basis (x : Vec) {i j : Axis} (hij : i ≤ j) : basis L x i j = 0 := by
  let v := (Pi.single j 1 : Vec)
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have he := ((L.smooth i).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hc : (fun t : ℝ => L.e i (x + t • v)) = (fun _ => L.e i x) := by
    funext t
    apply h
    intro k hk
    have hn : k ≠ j := (lt_of_lt_of_le hk hij).ne
    simp [v,Pi.single_apply,hn,Ne.symm]
  change HasDerivAt (fun t : ℝ => L.e i (x + t • v)) _ _ at he
  rw [hc] at he
  simpa [basis,v] using he.unique (hasDerivAt_const (0 : ℝ) (L.e i x))

theorem triangular_volume (q : H) (x : Vec) : vol L q x = 1 := by
  simp (disch := decide) [vol,jac,Matrix.det_fin_three,matrix,eye,grad,triangular_basis L h x]

theorem triangular_injective (q : H) : Function.Injective (place L q) := by
  intro x y he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi := congrFun he i
    change x i + ⟪L.e i x,q⟫ = y i + ⟪L.e i y,q⟫ at hi
    rw [h i x y ih] at hi
    exact add_right_cancel hi

omit h in
theorem shear_triangular (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    Triangular (shearKernel f hf) := by
  intro i x y he
  by_cases hi : i = 1
  · subst i
    simp [shearKernel,he 0 (by decide)]
  · simp [shearKernel,hi]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.triangular_basis
#print axioms Kasumi.FreeBoundary.Medium.triangular_volume
#print axioms Kasumi.FreeBoundary.Medium.triangular_injective
#print axioms Kasumi.FreeBoundary.Medium.shear_triangular
