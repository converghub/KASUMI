import medium_lake

/-! Vertical translation and nonuniform shear are independent coordinates.
Only the shear enters the gradient, but both move the material surface. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Set
open scoped RealInnerProductSpace

abbrev Duo := EuclideanSpace ℝ (Fin 2)

def vec2 (a b : ℝ) : Duo := !₂[a,b]

theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

theorem vec2_work (a b : ℝ) (w : Duo) : ⟪vec2 a b,w⟫ = a * w 0 + b * w 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two,vec2_zero,vec2_one]
  simp [mul_comm]

def duoKernel : Kernel Duo where
  e i x := if i = 1 then vec2 1 (profile (x 0)) else 0
  smooth i := by
    by_cases hi : i = 1
    · simp only [if_pos hi]
      apply contDiff_euclidean.mpr
      intro j
      fin_cases j
      · exact contDiff_const
      · exact profile_smooth.comp (contDiff_apply ℝ ℝ (0 : Axis))
    · simp only [if_neg hi]
      exact contDiff_const

theorem duo_value (q : Duo) (x : Vec) (i : Axis) :
    displ duoKernel q x i = if i = 1 then q 0 + profile (x 0) * q 1 else 0 := by
  by_cases hi : i = 1 <;> simp only [displ,duoKernel,hi,if_true,if_false,vec2_work,
    one_mul,inner_zero_left]

theorem duo_grad (q : Duo) (x : Vec) :
    grad duoKernel q x = grad (shearKernel profile profile_smooth) (q 1) x := by
  let shift : Vec := fun i => if i = 1 then q 0 else 0
  have he : displ duoKernel q =
      fun y => shift + displ (shearKernel profile profile_smooth) (q 1) y := by
    funext y i
    rw [duo_value]
    by_cases hi : i = 1 <;> simp [shift,displ,shearKernel,hi,mul_comm]
  rw [← grad_displ,← grad_displ,he]
  funext i j
  unfold spatial
  rw [fderiv_const_add]

theorem duo_simple (q : Duo) : simple duoKernel q (fun x => 2 * x 0 * q 1) := by
  intro x i j
  rw [duo_grad]
  have hh := simple_profile profile profile_smooth x i j
  simp [grad,profile_deriv] at hh
  simp [grad,hh,ite_mul,mul_ite,mul_comm]

theorem duo_triangular : Triangular duoKernel := by
  intro i x y he
  by_cases hi : i = 1
  · subst i
    simp [duoKernel,he 0 (by decide)]
  · simp [duoKernel,hi]

theorem duo_surface (q : Duo) {z : ℝ} (hz : |z| ≤ 1) :
    Benchmark.point z (q 0 + profile z * q 1) ∈
      frontier (place duoKernel q '' lake.liquid) ∩
      frontier (place duoKernel q '' lake.gas) := by
  have hi := triangular_injective _ duo_triangular q
  rw [disjoint_front (A := lake.liquid) (B := lake.gas) _ lake.compact hi.injOn
    (fun _ h => h.1.1) diff_subset lake.partition.2.1.symm]
  refine ⟨Benchmark.point z 0,surface_line hz,?_⟩
  funext i
  fin_cases i <;> simp [Benchmark.point,place,duo_value]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.vec2_zero
#print axioms Kasumi.FreeBoundary.Medium.vec2_one
#print axioms Kasumi.FreeBoundary.Medium.vec2_work
#print axioms Kasumi.FreeBoundary.Medium.duo_value
#print axioms Kasumi.FreeBoundary.Medium.duo_grad
#print axioms Kasumi.FreeBoundary.Medium.duo_simple
#print axioms Kasumi.FreeBoundary.Medium.duo_triangular
#print axioms Kasumi.FreeBoundary.Medium.duo_surface
