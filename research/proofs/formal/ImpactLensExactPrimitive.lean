import ImpactLensExactRamp

/-! Integrate the cubic in its own coordinate, then transport the first three raw moments to the lower and upper shear layers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def primitive (n : ℕ) (t : ℝ) :=
  3*t^(n+3)/(n+3 : ℝ)-2*t^(n+4)/(n+4 : ℝ)

variable {h c y : ℝ}

theorem primitive_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (primitive n) (t^n*cubic t) t := by
  apply (((((hasDerivAt_id' t).pow (n+3)).const_mul 3).div_const _).sub
    ((((hasDerivAt_id' t).pow (n+4)).const_mul 2).div_const _)).congr_deriv
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.add_sub_cancel,
    show n+3-1 = n+2 by omega,show n+4-1 = n+3 by omega,mul_one,cubic]
  have h₁ : (n:ℝ)+3 ≠ 0 := by positivity
  have h₂ : (n:ℝ)+4 ≠ 0 := by positivity
  field_simp
  ring

def area (h c y : ℝ) := h*primitive 0 (phase h c y)
def moment (h c y : ℝ) :=
  h*((start h c)^2*primitive 0 (phase h c y) +
    2*start h c*h*primitive 1 (phase h c y) + h^2*primitive 2 (phase h c y))

theorem area_derivative (hh : 0 < h) (hy : y ∈ uIcc (start h c) (finish h c)) :
    HasDerivAt (area h c) (step h c y) y := by
  have hd := (primitive_derivative 0 _).comp y (derivative h c y)
  apply (hd.const_mul h).congr_deriv
  rw [core hh hy,pow_zero,one_mul]
  field_simp

theorem moment_derivative (hh : 0 < h) (hy : y ∈ uIcc (start h c) (finish h c)) :
    HasDerivAt (moment h c) (step h c y*y^2) y := by
  have hd (n : ℕ) := (primitive_derivative n _).comp y (derivative h c y)
  apply (((((hd 0).const_mul ((start h c)^2)).add ((hd 1).const_mul (2*start h c*h))).add
    ((hd 2).const_mul (h^2))).const_mul h).congr_deriv
  rw [core hh hy]
  have he : start h c + h * phase h c y = y := by
    rw [phase,mul_div_cancel₀ _ hh.ne',add_sub_cancel]
  calc
    _ = cubic (phase h c y) * (start h c + h * phase h c y)^2 := by field_simp; ring
    _ = _ := by rw [he]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.primitive_derivative
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.area_derivative
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.moment_derivative
