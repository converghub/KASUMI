import SimplexRay
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Outward reference area vectors and pointwise matching on two sides
of an interior face. The polynomial correction changes no normal trace. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

variable {x y : Pt I} {f g : Side I} {n : ℕ}

def conormal (f : Side I) (i : I) := -baryGrad f i

omit [DecidableEq I] in
theorem face_iff : OnFace f x ↔ bary f x = 0 := by cases f <;> rfl

theorem normal_dot (v : Field I) (f : Side I) (x : Pt I) :
    normal v f x = conormal f ⬝ᵥ point v x := by
  cases f with
  | none => simp [normal,conormal,baryGrad,dotProduct,point]
  | some i => simp [normal,conormal,baryGrad,dotProduct,point]

theorem H_normal (hx : OnFace f x) : H x (conormal f) = 0 := by
  funext i
  cases f with
  | none =>
    have hs : ∑ j, x j = 1 := (sub_eq_zero.mp hx).symm
    simp [conormal,H,baryGrad,hs]
  | some j =>
    have hz : x j = 0 := hx
    by_cases h : j = i
    · subst j; simp [conormal,H,baryGrad,hz]
    · simp [conormal,H,baryGrad,hz,h]

theorem normal_ray (f : Side I) (h : OnFace g x) :
    normal (ray f) g x = if g = f then 1 else 0 := by
  have he := ray_bary f g x
  rw [face_iff.mp h,zero_sub] at he
  rw [normal_dot]
  simp only [advect,(bary_der _ _ _).der] at he
  simp only [conormal,dotProduct,point,neg_mul,sum_neg_distrib,mul_comm (baryGrad _ _),he,neg_neg]

theorem paired_trace {v w : Field I} {δ η : Side I → ℝ} (c d : Index I n → ℝ)
    (hx : OnFace f x) (hy : OnFace g y) (hp : normal v f x + normal w g y = 0)
    (hr : δ f + η g = 0) :
    normal (updated v δ c) f x + normal (updated w η d) g y = 0 := by
  rw [normal_updated _ _ _ hx,normal_updated _ _ _ hy,add_add_add_comm,hp,← mul_add,hr,
    mul_zero,add_zero]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.face_iff
#print axioms Kasumi.Simplex.normal_dot
#print axioms Kasumi.Simplex.H_normal
#print axioms Kasumi.Simplex.normal_ray
#print axioms Kasumi.Simplex.paired_trace
