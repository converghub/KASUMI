import SimplexTraceControls

/-! Move one vertex towards a second along the selected edge. All
formulas are local to the face and equivariant under relabeling. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix

def moveKnot (i j : Side I) (t : ℝ) (x : Pt I) :=
  x + (t * bary i x) • (knot j - knot i)

theorem shifted_knot (f i : Side I) :
    baryGrad f ⬝ᵥ knot i = bary f (knot i) - bary f (0 : Pt I) := by
  have h := bary_shift (0 : Pt I) (knot i) f
  rw [zero_add] at h
  linarith

theorem moved_bary (i j f : Side I) (t : ℝ) (x : Pt I) :
    bary f (moveKnot i j t x) =
      bary f x + t * bary i x * ((if f = j then 1 else 0) - (if f = i then 1 else 0)) := by
  rw [moveKnot,bary_shift,dotProduct_smul,dotProduct_sub,shifted_knot,shifted_knot,
    bary_knot,bary_knot,smul_eq_mul]
  ring

theorem remap_move (e : Labels I) (i j : Side I) (t : ℝ) (x : Pt I) :
    remap e (moveKnot i j t x) = moveKnot (e i) (e j) t (remap e x) := by
  funext k
  change bary (some k) (remap e (moveKnot i j t x)) =
    bary (some k) (moveKnot (e i) (e j) t (remap e x))
  rw [remap_bary,moved_bary,moved_bary,mapped_bary,remap_bary]
  simp only [e.symm_apply_eq]

theorem move_face {f i j : Side I} (hi : i ≠ f) (hj : j ≠ f) (t : ℝ) {x : Pt I}
    (hx : OnFace f x) : OnFace f (moveKnot i j t x) := by
  rw [face_iff,moved_bary,if_neg hj.symm,if_neg hi.symm,sub_self,mul_zero,add_zero]
  exact face_iff.mp hx

theorem remap_cont (e : Labels I) : Continuous (remap e) :=
  continuous_pi fun i => (poly_contDiff (poly_bary (e.symm (some i)))).continuous

theorem move_cont (i j : Side I) (t : ℝ) : Continuous (moveKnot i j t) :=
  continuous_id.add ((continuous_const.mul (poly_contDiff (poly_bary i)).continuous).smul
    continuous_const)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.shifted_knot
#print axioms Kasumi.Simplex.moved_bary
#print axioms Kasumi.Simplex.remap_move
#print axioms Kasumi.Simplex.move_face
#print axioms Kasumi.Simplex.remap_cont
#print axioms Kasumi.Simplex.move_cont
