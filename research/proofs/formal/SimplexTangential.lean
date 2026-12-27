import SimplexPermutation
import SimplexSecant

/-! Equality along a shared P2 face constrains the Jacobians. After
relabeling their difference has only one reference direction, normal
to that face. No relation between the two off-face nodes is required. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

variable {x y : Pt I} {f : Side I} {e : Labels I} {F G : Field I}

def SharedTrace (e : Labels I) (f : Side I) (p q : Scalar I) :=
  ∀ x, OnFace f x → p x = q (remap e x)

def Contact (e : Labels I) (f : Side I) (F G : Field I) :=
  ∀ j, SharedTrace e f (F j) (G j)

def matrixJ (F : Field I) (x : Pt I) := Matrix.of (fun a i => jac F a i x)

omit [DecidableEq I] in
theorem contact_nodes {v v' : Vertices I ℝ} {z z' : Edges I ℝ}
    (h : ∀ i, SharedData e f (v i) (v' i) (z i) (z' i)) :
    Contact e f (nodalField v z) (nodalField v' z') :=
  fun i _ hx => shared_values (h i) hx

omit [DecidableEq I] in
theorem contact_point (hc : Contact e f F G) (hx : OnFace f x) :
    point F x = point G (remap e x) := funext fun j => hc j x hx

omit [Fintype I] [DecidableEq I] in
theorem centered_points (x v : Pt I) : midpoint ℝ (x-v) (x+v) = x := by
  funext i
  rw [midpoint_value,Pi.sub_apply,Pi.add_apply]
  ring

theorem centered_action (hF : ∀ i, Poly 2 (F i)) (x v : Pt I) :
    2 • (matrixJ F x *ᵥ v) = point F (x+v) - point F (x-v) := by
  have h := secant_action hF (x-v) (x+v)
  rw [centered_points,show x+v-(x-v) = (2:ℕ) • v by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,two_smul]
    ring,map_nsmul] at h
  rw [← h]
  exact congrArg (fun w : Pt I => (2:ℕ) • w)
    (funext fun j => (derivative_action hF x v j).symm)

theorem shift_face (hx : OnFace f x) {v : Pt I} (h : conormal f ⬝ᵥ v = 0) :
    OnFace f (x+v) := by rw [face_iff,conormal_shift,h,sub_zero,face_iff.mp hx]

theorem tangent_action (hF : ∀ i, Poly 2 (F i)) (hG : ∀ i, Poly 2 (G i))
    (hc : Contact e f F G) (hx : OnFace f x) {v : Pt I} (h : conormal f ⬝ᵥ v = 0) :
    (matrixJ G (remap e x) * labelMatrix e - matrixJ F x) *ᵥ v = 0 := by
  have ha := contact_point hc (shift_face hx h)
  have hb := contact_point hc (shift_face hx (v := -v) (by rw [dotProduct_neg,h,neg_zero]))
  rw [remap_shift] at ha
  rw [remap_shift,mulVec_neg,← sub_eq_add_neg,← sub_eq_add_neg] at hb
  have he := (centered_action hF x v).trans
    ((congrArg₂ (· - ·) ha hb).trans (centered_action hG _ _).symm)
  rw [sub_mulVec,← mulVec_mulVec,sub_eq_zero]
  funext i
  have a := congrFun he i
  simp only [Pi.smul_apply,two_smul] at a
  linarith

theorem normal_rank {M : Matrix I I ℝ} {n b : Pt I} (hb : n ⬝ᵥ b = 1)
    (h : ∀ v, n ⬝ᵥ v = 0 → M *ᵥ v = 0) : M = vecMulVec (M *ᵥ b) n := by
  refine Matrix.ext fun a j => ?_
  have he := h (Pi.single j 1 - n j • b) (by
    rw [dotProduct_sub,dotProduct_single_one,dotProduct_smul,hb,smul_eq_mul,mul_one,sub_self])
  rw [mulVec_sub,mulVec_single_one,mulVec_smul,sub_eq_zero] at he
  rw [vecMulVec_apply,mul_comm]
  exact congrFun he a

theorem contact_rank (hF : ∀ i, Poly 2 (F i)) (hG : ∀ i, Poly 2 (G i))
    (hc : Contact e f F G) (hx : OnFace f x) :
    ∃ z, matrixJ G (remap e x) * labelMatrix e = matrixJ F x + vecMulVec z (conormal f) := by
  have h : conormal f ⬝ᵥ point (ray f) x = 1 := by
    rw [← normal_dot,normal_ray f hx,if_pos rfl]
  have he := normal_rank h (fun _ hv => tangent_action hF hG hc hx hv)
  exact ⟨_,by rw [add_comm]; exact sub_eq_iff_eq_add.mp he⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.contact_nodes
#print axioms Kasumi.Simplex.contact_point
#print axioms Kasumi.Simplex.centered_points
#print axioms Kasumi.Simplex.centered_action
#print axioms Kasumi.Simplex.shift_face
#print axioms Kasumi.Simplex.tangent_action
#print axioms Kasumi.Simplex.normal_rank
#print axioms Kasumi.Simplex.contact_rank
