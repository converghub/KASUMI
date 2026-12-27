import SimplexPair

/-! A bijection of the vertex sets transports barycentric coordinates.
Equality of P2 data on the shared vertices and undirected edges yields
equality along the full affine face, with any interior node ordering. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

abbrev Labels (I : Type) := Equiv.Perm (Side I)

def remap (e : Labels I) (x : Pt I) (j : I) := bary (e.symm (some j)) x
def labelMatrix (e : Labels I) : Matrix I I ℝ := Matrix.of fun i => baryGrad (e.symm (some i))

variable {f : Side I} {x : Pt I}

omit [DecidableEq I] in
theorem remap_bary (e : Labels I) (x : Pt I) (g : Side I) :
    bary g (remap e x) = bary (e.symm g) x := by
  cases g with
  | some j => rfl
  | none =>
    have h := (Equiv.sum_comp e.symm (fun v => bary v x)).trans (bary_sum x)
    rw [Fintype.sum_option] at h
    exact sub_eq_iff_eq_add.mpr h.symm

omit [DecidableEq I] in
theorem mapped_bary (e : Labels I) (x : Pt I) (g : Side I) :
    bary (e g) (remap e x) = bary g x := by rw [remap_bary,e.symm_apply_apply]

omit [DecidableEq I] in
theorem remap_inside (e : Labels I) (hx : Inside x) : Inside (remap e x) :=
  ⟨fun _ => bary_nonneg hx _,show 0 ≤ bary none (remap e x) by
    rw [remap_bary]; exact bary_nonneg hx _⟩

omit [DecidableEq I] in
theorem remap_face (e : Labels I) (hx : OnFace f x) : OnFace (e f) (remap e x) := by
  rw [face_iff,mapped_bary]
  exact face_iff.mp hx

theorem bary_shift (x v : Pt I) (f : Side I) :
    bary f (x+v) = bary f x + baryGrad f ⬝ᵥ v := by
  cases f with
  | none =>
    simp only [bary,baryGrad,slack,Pi.add_apply,dotProduct,neg_one_mul,sum_neg_distrib,
      sum_add_distrib]
    ring
  | some i => simp [bary,baryGrad,coord,dotProduct]

theorem remap_shift (e : Labels I) (x v : Pt I) :
    remap e (x+v) = remap e x + (labelMatrix e) *ᵥ v :=
  funext fun _ => bary_shift _ _ _

theorem conormal_shift (x v : Pt I) (f : Side I) :
    bary f (x+v) = bary f x - conormal f ⬝ᵥ v := by
  rw [bary_shift]
  simp only [conormal,dotProduct,neg_mul,sum_neg_distrib,sub_neg_eq_add]

theorem conormal_labels (e : Labels I) (f : Side I) :
    conormal (e f) ᵥ* labelMatrix e = conormal f := by
  funext j
  let v : Pt I := Pi.single j 1
  have he := mapped_bary e (0+v) f
  rw [remap_shift,conormal_shift,conormal_shift,mapped_bary,dotProduct_mulVec] at he
  simpa only [v,dotProduct_single_one] using sub_right_inj.mp he

def SharedData (e : Labels I) (f : Side I) (v v' : Side I → ℝ)
    (z z' : Side I → Side I → ℝ) :=
  (∀ i, i ≠ f → v i = v' (e i)) ∧
  (∀ i j, i ≠ f → j ≠ f → z i j + z j i = z' (e i) (e j) + z' (e j) (e i))

omit [DecidableEq I] in
theorem nodal_twice (v : Side I → ℝ) (z : Side I → Side I → ℝ) (x : Pt I) :
    2 * nodal v z x = (∑ i, 2 * v i * vertexShape i x) +
      ∑ i, ∑ j, (z i j + z j i) * edgeShape i j x := by
  have h : ∑ i, ∑ j, z j i * edgeShape i j x = ∑ i, ∑ j, z i j * edgeShape i j x := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [edgeShape,edgeShape,mul_comm (bary j x)]
  simp only [nodal,add_mul,sum_add_distrib,h,mul_assoc,← mul_sum]
  ring

omit [DecidableEq I] in
theorem shared_values {v v' : Side I → ℝ} {z z' : Side I → Side I → ℝ} {e : Labels I}
    (hs : SharedData e f v v' z z') (hx : OnFace f x) :
    nodal v z x = nodal v' z' (remap e x) := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [nodal_twice,nodal_twice]
  congr 1
  · rw [← Equiv.sum_comp e (fun i => 2*v' i*vertexShape i (remap e x))]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i = f
    · simp [h,vertexShape,mapped_bary,face_iff.mp hx]
    · rw [hs.1 _ h,vertexShape,vertexShape,mapped_bary]
  · rw [← Equiv.sum_comp e (fun i => ∑ j, (z' i j + z' j i)*edgeShape i j (remap e x))]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e (fun j => (z' (e i) j + z' j (e i))*edgeShape (e i) j (remap e x))]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : i = f
    · simp [hi,edgeShape,mapped_bary,face_iff.mp hx]
    by_cases hj : j = f
    · simp [hj,edgeShape,mapped_bary,face_iff.mp hx]
    rw [hs.2 i j hi hj,edgeShape,edgeShape,mapped_bary,mapped_bary]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.remap_bary
#print axioms Kasumi.Simplex.mapped_bary
#print axioms Kasumi.Simplex.remap_inside
#print axioms Kasumi.Simplex.remap_face
#print axioms Kasumi.Simplex.bary_shift
#print axioms Kasumi.Simplex.remap_shift
#print axioms Kasumi.Simplex.conormal_shift
#print axioms Kasumi.Simplex.conormal_labels
#print axioms Kasumi.Simplex.nodal_twice
#print axioms Kasumi.Simplex.shared_values
