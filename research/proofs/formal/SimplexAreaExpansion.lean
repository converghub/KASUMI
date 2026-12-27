import SimplexIntegerTangents
import SimplexFaceTable

/-! Multilinear expansion of the area vectors into tangent samples.
The coefficients are indexed by one vertex in 2D and an ordered pair
of vertices in 3D. A term using the omitted vertex is integrated as zero. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix

def facePowers2 (e : Labels Plane) (r : Side Plane) := raiseExp 0 (e r)
def facePowers3 (e : Labels Space) (r : Side Space × Side Space) :=
  raiseExp (raiseExp 0 (e r.1)) (e r.2)

def mixedArea (P Q : Matrix Space Space ℝ) (w : Pt Space) :=
  w 0 * (P 1 0 * Q 2 1 - P 2 0 * Q 1 1) +
  w 1 * (P 2 0 * Q 0 1 - P 0 0 * Q 2 1) +
  w 2 * (P 0 0 * Q 1 1 - P 1 0 * Q 0 1)

theorem face_powers2 (e : Labels Plane) (r : Side Plane) (x : Pt Plane) :
    baryMon (facePowers2 e r) (remap e x) = bary r x := by
  simp [facePowers2,bary_raised,bary_zero,mapped_bary]

theorem face_powers3 (e : Labels Space) (r : Side Space × Side Space) (x : Pt Space) :
    baryMon (facePowers3 e r) (remap e x) = bary r.1 x * bary r.2 x := by
  simp [facePowers3,bary_raised,bary_zero,mapped_bary]

theorem face_total2 (e : Labels Plane) (r : Side Plane) :
    total (facePowers2 e r) ≤ Fintype.card Plane - 1 := by
  simp [facePowers2,raiseExp_total,show total (0 : BPower Plane) = 0 by simp [total]]

theorem face_total3 (e : Labels Space) (r : Side Space × Side Space) :
    total (facePowers3 e r) ≤ Fintype.card Space - 1 := by
  simp [facePowers3,raiseExp_total,show total (0 : BPower Space) = 0 by simp [total]]

theorem area_terms2 {F : Field Plane} (hF : ∀ i, Poly 2 (F i)) (e : Labels Plane)
    (x w : Pt Plane) :
    area2 (localJac F e x) w =
      ∑ r, baryMon (facePowers2 e r) (remap e x) * area2 (localJac F e (knot r)) w := by
  rw [area2,local_affine hF e x,local_affine hF e x]
  simp only [mul_sum,← sum_sub_distrib,face_powers2]
  exact sum_congr rfl fun r _ => by rw [area2]; ring

theorem area_terms3 {F : Field Space} (hF : ∀ i, Poly 2 (F i)) (e : Labels Space)
    (x w : Pt Space) :
    area3 (localJac F e x) w =
      ∑ r : Side Space × Side Space, baryMon (facePowers3 e r) (remap e x) *
        mixedArea (localJac F e (knot r.1)) (localJac F e (knot r.2)) w := by
  rw [Fintype.sum_prod_type]
  simp only [area3,local_affine hF e x,face_powers3,sum_mul,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => ?_
  rw [mixedArea]
  ring

theorem rotated_component {F : Field Plane} {J : Corners Plane ℤ} {s t : ℝ}
    (hJ : Scaled F J s) (e : Labels Plane) (r : Side Plane) {v w : Pt Plane}
    (hw : ∀ i, w i = t * v i) :
    ∑ i, (rotated (localInt J e) r i : ℝ) * w i =
      s * t * area2 (localJac F e (knot r)) v := by
  simp [rotated,local_int hJ,Fin.sum_univ_two,area2,hw]
  ring

theorem products_component {F : Field Space} {J : Corners Space ℤ} {s t : ℝ}
    (hJ : Scaled F J s) (e : Labels Space) (r : Side Space × Side Space) {v w : Pt Space}
    (hw : ∀ i, w i = t * v i) :
    ∑ i, (products (localInt J e) r i : ℝ) * w i =
      s^2 * t * mixedArea (localJac F e (knot r.1)) (localJac F e (knot r.2)) v := by
  simp [products,local_int hJ,Fin.sum_univ_three,mixedArea,hw]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.face_powers2
#print axioms Kasumi.Simplex.face_powers3
#print axioms Kasumi.Simplex.face_total2
#print axioms Kasumi.Simplex.face_total3
#print axioms Kasumi.Simplex.area_terms2
#print axioms Kasumi.Simplex.area_terms3
#print axioms Kasumi.Simplex.rotated_component
#print axioms Kasumi.Simplex.products_component
