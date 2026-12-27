import SimplexFaceSense

/-! Integer versions of the ordered tangent columns and their vector
areas. The scale factors are s and s² for the respective area vectors
and s² and s³ for the inward tests. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix

def localInt (J : Corners I ℤ) (e : Labels I) (r : Side I) (i j : I) : ℤ :=
  ∑ k, J (e r) i k * integerLabels e k j

def rotated (J : Corners Plane ℤ) (r : Side Plane) : Plane → ℤ :=
  ![J r 1 0, -J r 0 0]

def products (J : Corners Space ℤ) (r : Side Space × Side Space) : Space → ℤ :=
  ![J r.1 1 0 * J r.2 2 1 - J r.1 2 0 * J r.2 1 1,
    J r.1 2 0 * J r.2 0 1 - J r.1 0 0 * J r.2 2 1,
    J r.1 0 0 * J r.2 1 1 - J r.1 1 0 * J r.2 0 1]

def side2 (J : Corners Plane ℤ) := ∑ i, J none i 1 * rotated J none i
def side3 (J : Corners Space ℤ) := ∑ i, J none i 2 * products J (none,none) i
def flipInt (z : ℤ) := if 0 < z then (-1 : ℤ) else 1

theorem local_int {F : Field I} {J : Corners I ℤ} {s : ℝ} (hJ : Scaled F J s)
    (e : Labels I) (r : Side I) (i j : I) :
    (localInt J e r i j : ℝ) = s * localJac F e (knot r) i j := by
  rw [localInt,localJac,remap_knot,mul_apply]
  unfold Scaled at hJ
  simp only [Int.cast_sum,Int.cast_mul,hJ,integerLabels,of_apply,gradInt_cast,
    cornerJac,labelMatrix,matrixJ,mul_assoc,mul_sum]

theorem inward_int {F : Field I} {J : Corners I ℤ} {s : ℝ} (hJ : Scaled F J s)
    (hF : ∀ i, Poly 2 (F i)) (e : Labels I) (j i : I) :
    (localInt J e none i j : ℝ) = s * inward F e j i := by
  rw [local_int hJ,inward_column hF,transpose_apply]

theorem side2_scaled {F : Field Plane} {J : Corners Plane ℤ} {s : ℝ} (hJ : Scaled F J s)
    (hF : ∀ i, Poly 2 (F i)) (e : Labels Plane) :
    (side2 (localInt J e) : ℝ) = s^2 * test2 F e := by
  rw [test2,inward_column hF]
  simp [side2,rotated,Fin.sum_univ_two,local_int hJ,area2]
  ring

theorem side3_scaled {F : Field Space} {J : Corners Space ℤ} {s : ℝ} (hJ : Scaled F J s)
    (hF : ∀ i, Poly 2 (F i)) (e : Labels Space) :
    (side3 (localInt J e) : ℝ) = s^3 * test3 F e := by
  rw [test3,inward_column hF]
  simp [side3,products,Fin.sum_univ_three,local_int hJ,area3]
  ring

theorem flip_scale {s x : ℝ} {z : ℤ} (hs : 0 < s) (he : (z : ℝ) = s * x) :
    (flipInt z : ℝ) = sense x := by
  have ht : 0 < z ↔ 0 < x := by
    rw [← Int.cast_pos (R := ℝ),he,mul_pos_iff_of_pos_left hs]
  simp [flipInt,sense,ht]

theorem side2_flip {F : Field Plane} {J : Corners Plane ℤ} {s : ℝ} (hs : 0 < s)
    (hJ : Scaled F J s) (hF : ∀ i, Poly 2 (F i)) (e : Labels Plane) :
    (flipInt (side2 (localInt J e)) : ℝ) = sense (test2 F e) :=
  flip_scale (pow_pos hs 2) (side2_scaled hJ hF e)

theorem side3_flip {F : Field Space} {J : Corners Space ℤ} {s : ℝ} (hs : 0 < s)
    (hJ : Scaled F J s) (hF : ∀ i, Poly 2 (F i)) (e : Labels Space) :
    (flipInt (side3 (localInt J e)) : ℝ) = sense (test3 F e) :=
  flip_scale (pow_pos hs 3) (side3_scaled hJ hF e)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.local_int
#print axioms Kasumi.Simplex.inward_int
#print axioms Kasumi.Simplex.side2_scaled
#print axioms Kasumi.Simplex.side3_scaled
#print axioms Kasumi.Simplex.flip_scale
#print axioms Kasumi.Simplex.side2_flip
#print axioms Kasumi.Simplex.side3_flip
