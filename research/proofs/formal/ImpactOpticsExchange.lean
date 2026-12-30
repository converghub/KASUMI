import ImpactOpticsBroad
import ImpactLensExactPath

/-! One mask may be replaced without another inversion. The first four responses are untouched. The final updated row is nonlocal in the observed coordinates. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)


variable {K : Type} [Field K]

def basis (i j : Fin 5) : K := if j = i then 1 else 0

def reimage (M : Matrix5 K) (a : Modes K) (j : Fin 5) : K :=
  basis 0 j+a.a*M 1 j+a.b*M 2 j+a.c*M 3 j

def fixup (M : Matrix5 K) (a : Modes K) (j : Fin 5) :=
  (basis 4 j-reimage M a j)/reimage M a 4

def changeRow (M : Matrix5 K) (a : Modes K) : Matrix5 K :=
  fun i j => M i j + M i 4*fixup M a j

def replaceLast (y : Fin 5 → K) (v : K) : Fin 5 → K :=
  fun i => if i = 4 then v else y i

def product (u y : Fin 5 → K) := ∑ j, u j*y j

variable (M : Matrix5 K) (a : Modes K) (y : Fin 5 → K)

theorem prediction : product (reimage M a) y =
    y 0 + a.a*product (M 1) y + a.b*product (M 2) y + a.c*product (M 3) y := by
  simp only [product,reimage,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  simp [basis]

theorem updated (i : Fin 5) :
    product (changeRow M a i) y = product (M i) y+M i 4*product (fixup M a) y := by
  simp only [product,changeRow,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]

theorem adjustment :
    product (fixup M a) y = (y 4-product (reimage M a) y)/reimage M a 4 := by
  simp only [product,fixup,div_mul_eq_mul_div,←Finset.sum_div,sub_mul,Finset.sum_sub_distrib]
  simp [basis]

theorem replace_formula (v : K) (u : Fin 5 → K) :
    product u (replaceLast y v) = product u y+u 4*(v-y 4) := by
  simp [product,replaceLast,Fin.sum_univ_five]
  ring

theorem exact_update (hd : reimage M a 4 ≠ 0) (i : Fin 5) :
    product (changeRow M a i) (replaceLast y (product (reimage M a) y)) = product (M i) y := by
  rw [updated,adjustment,replace_formula,replace_formula]
  simp only [replaceLast,ite_true]
  field_simp
  ring

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.prediction
#print axioms Kasumi.Impact.Port.Optics.updated
#print axioms Kasumi.Impact.Port.Optics.adjustment
#print axioms Kasumi.Impact.Port.Optics.replace_formula
#print axioms Kasumi.Impact.Port.Optics.exact_update
