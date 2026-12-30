import ImpactOpticsExchange

/-! The replacement uses the inner mask of a second device. All coefficients are rational functions of the two geometries. The pivot is independent of the available width. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)


variable {K : Type} [Field K]
variable (u a : Modes K) (p : K)

def pivot := reimage (decodeRows u 0) a 4

def adjusted := changeRow (decodeRows u p) a

def measureFive (x : Fin 5 → K) :=
  replaceLast (simulate u p x) (simulate a p x 2)

theorem other (i : Fin 5) (hi : i ≠ 0) (j : Fin 5) :
    decodeRows u p i j = decodeRows u 0 i j := by
  fin_cases i <;> first | rfl | contradiction

theorem same_column (j : Fin 5) :
    reimage (decodeRows u p) a j = reimage (decodeRows u 0) a j := by
  rfl

theorem same_pivot : reimage (decodeRows u p) a 4 = pivot u a := rfl

theorem response_last (hp : p ≠ 0) (hu : determinant u ≠ 0) (x : Fin 5 → K) :
    product (reimage (decodeRows u p) a) (simulate u p x) = simulate a p x 2 := by
  have hout (i : Fin 5) :
      product (decodeRows u p i) (simulate u p x) = x i*p := by
    apply (div_eq_iff hp).mp
    exact congrFun (invert hp hu x) i
  rw [prediction,hout,hout,hout]
  simp [simulate]
  ring

theorem correction (hp : p ≠ 0) (hu : determinant u ≠ 0) (ha : pivot u a ≠ 0)
    (x : Fin 5 → K) (i : Fin 5) :
    product (adjusted u a p i) (measureFive u a p x) / p = x i := by
  rw [measureFive,←response_last u a p hp hu,adjusted,exact_update (decodeRows u p) a _ ha]
  exact congrFun (invert hp hu x) i

theorem restored (s w : Modes ℝ) {v : ℝ} (hp : 0 < v) (hu : determinant s ≠ 0)
    (ha : pivot s w ≠ 0) (x : Heat) :
    recoverHeat (adjusted s w v) v (measureFive s w v x) = x := by
  funext i
  exact correction s w v hp.ne' hu ha x i

theorem shock_adjusted : adjusted u a p 0 = shockRow p := by
  funext j
  change shockRow p j+0*_ = _
  rw [zero_mul,add_zero]

theorem same_row (i : Fin 5) (hi : i ≠ 0) :
    adjusted u a p i = adjusted u a 0 i := by
  funext j
  rw [adjusted,adjusted,changeRow,changeRow,other u p i hi,other u p i hi]
  rfl

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.other
#print axioms Kasumi.Impact.Port.Optics.same_column
#print axioms Kasumi.Impact.Port.Optics.same_pivot
#print axioms Kasumi.Impact.Port.Optics.response_last
#print axioms Kasumi.Impact.Port.Optics.correction
#print axioms Kasumi.Impact.Port.Optics.restored
#print axioms Kasumi.Impact.Port.Optics.shock_adjusted
#print axioms Kasumi.Impact.Port.Optics.same_row
