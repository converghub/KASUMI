import ImpactHullSensor

/-! Each observation and each target is exactly a linear functional in the same five transformed coordinates. -/
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

variable {x z : Heat} {T : ℝ} {n p : ℕ}


theorem linear_scan (T : ℝ) (x : Heat) (i : Fin 5) :
    pair (row (.scan i) (factor T (.scan i))) (encode x) = value T x (.scan i) := by
  fin_cases i <;>
    simp [pair,Fin.sum_univ_five,row,factor,base,scanRow,window,encode,value,LensExact.simulate,
      LensExact.broad_geometry,LensExact.embed] <;> ring

theorem linear_slot (T : ℝ) (x : Heat) (d : Grid) (i : Fin 8) :
    pair (row (.slot d i) (factor T (.slot d i))) (encode x) = value T x (.slot d i) := by
  fin_cases i <;>
    simp [pair,Fin.sum_univ_five,row,factor,base,ledger,spatial,temporal,encode,value,lift,
      space,time,Port.face,Port.weight] <;> ring

theorem linear_delta (T : ℝ) (x : Heat) (d : Grid) :
    pair (row (.delta d) (factor T (.delta d))) (encode x) = value T x (.delta d) := by
  simp [pair,Fin.sum_univ_five,row,factor,base,spatial,temporal,encode,value,total,
    threshold,Port.face,Port.weight]
  ring

theorem linear (T : ℝ) (x : Heat) (a : Atom) :
    pair (row a (factor T a)) (encode x) = value T x a := by
  cases a with
  | scan i => exact linear_scan T x i
  | slot d i => exact linear_slot T x d i
  | delta d => exact linear_delta T x d

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.linear_scan
#print axioms Kasumi.Impact.Port.Hull.linear_slot
#print axioms Kasumi.Impact.Port.Hull.linear_delta
#print axioms Kasumi.Impact.Port.Hull.linear
