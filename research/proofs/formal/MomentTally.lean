import MomentTaylor

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral
def densitySum (xs : List ℝ) (D : Jet) (k : ℕ) (s : ℝ) :=
  D (k+1) s*testSum xs (hinge s k)

variable (h : Smooth a (k+2) D)
include h

theorem sum_int (xs : List ℝ) :
    IntervalIntegrable (densitySum xs D k) MeasureTheory.volume a.lo a.hi :=
  ((h.cont _ (by omega)).mul (sum_cont xs k).continuousOn).intervalIntegrable_of_Icc a.valid

theorem sum_formula (hk : 0<k) (xs : List ℝ) (hv : ∀ p∈xs, Admits a p) :
    testSum xs (D 0)=testSum xs (fun p => taylor D p k a.hi)+
      ((k:ℝ)+1)*(∫ s in a.lo..a.hi, densitySum xs D k s) := by
  induction xs with
  | nil => simp [densitySum,testSum]
  | cons p xs ih =>
    have he : densitySum (p::xs) D k = fun s => term D k p s+densitySum xs D k s := by
      funext s
      simp only [densitySum,term,testSum,List.map_cons,List.sum_cons,mul_add]
    rw [he,integral_add ((term_cont h p).intervalIntegrable_of_Icc a.valid) (sum_int h xs)]
    change D 0 p + testSum xs (D 0)=taylor D p k a.hi + testSum xs _ + _
    rw [formula h (hv p List.mem_cons_self) hk,ih (fun _ hp => hv _ (List.mem_cons_of_mem _ hp))]
    ring

theorem subtract_formula (hk : 0<k) (S T : Train a) :
    diff D S T=
      (testSum S.points (fun p => taylor D p k a.hi)-
       testSum T.points (fun p => taylor D p k a.hi))+
      ((k:ℝ)+1)*(∫ s in a.lo..a.hi, D (k+1) s*truncated S T k s) := by
  rw [diff,sum_formula h hk S.points S.valid,sum_formula h hk T.points T.valid]
  simp only [truncated,mul_sub]
  erw [integral_sub (sum_int h S.points) (sum_int h T.points)]
  unfold densitySum
  ring

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.sum_int
#print axioms Kasumi.Buried.Moment.sum_formula
#print axioms Kasumi.Buried.Moment.subtract_formula
