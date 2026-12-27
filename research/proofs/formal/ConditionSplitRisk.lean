import ConditionSplit
import ConditionAnyOrigin

/-! Even when exactly two separated products remain, both the price and its equality case are sharp for all six components. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem split_extremes : Extremes (plain tripleData) (tests (plain tripleData) [sixth]) 486 490 := by
  refine ⟨⟨(split_fiber _).mpr (Or.inl rfl),?_⟩,⟨(split_fiber _).mpr (Or.inr rfl),?_⟩⟩
  · intro x hx
    rcases (split_fiber x).mp hx with rfl|rfl <;> norm_num
  intro x hx
  rcases (split_fiber x).mp hx with rfl|rfl <;> norm_num

theorem triple_value (x : ℝ) :
    valueAt (plain tripleData) pairRange tripleData.t x=108/x := by
  norm_num [valueAt,heat,intercept,numerator,computed,row,table,Buried.update,convolution,shiftPowers,
    translate,decode,realRow,plain,tripleData,lag,pair_window,Finset.sum_range_succ]

theorem split_price (K : ℝ) :
    Attain D g y₀ α L hL
      (MeasuredPrefix (a:=pairRange) D g y₀ α tripleData [sixth]) [tripleData.t] K ↔
    2/2205≤K := by
  have w : BuriedFV.Schedule pairRange [tripleData.t] := by
    constructor <;> norm_num [tripleData,pair_window]
  have ht := nonlinear_optimal D g y₀ α L hL (plain_basis triple_basis) split_extremes w K
  have hs : ([↑tripleData.t]:List ℝ).sum=tripleData.t := by simp
  rw [hs,risk,triple_value,triple_value] at ht
  have hm : Conforms (a:=pairRange) D g y₀ α (plain tripleData) (tests (plain tripleData) [sixth])=
      MeasuredPrefix (a:=pairRange) D g y₀ α tripleData [sixth] :=
    funext fun _ => propext ((calibrated D g y₀ α (plain_basis triple_basis)).symm.trans
      (unrestricted D g y₀ α triple_basis))
  rw [hm] at ht
  norm_num at ht
  exact ht

end Kasumi.Condition
#print axioms Kasumi.Condition.split_extremes
#print axioms Kasumi.Condition.triple_value
#print axioms Kasumi.Condition.split_price
