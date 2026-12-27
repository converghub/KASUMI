import ConditionSynergy
import Mathlib.Data.Real.Irrational

/-! A single exact fourth moment with rational input fixes an irrational shock heat. Exact real attainability and rational output at zero excess cannot be conflated. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def duoFourth : Device := ⟨4,0,0,1664,0⟩
noncomputable def radial := 54*Real.sqrt 2-75

theorem radial_equation : radial^2+150*radial=207 := by
  unfold radial
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem radial_range : radial∈Set.Icc (0:ℝ) 9 := by
  unfold radial
  have hh := Real.sqrt_nonneg 2
  have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  constructor <;> nlinarith

theorem fourth_reading (d : ℝ) : pairMeasure d duoFourth ↔ d^2∈Set.Icc radial radial := by
  have hp : 0<d^2+radial+150 :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg d) radial_range.1) (by norm_num)
  have hh : (5-d)^4+(5+d)^4-1664=2*((d^2-radial)*(d^2+radial+150)) := by
    linear_combination 2*radial_equation
  norm_num only [pairMeasure,duoFourth,Rat.cast_zero,sub_zero,abs_nonpos_iff]
  rw [hh,mul_eq_zero,or_iff_right (by norm_num),mul_eq_zero,or_iff_left hp.ne',
    sub_eq_zero,Set.Icc_self,Set.mem_singleton_iff]

theorem surd_limits :
    LimitsOf (plain pairData) [duoFourth] (64-radial) (64-radial) := by
  refine pair_limits radial_range.1 le_rfl radial_range.2 ?_
  intro d _
  rw [List.forall_mem_cons,fourth_reading]
  simp

theorem surd_product : Irrational (64-radial) := by
  have hv : Irrational ((139:ℚ)-(↑(54:ℚ):ℝ)*Real.sqrt 2) :=
    (irrational_ratCast_sub_iff ..).mpr
      ((irrational_ratCast_mul_iff ..).mpr ⟨by norm_num,irrational_sqrt_two⟩)
  convert hv using 1
  unfold radial
  push_cast
  ring

theorem surd_heat : Irrational ((64/7)/(64-radial)) := by
  have hh : Irrational (↑(64/7:ℚ)/(64-radial)) :=
    (irrational_ratCast_div_iff ..).mpr ⟨by norm_num,surd_product⟩
  simpa using hh

theorem rational_obstruction :
    DuoTarget D g y₀ α L hL [duoFourth] 0 ∧
    ∀ q : ℚ, ∃ A : Train pairRange, MeasuredPrefix D g y₀ α pairData [duoFourth] A ∧
      readShock D g y₀ α L hL A pairData.t≠q := by
  refine ⟨(duo_target D g y₀ α L hL surd_limits 0).mpr (by simp),?_⟩
  have ht : (pairData.t:ℝ)∈Set.Icc 0 (window pairRange) := by
    norm_num [pairData,pair_window]
  obtain ⟨A,hA,hq⟩ := (heat_range D g y₀ α L hL (plain_basis pair_basis)
    surd_limits ht _).mpr (Set.left_mem_Icc.mpr le_rfl)
  rw [pair_value] at hq
  intro q
  exact ⟨A,(unrestricted _ _ _ _ pair_basis).mp hA,
    fun h => surd_heat ⟨q,h.symm.trans hq.symm⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.radial_equation
#print axioms Kasumi.Condition.radial_range
#print axioms Kasumi.Condition.fourth_reading
#print axioms Kasumi.Condition.surd_limits
#print axioms Kasumi.Condition.surd_product
#print axioms Kasumi.Condition.surd_heat
#print axioms Kasumi.Condition.rational_obstruction
