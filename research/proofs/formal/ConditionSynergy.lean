import ConditionPairRange

/-! Two inexact higher moments at different times can determine all six terms exactly. The sharp price of each separately is strictly positive. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def duoQuadratic : Device := ⟨2,0,0,51,1⟩
def duoCubic : Device := ⟨3,0,1/112,400,120⟩

theorem valid_duo : Okay pairRange [duoQuadratic,duoCubic] := by
  rw [Okay,pair_window]
  norm_num [pairRange,duoQuadratic,duoCubic,Set.mem_Icc]

theorem duo2 (d : ℝ) : pairMeasure d duoQuadratic ↔ d^2≤1 := by
  norm_num only [pairMeasure,duoQuadratic,Rat.cast_zero,sub_zero,abs_le]
  constructor
  · intro h; nlinarith only [h.2]
  intro h; constructor <;> nlinarith

theorem duo3 (d : ℝ) : pairMeasure d duoCubic ↔ d^2∈Set.Icc 1 9 := by
  norm_num only [pairMeasure,duoCubic,Rat.cast_zero,sub_zero,Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

theorem q_limits : LimitsOf (plain pairData) [duoQuadratic] 63 64 := by
  convert pair_limits (P:=[duoQuadratic]) (l:=0) (u:=1)
    (by norm_num) (by norm_num) (by norm_num) ?_ using 1 <;> try norm_num
  intro d _
  simp [duo2,sq_nonneg]

theorem c_limits : LimitsOf (plain pairData) [duoCubic] 55 63 := by
  convert pair_limits (P:=[duoCubic]) (l:=1) (u:=9)
    (by norm_num) (by norm_num) (by norm_num) ?_ using 1 <;> try norm_num
  intro d _
  simp [duo3]

theorem qc_limits : LimitsOf (plain pairData) [duoQuadratic,duoCubic] 63 63 := by
  rw [show (63:ℝ) = 64-1 by norm_num]
  refine pair_limits (by norm_num) (by norm_num) (by norm_num) ?_
  intro d _
  rw [List.forall_mem_cons,List.forall_mem_cons,duo2,duo3]
  constructor
  · intro h; exact ⟨h.2.1.1,h.1⟩
  intro h
  exact ⟨h.2,⟨h.1,h.2.trans (by norm_num)⟩,by simp⟩

theorem duo_schedule : BuriedFV.Schedule pairRange [pairData.t] := by
  constructor <;> norm_num [pairData,pair_window]

def DuoTarget (P : List Device) (K : ℝ) :=
  Attain D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α pairData P) [pairData.t] K

theorem duo_target (he : LimitsOf (plain pairData) P l u) (K : ℝ) :
    DuoTarget D g y₀ α L hL P K ↔ ((64/7)/l-(64/7)/u)/2≤K := by
  have ht := optimal D g y₀ α L hL (plain_basis pair_basis) he duo_schedule K
  have hs : ([↑pairData.t]:List ℝ).sum=pairData.t := by simp
  rw [hs,pair_risk] at ht
  have hm : Measured (a:=pairRange) D g y₀ α (plain pairData) P=
      MeasuredPrefix (a:=pairRange) D g y₀ α pairData P :=
    funext fun _ => propext (unrestricted D g y₀ α pair_basis)
  rw [DuoTarget,←hm]
  exact ht

theorem synergy (K : ℝ) :
    (DuoTarget D g y₀ α L hL [duoQuadratic] K ↔ 1/882≤K) ∧
    (DuoTarget D g y₀ α L hL [duoCubic] K ↔ 256/24255≤K) ∧
    (DuoTarget D g y₀ α L hL [duoQuadratic,duoCubic] K ↔ 0≤K) := by
  rw [duo_target D g y₀ α L hL q_limits,duo_target D g y₀ α L hL c_limits,
    duo_target D g y₀ α L hL qc_limits]
  norm_num

end Kasumi.Condition
#print axioms Kasumi.Condition.valid_duo
#print axioms Kasumi.Condition.duo2
#print axioms Kasumi.Condition.duo3
#print axioms Kasumi.Condition.q_limits
#print axioms Kasumi.Condition.c_limits
#print axioms Kasumi.Condition.qc_limits
#print axioms Kasumi.Condition.duo_schedule
#print axioms Kasumi.Condition.duo_target
#print axioms Kasumi.Condition.synergy
