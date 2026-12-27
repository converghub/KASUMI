import ConditionUnbounded
import ConditionTwin

/-! A two-tile experiment with distinct rational origins, one quadratic observable per origin and the very same error radius as the unbounded sixth-order family. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}
variable {Z : List Device}

def lowerPair : Device := ⟨2,5,0,8-commonError,commonError⟩
def upperPair : Device := ⟨2,5+3/32,0,8+2*(3/32)^2+commonError,commonError⟩
def fixedPair := [lowerPair,upperPair]

theorem common_value : commonError=94061547675/34359738368 := by
  norm_num [commonError,breadth,farC,lowC,highC,vertex]

theorem common_size : 2<(commonError:ℝ) ∧ (commonError:ℝ)<3 := by
  rw [common_value];norm_num

theorem lower_band (d : ℝ) :
    pairMeasure d lowerPair ↔ d^2∈Set.Icc (4-commonError:ℝ) 4 := by
  rw [pairMeasure,lowerPair]
  dsimp only
  rw [abs_le,Set.mem_Icc]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem upper_band (d : ℝ) :
    pairMeasure d upperPair ↔ d^2∈Set.Icc (4:ℝ) (4+commonError) := by
  rw [pairMeasure,upperPair]
  dsimp only
  rw [abs_le,Set.mem_Icc]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem lower_pair_limits :
    LimitsOf (plain pairData) [lowerPair] 60 (60+commonError) := by
  obtain ⟨hl,hu⟩ := common_size
  convert pair_limits (P:=[lowerPair]) (l:=4-(commonError:ℝ)) (u:=4)
    (by linarith only [hu]) (by linarith only [hl]) (by norm_num) ?_ using 1 <;>
    try ring
  intro d _
  simp [lower_band]

theorem upper_pair_limits :
    LimitsOf (plain pairData) [upperPair] (60-commonError) 60 := by
  obtain ⟨hl,hu⟩ := common_size
  convert pair_limits (P:=[upperPair]) (l:=4) (u:=4+(commonError:ℝ))
    (by norm_num) (by linarith only [hl]) (by linarith only [hu]) ?_ using 1 <;>
    try ring
  intro d _
  simp [upper_band]

theorem fixed_pair_limits : LimitsOf (plain pairData) fixedPair 60 60 := by
  obtain ⟨hl,_⟩ := common_size
  rw [show (60:ℝ)=64-4 by norm_num]
  refine pair_limits (by norm_num) (by norm_num) (by norm_num) ?_
  intro d _
  simp only [fixedPair,List.forall_mem_cons,lower_band,upper_band,Set.mem_Icc,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · exact fun h => ⟨h.2.1,h.1.2⟩
  exact fun h => ⟨⟨by linarith only [hl,h.1],h.2⟩,h.1,by linarith only [hl,h.2]⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.common_value
#print axioms Kasumi.Condition.common_size
#print axioms Kasumi.Condition.lower_band
#print axioms Kasumi.Condition.upper_band
#print axioms Kasumi.Condition.lower_pair_limits
#print axioms Kasumi.Condition.upper_pair_limits
#print axioms Kasumi.Condition.fixed_pair_limits
