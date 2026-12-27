import ConditionTwo
import ConditionAnyOrigin

/-! Two strictly noisy measurements of the same quadratic observable can both be necessary, even with guaranteed consistent data. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
def companion : Device := ⟨2,0,1/112,60,8⟩
def twins := [duoQuadratic,companion]

theorem companion_band (d : ℝ) : pairMeasure d companion ↔ d^2∈Set.Icc 1 9 := by
  norm_num only [pairMeasure,companion,Rat.cast_zero,sub_zero,Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

theorem companion_limits : LimitsOf (plain pairData) [companion] 55 63 := by
  convert pair_limits (P:=[companion]) (l:=1) (u:=9)
    (by norm_num) (by norm_num) (by norm_num) ?_ using 1 <;> try norm_num
  intro d _
  simp [companion_band]

theorem twin_limits : LimitsOf (plain pairData) twins 63 63 := by
  rw [show (63:ℝ) = 64-1 by norm_num]
  refine pair_limits (by norm_num) (by norm_num) (by norm_num) ?_
  intro d _
  rw [twins,List.forall_mem_cons,List.forall_mem_cons,duo2,companion_band]
  constructor
  · intro h; exact ⟨h.2.1.1,h.1⟩
  intro h
  exact ⟨h.2,⟨h.1,h.2.trans (by norm_num)⟩,by simp⟩

theorem twins_exist : ∃ A : Train pairRange, MeasuredPrefix D g y₀ α pairData twins A := by
  have he : LegalProduct (plain pairData) twins 63 := (twin_limits.2 63).mpr ⟨le_rfl,le_rfl⟩
  obtain ⟨A,hA,_⟩ := (legal_iff D g y₀ α (plain_basis pair_basis) _ _).mp he
  exact ⟨A,(unrestricted D g y₀ α pair_basis).mp hA⟩

theorem twins_check : admissibleTime pairData twins=true ∧
    ∀ f∈twins, f.degree=2 ∧ 0<f.error := by
  constructor
  · rw [admissibleTime,decide_eq_true_eq]
    norm_num [twins,duoQuadratic,companion,T,pairData]
  norm_num [twins,duoQuadratic,companion]

theorem twins_cost (K : ℝ) :
    (DuoTarget D g y₀ α L hL twins K ↔ 0≤K) ∧
    (DuoTarget D g y₀ α L hL [duoQuadratic] K ↔ 1/882≤K) ∧
    (DuoTarget D g y₀ α L hL [companion] K ↔ 256/24255≤K) := by
  rw [duo_target D g y₀ α L hL twin_limits,duo_target D g y₀ α L hL q_limits,
    duo_target D g y₀ α L hL companion_limits]
  norm_num

end Kasumi.Condition
#print axioms Kasumi.Condition.companion_band
#print axioms Kasumi.Condition.companion_limits
#print axioms Kasumi.Condition.twin_limits
#print axioms Kasumi.Condition.twins_exist
#print axioms Kasumi.Condition.twins_check
#print axioms Kasumi.Condition.twins_cost
