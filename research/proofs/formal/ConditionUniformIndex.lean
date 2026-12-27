import ConditionUniform

/-! Index the last half of the sixth-order array. Its first and last centers remain fixed as the number of sensors grows. -/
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

theorem strip_iff : f∈strip m ↔
    f=gate ∨ f=middle ∨ ∃ i<m+2, guardAt m i=f := by
  simp only [strip,List.mem_cons,List.mem_map,List.mem_range]

theorem index_valid (hi : i<m+2) : m+i≤totalIndex m := by
  unfold totalIndex; omega

theorem base_index (m : ℕ) : m≤totalIndex m := by unfold totalIndex; omega

theorem low_index (m : ℕ) : summit (totalIndex m) m=lowC := by
  have hh : drift (totalIndex m) m=1/64 := by
    unfold drift pitch totalIndex
    push_cast
    field_simp
    ring
  rw [summit,hh]
  rfl

theorem high_index (m : ℕ) : summit (totalIndex m) (totalIndex m)=highC := by
  rw [summit,drift_last]
  rfl

theorem narrow_bound (m : ℕ) : (exclusion (totalIndex m):ℝ)≤lowC := by
  rw [←first_summit,←low_index m]
  exact_mod_cast (summit_strict (totalIndex m)).monotone (Nat.zero_le m)

theorem center_bound (hi : i<m+2) :
    (summit (totalIndex m) (m+i):ℝ) ∈ Set.Icc (lowC:ℝ) highC := by
  rw [←low_index m,←high_index m]
  constructor
  · exact_mod_cast (summit_strict _).monotone (Nat.le_add_right ..)
  exact_mod_cast (summit_strict _).monotone (index_valid hi)

theorem guard_match (h : Fixed D g y₀ α A) (m i : ℕ) :
    Match A (guardAt m i) ↔
      Inside (summit (totalIndex m) (m+i)) (exclusion (totalIndex m)) (deviation A) :=
  slot_match D g y₀ α h (by exact_mod_cast (exclusion_pos (totalIndex m)).le) _

theorem slot_uniform (h : 0≤r) (hu : r≤3/32) (δ : ℚ) :
    (slot r δ).degree=6 ∧ (slot r δ).origin∈Set.Icc (5:ℚ) (5+3/32:ℚ) ∧
      (slot r δ).time=0 ∧ (slot r δ).error=commonError := by
  refine ⟨rfl,?_,rfl,rfl⟩
  change 5≤5+r ∧ 5+r≤5+3/32
  constructor <;> linarith only [h,hu]

theorem guard_uniform (hf : f∈strip m) :
    f.degree=6 ∧ f.origin∈Set.Icc (5:ℚ) (5+3/32:ℚ) ∧ f.time=0 ∧ f.error=commonError := by
  rcases strip_iff.mp hf with rfl|rfl|⟨i,hi,rfl⟩
  · exact slot_uniform (r:=3/32) (by norm_num) le_rfl _
  · exact slot_uniform (r:=0) le_rfl (by norm_num) _
  have hu : drift (totalIndex m) (m+i)≤3/32 := (drift_bound (index_valid hi)).trans (by norm_num)
  exact slot_uniform (drift_pos _ _).le hu _

theorem strip_length (m : ℕ) : (strip m).length=m+4 := by simp [strip]

end Kasumi.Condition
#print axioms Kasumi.Condition.strip_iff
#print axioms Kasumi.Condition.index_valid
#print axioms Kasumi.Condition.base_index
#print axioms Kasumi.Condition.low_index
#print axioms Kasumi.Condition.high_index
#print axioms Kasumi.Condition.narrow_bound
#print axioms Kasumi.Condition.center_bound
#print axioms Kasumi.Condition.guard_match
#print axioms Kasumi.Condition.slot_uniform
#print axioms Kasumi.Condition.guard_uniform
#print axioms Kasumi.Condition.strip_length
