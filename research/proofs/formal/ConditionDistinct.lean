import ConditionUniformIndex

/-! Every member is a distinct valid device reading. -/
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

theorem different_shift (m i : ℕ) (hi : i<m+2) :
    (guardAt m i).origin≠gate.origin ∧ (guardAt m i).origin≠middle.origin := by
  change 5+drift (totalIndex m) (m+i)≠5+3/32 ∧ 5+drift (totalIndex m) (m+i)≠5+0
  have ht := drift_pos (totalIndex m) (m+i)
  have hh := drift_bound (index_valid hi)
  constructor <;> linarith only [ht,hh]

theorem guard_injective (m : ℕ) : Function.Injective (guardAt m) := by
  intro i j he
  have hh := congrArg Device.origin he
  change 5+drift (totalIndex m) (m+i)=5+drift (totalIndex m) (m+j) at hh
  exact Nat.add_left_cancel ((drift_strict _).injective (add_left_cancel hh))

theorem strip_distinct (m : ℕ) : (strip m).Nodup := by
  rw [strip,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,List.nodup_range.map (guard_injective m)⟩
  · intro h
    rcases List.mem_cons.mp h with he|he
    · have hh := congrArg Device.origin he
      change (5:ℚ)+3/32=5+0 at hh
      norm_num at hh
    obtain ⟨i,hi,hh⟩ := List.mem_map.mp he
    exact (different_shift m i (List.mem_range.mp hi)).1 (congrArg Device.origin hh)
  intro h
  obtain ⟨i,hi,hh⟩ := List.mem_map.mp h
  exact (different_shift m i (List.mem_range.mp hi)).2 (congrArg Device.origin hh)

theorem strip_time (m : ℕ) : admissibleTime tripleData (strip m)=true := by
  rw [admissibleTime,decide_eq_true_eq]
  intro f hf
  obtain ⟨_,_,ht,he⟩ := guard_uniform hf
  rw [ht,he]
  exact ⟨le_rfl,by norm_num [T,tripleData],uniform_width.le⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.different_shift
#print axioms Kasumi.Condition.guard_injective
#print axioms Kasumi.Condition.strip_distinct
#print axioms Kasumi.Condition.strip_time
