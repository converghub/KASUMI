import ConditionGate
import ConditionUniformIndex

/-! The last half of the array suffices to exclude the complete nonnegative component. The opposite side stays clear of every guard. -/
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

theorem inactive_guards (hi : i<m+2) (hc : c∈Set.Icc (-2*(lowC:ℝ)) 0) :
    Inside (summit (totalIndex m) (m+i)) (exclusion (totalIndex m)) c := by
  obtain ⟨hl,hu⟩ := center_bound hi
  obtain ⟨hs,h₂,_,ht,_⟩ := constants
  have hh := narrow_bound m
  have hv := hc.1
  have h₁ := hc.2
  apply easy_slot
  · rw [abs_of_nonpos (by linarith only [h₁,hl,hs] : c-(summit (totalIndex m) (m+i):ℝ)≤0)]
    linarith only [hl,hh,h₁]
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hv,h₁,hs,h₂,ht]

theorem complete_end (h : Fixed D g y₀ α A)
    (hc : deviation A∈Set.Icc (lowC:ℝ) highC)
    (hg : ∀ i<m+2, Match A (guardAt m i)) : False := by
  obtain ⟨hs,_,_,ht,_⟩ := constants
  have hl := hc.1
  have hu := hc.2
  have hv : deviation A∈Set.Icc (0:ℝ) (summit (totalIndex m) (totalIndex m)) := by
    rw [high_index]
    exact ⟨hs.le.trans hl,hu⟩
  have he : ∀ j≤totalIndex m, outside (totalIndex m) j (deviation A) := by
    intro j hj
    obtain ⟨ha,hb⟩ := room hj
    have h₀ := (base_room (totalIndex m)).1
    refine ⟨?_,?_⟩
    · by_cases h : m≤j
      · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
        exact ((guard_match D g y₀ α ‹Fixed D g y₀ α A› m i).mp
          (hg i (by unfold totalIndex at hj; omega))).1
      have hh : (summit (totalIndex m) j:ℝ)+exclusion (totalIndex m)≤summit (totalIndex m) m :=
        by exact_mod_cast separated (lt_of_not_ge h) (totalIndex m)
      rw [low_index] at hh
      exact (show (exclusion (totalIndex m):ℝ)≤deviation A-summit (totalIndex m) j from
        by linarith only [hh,hl]).trans (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith only [ha,hb,h₀,hl,hu,ht,hs]
  have hh := all_excluded.mp ⟨hv,he⟩
  exact not_lt.mpr (hl.trans_eq hh) hs

end Kasumi.Condition
#print axioms Kasumi.Condition.inactive_guards
#print axioms Kasumi.Condition.complete_end
