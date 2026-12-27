import ConditionArrangement

/-! The open excluded intervals cover every positive deviation allowed by the cap. Each center lies in no other excluded interval, so deleting that constraint restores its center. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}

def outside (m i : ℕ) (x : ℝ) :=
  |x-summit m i|∈Set.Icc (exclusion m:ℝ) 1

theorem room (hi : i≤m) : (exclusion m:ℝ)≤summit m i ∧ (summit m i:ℝ)<1/2 := by
  have hs := (first_summit m).symm.trans_le ((summit_strict m).monotone (Nat.zero_le i))
  exact ⟨by exact_mod_cast hs,by simpa using (show (summit m i:ℝ)<((1/2:ℚ):ℝ) by exact_mod_cast summit_bound hi)⟩

theorem base_room (m : ℕ) : (0:ℝ)<exclusion m ∧ (exclusion m:ℝ)<1/2 :=
  ⟨by exact_mod_cast exclusion_pos m,by simpa using (show (exclusion m:ℝ)<((1/2:ℚ):ℝ) by exact_mod_cast exclusion_bound m)⟩

theorem near_zero (hi : i≤m) (hx : -(exclusion m:ℝ)≤x) (hu : x≤0) : outside m i x := by
  obtain ⟨hl,hb⟩ := room hi
  obtain ⟨hp,hs⟩ := base_room m
  rw [outside,abs_of_nonpos (by linarith only [hl,hp,hu] : x-(summit m i:ℝ)≤0),Set.mem_Icc]
  constructor <;> linarith only [hl,hb,hx,hu,hs]

theorem misses_self (m i : ℕ) : ¬outside m i (summit m i) := by
  rw [outside,sub_self,abs_zero,Set.mem_Icc]
  exact fun h => (base_room m).1.not_le h.1

theorem misses_others (hi : i≤m) (hj : j≤m) (hne : i≠j) :
    outside m j (summit m i) := by
  obtain ⟨hli,hui⟩ := room hi
  obtain ⟨hlj,huj⟩ := room hj
  obtain ⟨hp,_⟩ := base_room m
  constructor
  · rcases lt_or_gt_of_ne hne with h|h
    · have hs : (summit m i:ℝ)+exclusion m≤summit m j := by exact_mod_cast separated h m
      exact le_trans (by linarith only [hs]) (neg_le_abs _)
    have hs : (summit m j:ℝ)+exclusion m≤summit m i := by exact_mod_cast separated h m
    exact le_trans (by linarith only [hs]) (le_abs_self _)
  rw [abs_le]
  constructor <;> linarith only [hli,hui,hlj,huj,hp]

theorem shield (hf : ∀ i≤m, outside m i c) (hi : i≤m)
    (hh : c<(summit m i:ℝ)+exclusion m) : c≤0 := by
  induction i with
  | zero =>
    have hv := below_notch (hf _ hi).1 hh
    rw [first_summit,sub_self] at hv
    exact hv
  | succ i ih =>
    have hv := below_notch (hf _ hi).1 hh
    have ht : (summit m (i+1):ℝ)<(summit m i:ℝ)+2*exclusion m := by exact_mod_cast overlap hi
    exact ih (Nat.le_of_succ_le hi) (by linarith only [hv,ht])

theorem all_excluded :
    (c∈Set.Icc (0:ℝ) (summit m m) ∧ ∀ i≤m, outside m i c) ↔ c=0 := by
  constructor
  · rintro ⟨⟨h₀,h₁⟩,hh⟩
    exact le_antisymm (shield hh le_rfl (by linarith only [h₁,(base_room m).1])) h₀
  rintro rfl
  exact ⟨⟨le_rfl,by exact_mod_cast (summit_pos m m).le⟩,
    fun i hi => near_zero hi (neg_nonpos.mpr (base_room m).1.le) le_rfl⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.room
#print axioms Kasumi.Condition.base_room
#print axioms Kasumi.Condition.near_zero
#print axioms Kasumi.Condition.misses_self
#print axioms Kasumi.Condition.misses_others
#print axioms Kasumi.Condition.shield
#print axioms Kasumi.Condition.all_excluded
