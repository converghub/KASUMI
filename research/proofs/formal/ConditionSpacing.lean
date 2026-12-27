import ConditionCubicMoment

/-! A rational placement with a uniform exclusion width. Consecutive centers are separated by at least one radius and by strictly less than two radii. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

def pitch (m : ℕ) : ℚ := 1/(32*(m+1:ℚ))
def drift (m i : ℕ) : ℚ := (i+1:ℚ)*pitch m
def summit (m i : ℕ) := vertex (drift m i)
def exclusion (m : ℕ) := vertex (pitch m)

theorem pitch_pos (m : ℕ) : 0<pitch m := by unfold pitch;positivity
theorem drift_pos (m i : ℕ) : 0<drift m i :=
  mul_pos (by positivity) (pitch_pos m)
theorem summit_pos (m i : ℕ) : 0<summit m i := by
  have hh := drift_pos m i
  unfold summit vertex
  positivity
theorem first_summit (m : ℕ) : summit m 0=exclusion m := by
  simp [summit,exclusion,drift]
theorem exclusion_pos (m : ℕ) : 0<exclusion m :=
  (summit_pos m 0).trans_eq (first_summit m)

theorem drift_step (m i : ℕ) : drift m (i+1)=drift m i+pitch m := by
  unfold drift
  push_cast
  ring

theorem drift_strict (m : ℕ) : StrictMono (drift m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [drift_step]
  exact lt_add_of_pos_right _ (pitch_pos m)

theorem drift_last (m : ℕ) : drift m m=1/32 := by
  unfold drift pitch
  have hh : (m+1:ℚ)≠0 := by positivity
  field_simp
  ring

theorem drift_bound (hi : i≤m) : drift m i≤1/32 :=
  ((drift_strict m).monotone hi).trans_eq (drift_last m)

theorem gap_formula (m i : ℕ) :
    summit m (i+1)=summit m i+exclusion m+30*drift m i*drift m (i+1)*pitch m := by
  unfold summit exclusion vertex
  rw [drift_step]
  ring

theorem separated_step (m i : ℕ) : summit m i+exclusion m≤summit m (i+1) := by
  rw [gap_formula]
  have ht := drift_pos m i
  have hu := drift_pos m (i+1)
  have hs := pitch_pos m
  exact le_add_of_nonneg_right (by positivity)

theorem summit_strict (m : ℕ) : StrictMono (summit m) :=
  strictMono_nat_of_lt_succ fun i =>
    (lt_add_of_pos_right _ (exclusion_pos m)).trans_le (separated_step m i)

theorem separated (h : i<j) (m : ℕ) : summit m i+exclusion m≤summit m j :=
  (separated_step m i).trans ((summit_strict m).monotone h)

theorem summit_bound (hi : i≤m) : summit m i<1/2 := by
  apply lt_of_le_of_lt ((summit_strict m).monotone hi)
  rw [summit,drift_last,vertex]
  norm_num

theorem exclusion_bound (m : ℕ) : exclusion m<1/2 :=
  (first_summit m).symm.trans_lt (summit_bound (Nat.zero_le m))

theorem overlap (hi : i+1≤m) :
    summit m (i+1)<summit m i+2*exclusion m := by
  have h₁ := mul_le_mul (drift_bound (Nat.le_of_succ_le hi)) (drift_bound hi)
    (drift_pos m (i+1)).le (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (pitch_pos m).le
  have h₃ : 0<(pitch m)^3 := pow_pos (pitch_pos m) _
  rw [gap_formula,exclusion,vertex]
  linarith only [h₂,h₃,pitch_pos m]

end Kasumi.Condition
#print axioms Kasumi.Condition.pitch_pos
#print axioms Kasumi.Condition.drift_pos
#print axioms Kasumi.Condition.summit_pos
#print axioms Kasumi.Condition.first_summit
#print axioms Kasumi.Condition.exclusion_pos
#print axioms Kasumi.Condition.drift_step
#print axioms Kasumi.Condition.drift_strict
#print axioms Kasumi.Condition.drift_last
#print axioms Kasumi.Condition.drift_bound
#print axioms Kasumi.Condition.gap_formula
#print axioms Kasumi.Condition.separated_step
#print axioms Kasumi.Condition.summit_strict
#print axioms Kasumi.Condition.separated
#print axioms Kasumi.Condition.summit_bound
#print axioms Kasumi.Condition.exclusion_bound
#print axioms Kasumi.Condition.overlap
