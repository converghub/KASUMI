import ConditionSpacing
import ConditionNotch

/-! An arbitrary number of nonredundant channels, all at time zero with strictly positive rational error widths. The only degrees used are three and six. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}

def notchChannel (m i : ℕ) := notch (exclusion m) (drift m i)
def capChannel (m : ℕ) := lid (summit m m)
def series (m : ℕ) := capChannel m :: (List.range (m+1)).map (notchChannel m)

theorem in_series : f∈series m ↔ f=capChannel m ∨ ∃ i≤m, notchChannel m i=f := by
  simp only [series,List.mem_cons,List.mem_map,List.mem_range,Nat.lt_succ_iff]

theorem channel_inj (m : ℕ) : Function.Injective (notchChannel m) := by
  intro i j he
  have h := congrArg Device.origin he
  change (5:ℚ)+drift m i=5+drift m j at h
  exact (drift_strict m).injective (add_left_cancel h)

theorem different (m i : ℕ) : notchChannel m i ≠ capChannel m := by
  intro h
  have hh : (6:ℕ)=3 := congrArg Device.degree h
  contradiction

theorem series_nodup (m : ℕ) : (series m).Nodup := by
  rw [series,List.nodup_cons]
  refine ⟨?_,(List.nodup_range).map (channel_inj m)⟩
  intro h
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  exact different m i hi

theorem series_length (m : ℕ) : (series m).length=m+2 := by simp [series]

theorem all_noisy (hf : f∈series m) :
    (f.degree=3 ∨ f.degree=6) ∧ f.origin∈Set.Icc (5:ℚ) 6 ∧ f.time=0 ∧ 0<f.error := by
  rcases in_series.mp hf with rfl|⟨i,hi,rfl⟩
  · have hv := summit_pos m m
    exact ⟨Or.inl rfl,⟨le_rfl,by change (5:ℚ)≤6;norm_num⟩,rfl,
      show 0<3*summit m m/2 by positivity⟩
  have ht : (0:ℚ)<1-(exclusion m)^2 := by
    nlinarith only [exclusion_pos m,exclusion_bound m]
  exact ⟨Or.inr rfl,⟨le_add_of_nonneg_right (drift_pos m i).le,
    by change (5:ℚ)+drift m i≤6;linarith only [drift_bound hi]⟩,rfl,
    show 0<3*(1-(exclusion m)^2)/2 by positivity⟩

theorem series_time (m : ℕ) : admissibleTime (plain tripleData) (series m)=true := by
  refine decide_eq_true fun f hf => ?_
  obtain ⟨_,_,ht,he⟩ := all_noisy hf
  rw [ht]
  exact ⟨le_rfl,by norm_num [T,plain,tripleData],he.le⟩

theorem cap_match (h : Fixed D g y₀ α A) (m : ℕ) :
    Match A (capChannel m) ↔ deviation A∈Set.Icc (0:ℝ) (summit m m) :=
  lid_iff D g y₀ α h _

theorem notch_match (h : Fixed D g y₀ α A) (m i : ℕ) :
    Match A (notchChannel m i) ↔ |deviation A-summit m i|∈Set.Icc (exclusion m:ℝ) 1 :=
  notch_iff D g y₀ α h (exclusion_pos m).le _

end Kasumi.Condition
#print axioms Kasumi.Condition.in_series
#print axioms Kasumi.Condition.channel_inj
#print axioms Kasumi.Condition.different
#print axioms Kasumi.Condition.series_nodup
#print axioms Kasumi.Condition.series_length
#print axioms Kasumi.Condition.all_noisy
#print axioms Kasumi.Condition.series_time
#print axioms Kasumi.Condition.cap_match
#print axioms Kasumi.Condition.notch_match
