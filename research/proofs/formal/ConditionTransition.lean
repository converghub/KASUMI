import ConditionCardinality
import ConditionIrreducible

/-! The minimum uniform number of original readings is zero up to degree one, two through degree five, and unbounded starting at degree six. Even preserving exact identifiability of all six terms costs this much. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {Z : List Device}

theorem twins_not_one (hz : Z⊆twins) (hl : Z.length<2)
    (he : DuoTarget D g y₀ α L hL Z 0) : False := by
  obtain ⟨_,h₁,h₂⟩ := twins_cost D g y₀ α L hL 0
  have hn : ¬DuoTarget D g y₀ α L hL [duoQuadratic] 0 :=
    fun h => (by norm_num : ¬(1:ℝ)/882≤0) (h₁.mp h)
  cases Z with
  | nil =>
    obtain ⟨E,hE⟩ := he
    exact hn ⟨E,fun A ha => hE A ⟨ha.1,ha.2.1,by simp⟩⟩
  | cons f Z =>
    have hf := hz (show f∈f::Z from List.mem_cons_self)
    rw [List.length_cons] at hl
    obtain rfl : Z=[] := List.length_eq_zero_iff.mp (by omega)
    simp [twins] at hf
    rcases hf with rfl|rfl
    · exact hn he
    exact (by norm_num : ¬(256:ℝ)/24255≤0) (h₂.mp he)

theorem degree_two_requires_two (hk : 2≤k) (h : RetainZero D g y₀ α L hL k m) : 2≤m := by
  have ht : Record D g y₀ α pairData pairRange twins k := by
    refine ⟨pair_basis,twins_check.1,fun f hf => ?_,twins_exist D g y₀ α⟩
    exact (twins_check.2 f hf).1.trans_le hk
  obtain ⟨Z,hl,hz,he⟩ := h pairData pairRange twins ht
    (fun f hf => (twins_check.2 f hf).2) duo_schedule ((twins_cost D g y₀ α L hL 0).1.mpr le_rfl)
  exact le_of_not_gt (fun hn => twins_not_one D g y₀ α L hL hz (hl.trans_lt hn) he)

theorem degree_six_unbounded (hk : 6≤k) (h : RetainZero D g y₀ α L hL k m) : False := by
  have ht : Record D g y₀ α tripleData pairRange (series m) k := by
    obtain ⟨A,ha,_⟩ := nominal D g y₀ α m
    refine ⟨triple_basis,series_time m,fun f hf => ?_,A,ha⟩
    rcases (all_noisy hf).1 with hh|hh <;> omega
  obtain ⟨Z,hl,hz,he⟩ := h tripleData pairRange (series m) ht
    (fun f hf => (all_noisy hf).2.2.2) triple_clock (full_accuracy D g y₀ α L hL m)
  have hh := no_uniform_cap D g y₀ α L hL hz (by omega) he
  exact not_lt.mpr hh.2 hh.1

theorem sharp_size : RetainZero D g y₀ α L hL k m ↔ size_rule k m := by
  constructor
  · intro h
    by_cases hk : k≤1
    · exact Or.inl hk
    have hn : ¬6≤k := fun hv => degree_six_unbounded D g y₀ α L hL hv h
    exact Or.inr ⟨by omega,degree_two_requires_two D g y₀ α L hL (by omega) h⟩
  exact fun h => data_imply_heat D g y₀ α L hL (enough D g y₀ α h)

theorem sharp_support : RetainAll D g y₀ α k m ↔ size_rule k m := by
  refine ⟨fun h => ?_,enough D g y₀ α⟩
  exact (sharp_size D g y₀ α (fun _ => 0) (fun _ => le_rfl)).mp
    (data_imply_heat D g y₀ α (fun _ => 0) (fun _ => le_rfl) h)

end Kasumi.Condition
#print axioms Kasumi.Condition.twins_not_one
#print axioms Kasumi.Condition.degree_two_requires_two
#print axioms Kasumi.Condition.degree_six_unbounded
#print axioms Kasumi.Condition.sharp_size
#print axioms Kasumi.Condition.sharp_support
