import ConditionUniformPair
import ConditionCardinality

/-! Common-mode experiments use pairwise distinct origins in [5, 5+3/32], one order of power, one sample time and one absolute noise radius. -/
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

def Common (P : List Device) (d : ℕ) :=
  (P.map Device.origin).Nodup ∧ ∀ f∈P, f.degree=d ∧ f.origin∈Set.Icc (5:ℚ) (5+3/32:ℚ) ∧
    f.time=0 ∧ f.error=commonError

theorem strip_common (m : ℕ) : Common (strip m) 6 := by
  refine ⟨?_,fun _ hf => guard_uniform hf⟩
  have hinj : Function.Injective (Device.origin ∘ guardAt m) := by
    intro i j he
    change 5+drift (totalIndex m) (m+i)=5+drift (totalIndex m) (m+j) at he
    exact Nat.add_left_cancel ((drift_strict _).injective (add_left_cancel he))
  rw [strip,List.map_cons,List.map_cons,List.map_map,List.nodup_cons,List.nodup_cons]
  refine ⟨?_,?_,List.nodup_range.map hinj⟩
  · intro h
    rcases List.mem_cons.mp h with he|he
    · change (5:ℚ)+3/32=5+0 at he
      norm_num at he
    obtain ⟨i,hi,hh⟩ := List.mem_map.mp he
    exact (different_shift m i (List.mem_range.mp hi)).1 hh
  intro h
  obtain ⟨i,hi,hh⟩ := List.mem_map.mp h
  exact (different_shift m i (List.mem_range.mp hi)).2 hh

theorem pair_common : Common fixedPair 2 := by
  norm_num [Common,fixedPair,lowerPair,upperPair]

theorem pair_real : ∃ A : Train pairRange, MeasuredPrefix D g y₀ α pairData fixedPair A := by
  have he : LegalProduct (plain pairData) fixedPair 60 :=
    (fixed_pair_limits.2 60).mpr ⟨le_rfl,le_rfl⟩
  obtain ⟨A,hA,_⟩ := (legal_iff D g y₀ α (plain_basis pair_basis) _ _).mp he
  exact ⟨A,(unrestricted D g y₀ α pair_basis).mp hA⟩

theorem pair_time : admissibleTime pairData fixedPair=true := by
  rw [admissibleTime,decide_eq_true_eq]
  intro f hf
  obtain ⟨_,_,ht,he⟩ := pair_common.2 f hf
  rw [ht,he]
  exact ⟨le_rfl,by norm_num [T,pairData],uniform_width.le⟩

theorem pair_exact : DuoTarget D g y₀ α L hL fixedPair 0 := by
  rw [duo_target D g y₀ α L hL fixed_pair_limits]
  norm_num

theorem cannot_drop (hz : Z⊆fixedPair) (hl : Z.length<2)
    (he : DuoTarget D g y₀ α L hL Z (1/20000)) : False := by
  have hn : ¬DuoTarget D g y₀ α L hL [lowerPair] (1/20000) := by
    rw [duo_target D g y₀ α L hL lower_pair_limits,common_value]
    norm_num
  cases Z with
  | nil =>
    obtain ⟨E,hE⟩ := he
    exact hn ⟨E,fun A ha => hE A ⟨ha.1,ha.2.1,by simp⟩⟩
  | cons f Z =>
    have hf := hz (show f∈f::Z from List.mem_cons_self)
    rw [List.length_cons] at hl
    obtain rfl : Z=[] := List.length_eq_zero_iff.mp (by omega)
    simp [fixedPair] at hf
    rcases hf with rfl|rfl
    · exact hn he
    rw [duo_target D g y₀ α L hL upper_pair_limits,common_value] at he
    norm_num at he

end Kasumi.Condition
#print axioms Kasumi.Condition.strip_common
#print axioms Kasumi.Condition.pair_common
#print axioms Kasumi.Condition.pair_real
#print axioms Kasumi.Condition.pair_time
#print axioms Kasumi.Condition.pair_exact
#print axioms Kasumi.Condition.cannot_drop
