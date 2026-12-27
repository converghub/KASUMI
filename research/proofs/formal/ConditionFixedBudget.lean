import ConditionCommon
import ConditionTransition

/-! The sharp threshold is identical for preserving all compatible trains and for a much weaker fixed absolute tolerance on two fixed base experiments with uniformly calibrated channels. -/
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

variable {k : ℕ}

def SmallBudget (k m : ℕ) :=
  ∀ (o : Data) (P : List Device), (o=pairData ∨ o=tripleData) →
    Record D g y₀ α o pairRange P k → (∃ d, Common P d) →
    Attain D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α o P) [o.t] 0 →
    ∃ Z : List Device, Z.length≤m ∧ Z⊆P ∧
      Attain D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α o Z) [o.t] (1/20000)

theorem relax_budget (h : RetainAll D g y₀ α k m) : SmallBudget D g y₀ α L hL k m := by
  intro o P _ hr _ ht
  obtain ⟨Z,hz,hb,hh⟩ := h o pairRange P hr
  obtain ⟨e,he⟩ := ht
  refine ⟨Z,hz,hb,e,fun A ha => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := he A ((hh A).mpr ha)
  have hp : (0:ℝ)≤1/20000 := by norm_num
  exact ⟨h₁.trans hp,h₂.trans hp,h₃.trans hp,h₄.trans hp,h₅.trans hp,h₆.trans hp⟩

theorem pair_minimum (hk : 2≤k) (h : SmallBudget D g y₀ α L hL k m) : 2≤m := by
  have ht : Record D g y₀ α pairData pairRange fixedPair k := by
    refine ⟨pair_basis,pair_time,fun f hf => ?_,pair_real D g y₀ α⟩
    exact (pair_common.2 f hf).1.trans_le hk
  obtain ⟨Z,hl,hz,he⟩ := h pairData fixedPair (Or.inl rfl) ht
    ⟨2,pair_common⟩ (pair_exact D g y₀ α L hL)
  exact le_of_not_gt (fun hn => cannot_drop D g y₀ α L hL hz (hl.trans_lt hn) he)

theorem impossibility (hk : 6≤k) (h : SmallBudget D g y₀ α L hL k m) : False := by
  have ht : Record D g y₀ α tripleData pairRange (strip m) k := by
    obtain ⟨A,ha,_⟩ := strip_real D g y₀ α m
    refine ⟨triple_basis,strip_time m,fun f hf => ?_,A,ha⟩
    exact (guard_uniform hf).1.trans_le hk
  obtain ⟨Z,hl,hz,he⟩ := h tripleData (strip m) (Or.inr rfl) ht
    ⟨6,strip_common m⟩ (uniform_exact D g y₀ α L hL m)
  exact lt_irrefl _ (uniform_loss D g y₀ α L hL hz (by omega) he)

theorem uniform_threshold : SmallBudget D g y₀ α L hL k m ↔ size_rule k m := by
  constructor
  · intro h
    by_cases hk : k≤1
    · exact Or.inl hk
    have hn : ¬6≤k := fun hv => impossibility D g y₀ α L hL hv h
    exact Or.inr ⟨by omega,pair_minimum D g y₀ α L hL (by omega) h⟩
  exact fun h => relax_budget D g y₀ α L hL (enough D g y₀ α h)

theorem same_threshold :
    RetainAll D g y₀ α k m ↔ SmallBudget D g y₀ α L hL k m := by
  rw [sharp_support D g y₀ α,uniform_threshold D g y₀ α L hL]

end Kasumi.Condition
#print axioms Kasumi.Condition.relax_budget
#print axioms Kasumi.Condition.pair_minimum
#print axioms Kasumi.Condition.impossibility
#print axioms Kasumi.Condition.uniform_threshold
#print axioms Kasumi.Condition.same_threshold
