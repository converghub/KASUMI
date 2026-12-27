import ConditionTwin
import ConditionVacuous

/-! A uniform bound on retained original readings preserves every admissible train. A substantially weaker criterion asks only to preserve zero six-component error on consistent strictly noisy data. -/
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

structure Record (o : PressureScan.Data) (a : Range) (P : List Device) (k : ℕ) : Prop where
  base : Basis o a
  time : admissibleTime o P=true
  order : ∀ f∈P, f.degree≤k
  real : ∃ A : Train a, MeasuredPrefix D g y₀ α o P A

def RetainAll (k m : ℕ) :=
  ∀ (o : PressureScan.Data) (a : Range) (P : List Device), Record D g y₀ α o a P k →
    ∃ Z : List Device, Z.length≤m ∧ Z⊆P ∧
      ∀ A : Train a, MeasuredPrefix D g y₀ α o P A ↔ MeasuredPrefix D g y₀ α o Z A

def RetainZero (k m : ℕ) :=
  ∀ (o : PressureScan.Data) (a : Range) (P : List Device), Record D g y₀ α o a P k →
    (∀ f∈P, 0<f.error) → BuriedFV.Schedule a [o.t] →
    Attain D g y₀ α L hL (MeasuredPrefix (a:=a) D g y₀ α o P) [o.t] 0 →
    ∃ Z : List Device, Z.length≤m ∧ Z⊆P ∧
      Attain D g y₀ α L hL (MeasuredPrefix (a:=a) D g y₀ α o Z) [o.t] 0

def size_rule (k m : ℕ) := k≤1 ∨ k≤5 ∧ 2≤m

theorem data_imply_heat (h : RetainAll D g y₀ α k m) :
    RetainZero D g y₀ α L hL k m := by
  intro o a P hp _ _ ht
  obtain ⟨Z,hz,hb,hh⟩ := h o a P hp
  obtain ⟨e,he⟩ := ht
  exact ⟨Z,hz,hb,e,fun A ha => he A ((hh A).mpr ha)⟩

theorem enough (hk : size_rule k m) : RetainAll D g y₀ α k m := by
  intro o a P hp
  rcases hk with h|⟨h₁,h₂⟩
  · obtain ⟨A,hA⟩ := hp.real
    have he : ∀ f∈P, f.degree<o.n :=
      fun f hf => lt_of_lt_of_le (Nat.lt_succ_of_le ((hp.order f hf).trans h)) hp.base.length
    exact ⟨[],Nat.zero_le _,List.nil_subset _,low_information D g y₀ α hp.base he hA⟩
  have hm := below_six hp.base.length (fun f hf => (hp.order f hf).trans h₁)
  obtain ⟨hl,hs⟩ := thinned (plain_basis hp.base) (P:=P) hm
  exact ⟨thin (plain o) P,hl.trans h₂,hs,fun _ => thin_prefix_readings D g y₀ α hp.base hm⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.data_imply_heat
#print axioms Kasumi.Condition.enough
