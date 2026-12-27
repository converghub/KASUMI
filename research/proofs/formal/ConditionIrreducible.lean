import ConditionRemoval
import ConditionLoss
import Mathlib.Data.List.Perm.Subperm

/-! No fixed sensor-count bound survives arbitrary calibrated origins. The full list attains zero error, while every shorter sublist pays an explicit positive price. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}

def AccuracyFor (P : List Device) (K : ℝ) :=
  Attain D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α tripleData P) [tripleData.t] K

theorem full_accuracy (m : ℕ) : AccuracyFor D g y₀ α L hL (series m) 0 := by
  let H : List ℝ := [tripleData.t]
  refine ⟨BuriedFV.assemble pairRange 3 H (108/488)
    (caloric pairRange 3 tripleData.s H.sum (realRow tripleData.raw)) (BuriedFV.changeExact pairRange H.sum),
    fun A hA => ?_⟩
  obtain ⟨ha,hz⟩ := (series_iff D g y₀ α m).mp hA
  have ht := wide_measure D g y₀ α triple_basis ha.1 ha.2
  refine (joint_value D g y₀ α L hL triple_basis.length triple_basis.sample
    triple_clock ht 0 (108/488)).mpr ?_
  rw [fixed_shock D g y₀ α L hL ha,hz,add_zero,sub_self,abs_zero]

theorem shock_within {K : ℝ} {O : BuriedFV.Components}
    (hA : MeasuredPrefix D g y₀ α tripleData P A)
    (hh : BuriedFV.Within K (BuriedFV.exactTerms D α L hL g y₀ A [tripleData.t]) O) :
    |108/(488+deviation A)-O.shock|≤K := by
  rw [←fixed_shock D g y₀ α L hL (show Fixed D g y₀ α A from ⟨hA.1,hA.2.1⟩)]
  exact hh.shock

theorem missing_cost {K : ℝ} (hf : f∈series m) (hp : P⊆series m) (hn : f∉P)
    (ha : AccuracyFor D g y₀ α L hL P K) : (loss m:ℝ)≤K := by
  obtain ⟨O,hh⟩ := ha
  obtain ⟨A,hA,hz⟩ := nominal D g y₀ α m
  have hx : MeasuredPrefix D g y₀ α tripleData P A := ⟨hA.1,hA.2.1,fun b hb => hA.2.2 b (hp hb)⟩
  obtain ⟨B,hB,hc⟩ := missing D g y₀ α hf hp hn
  have hu := shock_within D g y₀ α L hL hx (hh A hx)
  have hv := shock_within D g y₀ α L hL hB (hh B hB)
  rw [hz,add_zero,abs_sub_comm] at hu
  have ht := (separation hc).trans ((abs_sub_le _ O.shock _).trans (add_le_add hv hu))
  linarith only [ht]

theorem all_required {K : ℝ} (hp : P⊆series m) (ha : AccuracyFor D g y₀ α L hL P K)
    (hk : K<(loss m:ℝ)) : series m⊆P := by
  intro f hf
  by_contra hn
  exact not_le.mpr hk (missing_cost D g y₀ α L hL hf hp hn ha)

theorem no_uniform_cap {K : ℝ} (hp : P⊆series m) (hn : P.length<m+2)
    (ha : AccuracyFor D g y₀ α L hL P K) : (0:ℝ)<loss m ∧ (loss m:ℝ)≤K := by
  refine ⟨by exact_mod_cast loss_pos m,le_of_not_gt fun hk => ?_⟩
  have hv := (series_nodup m).subperm (all_required D g y₀ α L hL hp ha hk)
  have hs := hv.length_le
  rw [series_length] at hs
  exact not_le.mpr hn hs

end Kasumi.Condition
#print axioms Kasumi.Condition.full_accuracy
#print axioms Kasumi.Condition.shock_within
#print axioms Kasumi.Condition.missing_cost
#print axioms Kasumi.Condition.all_required
#print axioms Kasumi.Condition.no_uniform_cap
