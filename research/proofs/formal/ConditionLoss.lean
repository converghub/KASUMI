import ConditionCover

/-! An explicit strictly positive minimax penalty for every removed channel. The coefficient comes from the physical shock law. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}

def loss (m : ℕ) := 54*exclusion m/(488*489)

theorem loss_pos (m : ℕ) : 0<loss m := by
  have hh := exclusion_pos m
  unfold loss
  positivity

theorem separation (hc : |c|∈Set.Icc (exclusion m:ℝ) 1) :
    2*(loss m:ℝ)≤|108/(488+c)-108/488| := by
  have hb := abs_le.mp hc.2
  have hp : 0<488+c := by linarith only [hb.1]
  have he : 108/(488+c)-108/488= - (108*c/(488*(488+c))) := by field_simp;ring
  rw [he,abs_neg,abs_div,abs_of_pos (mul_pos (by norm_num) hp),abs_mul,abs_of_pos (by norm_num :
    (0:ℝ)<108),loss]
  push_cast
  rw [←mul_div_assoc,show (2:ℝ)*(54*exclusion m)=108*exclusion m by ring]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hc.1 (by norm_num))
    (by positivity) (by linarith only [hb.2])

theorem triple_clock : BuriedFV.Schedule pairRange [tripleData.t] := by
  constructor <;> norm_num [tripleData,pair_window]

theorem fixed_shock (hh : Fixed D g y₀ α A) :
    readShock D g y₀ α L hL A ([↑tripleData.t]:List ℝ).sum=108/(488+deviation A) := by
  have hd := wide_measure D g y₀ α triple_basis hh.1 hh.2
  have ht : (tripleData.t:ℝ)∈Set.Icc 0 (window pairRange) := by
    norm_num [tripleData,pair_window]
  have hv := (thermal D g y₀ α triple_basis.sample L hL ht triple_basis.length hd).1
  rw [List.sum_singleton,hv]
  change valueAt (plain tripleData) pairRange tripleData.t (Buried.product A)=_
  rw [triple_value,deviation]
  congr 1
  ring

end Kasumi.Condition
#print axioms Kasumi.Condition.loss_pos
#print axioms Kasumi.Condition.separation
#print axioms Kasumi.Condition.triple_clock
#print axioms Kasumi.Condition.fixed_shock
