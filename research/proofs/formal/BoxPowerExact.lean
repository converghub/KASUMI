import BoxPowerTails

/-! Pure power sums give a multiplicative estimator even for repeated or zero duration steps. No finite series in this family has zero width for positive total time. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV
variable (q : QInput) (hv : validInput q=true) (n : ℕ)

def powerBudget (q : QInput) (n : ℕ) : ℚ :=
  q.count*qAvailable q/2*(q.steps.map fun h => (qClock q h)^(n+1)).sum

include hv
theorem envelope_cast :
    (powerBudget q n:ℝ)=q.count*available (asRange q hv)/2*
      P (increments (asRange q hv) (qSteps q)) (n+1) := by
  simp only [powerBudget,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
    qAvailable_cast q hv,Rat.cast_list_sum,P,increments,qSteps,List.map_map,Function.comp_def]
  simp only [Rat.cast_pow,qClock_cast q hv]

theorem width_cast :
    (costAt q n:ℝ)=q.count*available (asRange q hv)/2*
      (mult n 1 (increments (asRange q hv) (qSteps q)) -
      mult n 0 (increments (asRange q hv) (qSteps q))) := by
  rw [costAt,qUncertainty_cast q hv,spreadE,highExact,lowExact]
  ring

theorem envelope_bounds :
    0≤powerBudget q n ∧ 6/7*powerBudget q n≤costAt q n ∧ costAt q n≤powerBudget q n ∧
    14*powerBudget q (n+1)≤powerBudget q n := by
  let A := asRange q hv
  let X := increments A (qSteps q)
  let C : ℝ := q.count*available A/2
  have hc : 0≤C := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (available_pos _).le) (by norm_num)
  have hs : Small X := small_increments (qSchedule q hv)
  have hp := Pnonneg hs (n+1)
  have ht : (6:ℝ)/7≤decay X.sum := by
    have he := product_cage n hs
    exact (transfer_floor hs).trans (he.floor.trans he.left)
  have h₁ := (mul_le_mul_of_nonneg_right ht hp).trans (width_sharp hs n).1
  have h₂ := product_width n hs
  have h₃ := (Pnext hs (n+1)).trans (mul_le_mul_of_nonneg_right hs.upper hp)
  suffices (0:ℝ)≤powerBudget q n ∧ (6:ℝ)/7*powerBudget q n≤costAt q n ∧
      (costAt q n:ℝ)≤powerBudget q n ∧ (14:ℝ)*powerBudget q (n+1)≤powerBudget q n by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℚ)<7)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<7)] at this
    exact_mod_cast this
  rw [envelope_cast q hv,envelope_cast q hv,width_cast q hv]
  change 0≤C*P X (n+1) ∧ 6/7*(C*P X (n+1))≤C*(mult n 1 X - mult n 0 X) ∧
    C*(mult n 1 X - mult n 0 X)≤C*P X (n+1) ∧ 14*(C*P X (n+2))≤C*P X (n+1)
  refine ⟨mul_nonneg hc hp,?_,mul_le_mul_of_nonneg_left h₂ hc,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ hc
  linarith only [mul_le_mul_of_nonneg_left h₃ hc]

theorem clock_exact : costAt q n=0 ↔ q.steps.sum=0 := by
  let A := asRange q hv
  let X := increments A (qSteps q)
  have hs : Small X := small_increments (qSchedule q hv)
  obtain ⟨hp,hl,hu,_⟩ := envelope_bounds q hv n
  constructor
  · intro h
    have hz : (powerBudget q n:ℝ)=0 := by exact_mod_cast (show powerBudget q n=0 by
      linarith only [hp,hl,h])
    rw [envelope_cast q hv] at hz
    have ht := (allowed_time (qSchedule q hv)).1
    suffices (qSteps q).sum=0 by
      rw [←qSteps_sum] at this
      exact_mod_cast this
    rcases ht.eq_or_lt with h₀|h₀
    · exact h₀.symm
    have hx : 0<X.sum := by rw [increment_sum]; exact scale_pos A h₀
    have h₁ := Ppos hs (n+1) hx
    have h₂ : (0:ℝ)<q.count := by exact_mod_cast qCount q hv
    exact False.elim ((mul_pos (div_pos (mul_pos h₂ (available_pos A)) (by norm_num : (0:ℝ)<2))
      h₁).ne' hz)
  intro h
  have hz : X.sum=0 := by rw [increment_sum,←qSteps_sum,h]; simp [scale]
  have h₁ := Pbound hs n
  rw [hz,zero_pow (by omega)] at h₁
  have h₂ := le_antisymm h₁ (Pnonneg hs (n+1))
  have h₃ : (powerBudget q n:ℝ)=0 := by rw [envelope_cast q hv,h₂,mul_zero]
  have h₄ : powerBudget q n=0 := by exact_mod_cast h₃
  linarith only [h₄,hl,hu]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.envelope_cast
#print axioms Kasumi.PressureBox.width_cast
#print axioms Kasumi.PressureBox.envelope_bounds
#print axioms Kasumi.PressureBox.clock_exact
