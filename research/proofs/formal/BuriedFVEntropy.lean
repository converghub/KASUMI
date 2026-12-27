import BuriedFVConservation

/-! Temperature products make the logarithmic relaxation entropy monotone for every admissible move, including the stopped predictor. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def productT (a : Range) (α z d : ℝ) := mean a α z^2-(d/2)^2
variable (w : Box a z d)
include w

theorem mean_pos : 0 < mean a α z := by
  linarith only [mid_floor α w,cold_gt a α,thermal_order w]

theorem product_pos : 0 < productT a α z d := by
  have hv := mul_pos (temp_pos α w 0) (temp_pos α w 1)
  norm_num [temp,s] at hv
  unfold productT
  linarith only [hv]

theorem entropy_value :
    entropy a (phase a D B α z d) = 2*density a*log (productT a α z d) := by
  have ht : temperatureOf (phase a D B α z d) = temp a α z d := by
    rw [←sameTemp (fun _ => 0) (fun _ => le_rfl)]
    exact funext (temperature D B α (fun _ => 0) (fun _ => le_rfl) w)
  have he : productT a α z d = temp a α z d 0 * temp a α z d 1 := by
    simp [productT,temp,s]
    ring
  rw [entropy,ht,he,log_mul (temp_pos α w 0).ne' (temp_pos α w 1).ne']
  norm_num [PhaseODE.entropy,weight,Fin.sum_univ_three,j,temp,s]
  ring

omit w
variable {x y : ℝ} (e : Advance a z d x y)
include e
theorem product_increase : productT a α z d ≤ productT a α x y := by
  have he : mean a α z ≤ mean a α x := by
    unfold mean
    linarith only [pow_le_pow_left₀ e.output.nonneg e.velocity 2]
  exact sub_le_sub (pow_le_pow_left₀ (mean_pos α e.input).le he 2)
    (pow_le_pow_left₀ (div_nonneg (thermal_order e.output) (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right e.contrast (by norm_num : (0:ℝ) ≤ 2)) 2)

theorem entropy_increase :
    entropy a (phase a D B α z d) ≤ entropy a (phase a D B α x y) := by
  rw [entropy_value D B α e.input,entropy_value D B α e.output]
  exact mul_le_mul_of_nonneg_left (log_le_log (product_pos α e.input)
    (product_increase α e)) (mul_nonneg (by norm_num) (density_pos a).le)

theorem conservative :
    Balances a L hL (phase a D B α z d) (phase a D B α x y) (heat a z x) := by
  refine ⟨fun _ => rfl,?_,?_,thermal_gain D B α L hL e.input e.output,
    heat_nonneg e,entropy_increase D B α e⟩
  · intro k
    rw [mean_velocity,mean_velocity]
  rw [mean_energy D B α L hL e.output,mean_energy D B α L hL e.input]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.mean_pos
#print axioms Kasumi.BuriedFV.product_pos
#print axioms Kasumi.BuriedFV.entropy_value
#print axioms Kasumi.BuriedFV.product_increase
#print axioms Kasumi.BuriedFV.entropy_increase
#print axioms Kasumi.BuriedFV.conservative
