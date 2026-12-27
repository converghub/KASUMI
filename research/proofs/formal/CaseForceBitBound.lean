import CaseForceBitLoss

/-! The lattice predictor and its projected correction are separated
before summation. This controls cost perturbations without assuming
independence or cancellation of the 200 errors. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64 Kasumi.WallLedger

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem loss_correction_cap :
    lossScale * sqN (R (model cube admissible)) lossCorrection ≤ 5 / 10^17 := by
  let g := model cube admissible
  have bound : sqN (R g) lossCorrection ≤ sqN (R g) (vec polished.h) := by
    rw [orthogonal g (vec polished.h)]
    exact le_add_of_nonneg_left (sq_nonnegative _ (R_nn g))
  have cap : 6000000000000000 * sqN (R g) (vec polished.h) ≤ (gram polished.h polished.h:ℝ) := by
    rw [←polar_Z]
    change _ ≤ sqN (fun _ => (1:ℝ)) (vec polished.h)
    rw [sq_sum,sq_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have wi : (6000000000000000:ℝ) ≤ g.w i := by
      have h : 6000000000000000 ≤ cube.w i :=
        of_decide_eq_true ((every_eq _).mp loss_data.1 i)
      change _ ≤ (cube.w i:ℝ)
      exact_mod_cast h
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ (g.pos i)).mpr
      (by rw [one_mul]; exact wi)) (sq_nonneg _)
  have h := loss_data.2
  rw [total_eq] at h
  have data : (lossFactor:ℝ) * (gram polished.h polished.h:ℝ) * 10^17 ≤
      5 * 6000000000000000 * (scale:ℝ)^2 := by exact_mod_cast h
  have weak := (mul_le_mul_of_nonneg_left bound
    (by norm_num : (0:ℝ) ≤ 6000000000000000)).trans cap
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left weak
    (by norm_num [lossFactor] : 0 ≤ (lossFactor:ℝ))) (by norm_num : (0:ℝ) ≤ 10^17)
  rw [lossScale,div_mul_eq_mul_div,div_le_div_iff₀ (pow_pos scale_pos _) (by norm_num)]
  linarith only [u,data]

theorem loss_identity (s : Code) :
    10^53 * (2^53 * loss (field s)) =
      lossScale * sqN (R (model cube admissible)) (lossVector s + lossCorrection) := by
  have es : (scale:ℝ) • ideal = exact cube admissible := by
    funext i
    exact mul_div_cancel₀ _ scale_pos.ne'
  have ee : (scale:ℝ) • (field s - ideal) = lossVector s + lossCorrection := by
    rw [smul_sub,restore_field,es,polished_same,exact,target,sub_sub_eq_add_sub]
    rw [add_sub_right_comm]
    rfl
  rw [loss,←ee,sq_scale,lossScale,←mul_assoc,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ scale_pos.ne')]
  norm_num [lossFactor]

/-- Multiplying by the cost scale before applying Cauchy–Schwarz makes
the cross term smaller than 600 reporting units. -/
theorem loss_cross_bound (x y w : Vec Edge) (hw : ∀ i, 0 ≤ w i)
    (hx : lossScale * sqN w x ≤ 7 * 10^21) (hy : lossScale * sqN w y ≤ 5 / 10^17) :
    |lossScale * bil w x y| ≤ 600 := by
  rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 600),sq_abs,mul_pow]
  calc
    _ ≤ lossScale^2 * (sqN w x * sqN w y) :=
      mul_le_mul_of_nonneg_left (cs w x y hw) (sq_nonneg _)
    _ = lossScale * sqN w x * (lossScale * sqN w y) := by ring
    _ ≤ (7 * 10^21) * (5 / 10^17) := mul_le_mul hx hy
      (mul_nonneg loss_scale_pos.le (sq_nonnegative _ hw)) (by norm_num)
    _ ≤ _ := by norm_num

/-- The computed floor is one-sided, by at most 200 units. -/
theorem loss_interval (s : Code) (hs : lossFloor s + 200 ≤ 7 * 10^21) :
    (lossFloor s:ℝ) - 1200 ≤ 10^53 * (2^53 * loss (field s)) ∧
    10^53 * (2^53 * loss (field s)) ≤ (lossFloor s:ℝ) + 1401 := by
  have u : (lossFloor s:ℝ) + 200 ≤ 7 * 10^21 := by exact_mod_cast hs
  obtain ⟨a,b⟩ := loss_sum_bound s
  have c := loss_correction_cap
  have d := mul_nonneg loss_scale_pos.le
    (sq_nonnegative lossCorrection (R_nn (model cube admissible)))
  obtain ⟨e,f⟩ := abs_le.mp (loss_cross_bound _ _ _ (R_nn _) (b.trans u) c)
  rw [loss_identity,sq_add]
  constructor <;> linarith only [a,b,c,d,e,f]

theorem bit_loss :
    (6554229100246171829000 ≤ 10^53 * (2^53 * loss (field 3)) ∧
      10^53 * (2^53 * loss (field 3)) ≤ 6554229100246171833000) ∧
    (6546621783735937311000 ≤ 10^53 * (2^53 * loss (field 2)) ∧
      10^53 * (2^53 * loss (field 2)) ≤ 6546621783735937315000) := by
  obtain ⟨a,b,_⟩ := loss_floor_values
  have u := loss_interval 3 (by rw [a]; decide)
  have v := loss_interval 2 (by rw [b]; decide)
  rw [a] at u
  rw [b] at v
  norm_num at u v
  constructor
  · constructor <;> linarith only [u.1,u.2]
  · constructor <;> linarith only [v.1,v.2]

theorem bit_better_flux : loss (field 2) < loss (field 3) := by
  obtain ⟨⟨a,_⟩,_,d⟩ := bit_loss
  linarith only [a,d]

theorem pair_loss :
    (6551997632098517049000 ≤ 10^53 * (2^53 * loss (field 20)) ∧
      10^53 * (2^53 * loss (field 20)) ≤ 6551997632098517052000) ∧
    (6551145060524146196000 ≤ 10^53 * (2^53 * loss (field 28)) ∧
      10^53 * (2^53 * loss (field 28)) ≤ 6551145060524146199000) := by
  obtain ⟨_,_,a,b⟩ := loss_floor_values
  have u := loss_interval 20 (by rw [a]; decide)
  have v := loss_interval 28 (by rw [b]; decide)
  rw [a] at u
  rw [b] at v
  norm_num at u v
  constructor
  · constructor <;> linarith only [u.1,u.2]
  · constructor <;> linarith only [v.1,v.2]

end Kasumi.CaseForce.Cube
#print axioms Kasumi.CaseForce.Cube.loss_correction_cap
#print axioms Kasumi.CaseForce.Cube.loss_identity
#print axioms Kasumi.CaseForce.Cube.loss_cross_bound
#print axioms Kasumi.CaseForce.Cube.loss_interval
#print axioms Kasumi.CaseForce.Cube.bit_loss
#print axioms Kasumi.CaseForce.Cube.bit_better_flux
#print axioms Kasumi.CaseForce.Cube.pair_loss
