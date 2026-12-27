import GrainExchangeDiagonal

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! The best local guarantee is a concave quadratic, even over all vector
impulses. The actual energy drop can exceed that diagonal guarantee. -/

theorem complete_square {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (x j : V) :
    2 * dot x j - d * cost m j =
      m * (1 / d) * (2 - 1) * dot x x -
      d * cost m (j - (m*(1/d)) • x) := by
  rw [cost,cost,vector_sub_sq,dot_right_smul,dot_smul,dot_right_smul,comm j x]
  field_simp
  ring

def optimum := trial a u z (factor a) 1
def regret (J : Point B → V) :=
  ∑ q, factor a q * cost (nodeMass a.body q) (J q - optimum a u z q)

theorem optimum_budget :
    budget a u z (optimum a u z) = floorPay a u z (factor a) 1 := by
  rw [optimum,trial_budget _ _ _ _ _ (factor_pos _),factor_allowance,add_zero]

theorem exact_regret (J : Point B → V) :
    budget a u z (optimum a u z) - budget a u z J = regret a u z J := by
  rw [optimum_budget,floorPay,budget,regret,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro q _
  rw [localBudget,complete_square (point_positive _ _) (factor_pos _ _),sub_sub_cancel]
  rfl

theorem regret_nn (J : Point B → V) : 0 ≤ regret a u z J := by
  unfold regret
  exact sum_nonneg fun q _ => mul_nonneg (factor_pos _ _).le
    (cost_nonnegative (point_positive _ _).le _)

theorem regret_zero (J : Point B → V) : regret a u z J = 0 ↔ J = optimum a u z := by
  rw [regret,sum_eq_zero_iff_of_nonneg (fun q _ => mul_nonneg (factor_pos _ _).le
    (cost_nonnegative (point_positive _ _).le _)),funext_iff]
  simp only [mem_univ,forall_const,mul_eq_zero,(factor_pos a _).ne',false_or,cost,
    div_eq_zero_iff,dot_zero_iff,(point_positive a.body _).ne',or_false,sub_eq_zero]

theorem best_budget (J : Point B → V) :
    budget a u z J ≤ budget a u z (optimum a u z) :=
  sub_nonneg.mp ((exact_regret a u z J).symm ▸ regret_nn a u z J)

theorem unique_best (J : Point B → V) :
    budget a u z J = budget a u z (optimum a u z) ↔ J = optimum a u z := by
  rw [eq_comm,← sub_eq_zero,exact_regret,regret_zero]

theorem payout_scale (d : Point B → ℝ) (θ : ℝ) :
    floorPay a u z d θ = θ * (2-θ) * floorPay a u z d 1 := by
  rw [floorPay,floorPay,mul_sum]
  exact sum_congr rfl fun q _ => by ring

theorem payout_zero (d : Point B → ℝ) (hd : ∀ q, 0 < d q) :
    floorPay a u z d 1 = 0 ↔ ∀ q, misfit a u z q = 0 := by
  rw [floorPay]
  simp only [show (2:ℝ)-1=1 by norm_num,mul_one]
  have hp (q) := mul_pos (point_positive a.body q) (one_div_pos.mpr (hd q))
  rw [sum_eq_zero_iff_of_nonneg (fun q _ => mul_nonneg (hp q).le (positive _))]
  simp only [mem_univ,forall_const,mul_eq_zero,(hp _).ne',false_or,dot_zero_iff]

theorem payout_best_scalar (d : Point B → ℝ) (hd : ∀ q, 0 < d q) (θ : ℝ) :
    floorPay a u z d θ ≤ floorPay a u z d 1 := by
  have h := trial_floor_nn a u z d hd (θ:=1) (by norm_num) (by norm_num)
  rw [payout_scale _ _ _ _ θ]
  nlinarith only [mul_nonneg (sq_nonneg (θ-1)) h]

theorem payout_strict (d : Point B → ℝ) (hd : ∀ q, 0 < d q)
    (hs : ∃ q, misfit a u z q ≠ 0) {θ : ℝ} (hθ : θ ≠ 1) :
    floorPay a u z d θ < floorPay a u z d 1 := by
  have h : 0 < floorPay a u z d 1 := by
    refine lt_of_le_of_ne (trial_floor_nn _ _ _ _ hd (by norm_num) (by norm_num)) ?_
    exact Ne.symm fun he => hs.elim fun q hq => hq ((payout_zero _ _ _ _ hd).mp he q)
  rw [payout_scale _ _ _ _ θ]
  nlinarith only [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ)) h]

theorem interior_dissipation (hc : Closed a.grid u) (d : Point B → ℝ)
    (hd : ∀ q, factor a q ≤ d q) {θ : ℝ} (hl : 0 < θ) (hu : θ < 2)
    (hs : ∃ q, misfit a u z q ≠ 0) :
    0 < reduction a u z (trial a u z d θ) := by
  have hp (q) := (factor_pos _ q).trans_le (hd q)
  have h : 0 < floorPay a u z d 1 := by
    refine lt_of_le_of_ne (trial_floor_nn _ _ _ _ hp (by norm_num) (by norm_num)) ?_
    exact Ne.symm fun he => hs.elim fun q hq => hq ((payout_zero _ _ _ _ hp).mp he q)
  refine lt_of_lt_of_le ?_ (trial_lower _ _ _ hc d hd θ)
  rw [payout_scale _ _ _ _ θ]
  exact mul_pos (mul_pos hl (sub_pos.mpr hu)) h

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.complete_square
#print axioms Kasumi.GrainExchange.optimum_budget
#print axioms Kasumi.GrainExchange.exact_regret
#print axioms Kasumi.GrainExchange.regret_nn
#print axioms Kasumi.GrainExchange.regret_zero
#print axioms Kasumi.GrainExchange.best_budget
#print axioms Kasumi.GrainExchange.unique_best
#print axioms Kasumi.GrainExchange.payout_scale
#print axioms Kasumi.GrainExchange.payout_zero
#print axioms Kasumi.GrainExchange.payout_best_scalar
#print axioms Kasumi.GrainExchange.payout_strict
#print axioms Kasumi.GrainExchange.interior_dissipation
