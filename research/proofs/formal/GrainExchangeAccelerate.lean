import GrainExchangeOptimal
import GrainExchangeLine

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! A second option after forming the diagonal proposal. Two aggregate
scalars correct the guaranteed step along its existing direction. The
excess over the unit step is the square of the *total* slack divided by
the actual quadratic response, including wall and shared-face effects. -/

variable (d : Point B → ℝ)

def responseCost := exchangeCost a (trial a u z d 1) (spread a.map (trial a u z d 1))
def surplus :=
  let J := trial a u z d 1
  allowance a d J + populationGap a.body J + mixing a J + clamping a J
def adaptive := floorPay a u z d 1 / responseCost a u z d
def achieved (θ : ℝ) := reduction a u z (trial a u z d θ)

omit [Fintype B] in
theorem trial_smul (θ : ℝ) : trial a u z d θ = θ • trial a u z d 1 := by
  funext q
  change (nodeMass a.body q * (θ/d q)) • misfit a u z q =
    θ • (nodeMass a.body q * (1/d q)) • misfit a u z q
  rw [smul_smul]
  congr 1
  ring

theorem trial_work :
    let J := trial a u z d 1
    impulseWork a u z J (spread a.map J) = floorPay a u z d 1 := by
  dsimp only
  rw [spread_work,floorPay]
  refine sum_congr rfl ?_
  intro q _
  rw [trial,scaled,dot_right_smul]
  ring

theorem trial_path (θ : ℝ) :
    let J := trial a u z d 1
    achieved a u z d θ = along a u z J (spread a.map J) θ := by
  dsimp only
  rw [achieved,reduction,trial_smul _ _ _ _ θ,spread_smul,along]

theorem trial_curve (hc : Closed a.grid u) (θ : ℝ) :
    achieved a u z d θ = 2*θ*floorPay a u z d 1 - θ^2 * responseCost a u z d := by
  rw [trial_path,along,loss_curve _ _ _ _ _ _ hc,trial_work,responseCost]

theorem surplus_nn (hd : ∀ q, factor a q ≤ d q) : 0 ≤ surplus a u z d := by
  obtain ⟨h₁,h₂,h₃⟩ := split_nn a (trial a u z d 1)
  exact add_nonneg (add_nonneg (add_nonneg (allowance_nn a d hd _) h₁) h₂) h₃

theorem trial_identity (hc : Closed a.grid u) (hd : ∀ q, factor a q ≤ d q) :
    floorPay a u z d 1 = responseCost a u z d + surplus a u z d := by
  have ht := trial_curve a u z d hc 1
  rw [achieved,trial_ledger _ _ _ hc d hd] at ht
  dsimp only [surplus]
  linarith only [ht]

theorem trial_active (hc : Closed a.grid u) (hd : ∀ q, factor a q ≤ d q)
    (hs : ∃ q, misfit a u z q ≠ 0) : 0 < responseCost a u z d := by
  apply cost_active _ _ _ _ _ hc
  rw [trial_work,ne_eq,payout_zero _ _ _ d (fun q => (factor_pos _ q).trans_le (hd q))]
  exact fun h => hs.elim fun q hq => hq (h q)

theorem adaptive_ge (hc : Closed a.grid u) (hd : ∀ q, factor a q ≤ d q)
    (hs : ∃ q, misfit a u z q ≠ 0) : 1 ≤ adaptive a u z d := by
  rw [adaptive,le_div_iff₀ (trial_active _ _ _ _ hc hd hs),one_mul,trial_identity _ _ _ _ hc hd]
  exact le_add_of_nonneg_right (surplus_nn a u z d hd)

theorem adaptive_gain (hc : Closed a.grid u) :
    achieved a u z d (adaptive a u z d) = floorPay a u z d 1 ^ 2 / responseCost a u z d := by
  have h := line_attained a u z (trial a u z d 1) (spread a.map (trial a u z d 1)) hc
  rw [bestStep,bestDrop,trial_work] at h
  rw [trial_path]
  exact h

theorem adaptive_optimal (hc : Closed a.grid u) (θ : ℝ) :
    achieved a u z d (adaptive a u z d) - achieved a u z d θ =
      responseCost a u z d * (θ - adaptive a u z d)^2 := by
  rw [adaptive_gain _ _ _ _ hc,trial_path,line_square _ _ _ _ _ hc,bestStep,bestDrop,
    trial_work,adaptive,responseCost,sub_sub_cancel]

theorem adaptive_best (hc : Closed a.grid u) (θ : ℝ) :
    achieved a u z d θ ≤ achieved a u z d (adaptive a u z d) := by
  rw [← sub_nonneg,adaptive_optimal _ _ _ _ hc]
  exact mul_nonneg (exchange_cost_nn _ _ _) (sq_nonneg _)

theorem adaptive_extra (hc : Closed a.grid u) (hd : ∀ q, factor a q ≤ d q) :
    achieved a u z d (adaptive a u z d) - achieved a u z d 1 =
      (surplus a u z d)^2 / responseCost a u z d := by
  rw [adaptive_optimal _ _ _ _ hc,adaptive,trial_identity _ _ _ _ hc hd]
  by_cases h : responseCost a u z d = 0
  · simp [h]
  · field_simp
    ring

theorem adaptive_interval (hc : Closed a.grid u) (hd : ∀ q, factor a q ≤ d q)
    (hs : ∃ q, misfit a u z q ≠ 0) (θ : ℝ) :
    0 ≤ achieved a u z d θ ↔ 0 ≤ θ ∧ θ ≤ 2 * adaptive a u z d := by
  have hw : 0 < impulseWork a u z (trial a u z d 1) (spread a.map (trial a u z d 1)) := by
    rw [trial_work,trial_identity _ _ _ _ hc hd]
    exact add_pos_of_pos_of_nonneg (trial_active _ _ _ _ hc hd hs) (surplus_nn _ _ _ _ hd)
  rw [trial_path,line_interval _ _ _ _ _ hc hw,bestStep,trial_work]
  rfl

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.trial_smul
#print axioms Kasumi.GrainExchange.trial_work
#print axioms Kasumi.GrainExchange.trial_path
#print axioms Kasumi.GrainExchange.trial_curve
#print axioms Kasumi.GrainExchange.surplus_nn
#print axioms Kasumi.GrainExchange.trial_identity
#print axioms Kasumi.GrainExchange.trial_active
#print axioms Kasumi.GrainExchange.adaptive_ge
#print axioms Kasumi.GrainExchange.adaptive_gain
#print axioms Kasumi.GrainExchange.adaptive_optimal
#print axioms Kasumi.GrainExchange.adaptive_best
#print axioms Kasumi.GrainExchange.adaptive_extra
#print axioms Kasumi.GrainExchange.adaptive_interval
