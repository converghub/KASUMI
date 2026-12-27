import GrainExchangeLedger

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! The diagonals are obtained from the old pose and positive masses.
A single simultaneous step needs no estimate of a global eigenvalue. -/

def scaled (l : Point B → ℝ) (q : Point B) :=
  (nodeMass a.body q * l q) • misfit a u z q
def payout (d l : Point B → ℝ) :=
  ∑ q, nodeMass a.body q * l q * (2 - l q * d q) * dot (misfit a u z q) (misfit a u z q)
def trial (d : Point B → ℝ) (θ : ℝ) := scaled a u z (fun q => θ / d q)
def floorPay (d : Point B → ℝ) (θ : ℝ) :=
  ∑ q, nodeMass a.body q * (θ / d q) * (2 - θ) * dot (misfit a u z q) (misfit a u z q)
def allowance (d : Point B → ℝ) (J : Point B → V) :=
  ∑ q, (d q - factor a q) * cost (nodeMass a.body q) (J q)

theorem scaled_cost {m : ℝ} (hm : 0 < m) (t : ℝ) (v : V) :
    cost m ((m*t) • v) = m*t^2 * dot v v := by
  rw [cost,dot_smul,dot_right_smul]
  field_simp
  ring

theorem scaled_budget (l : Point B → ℝ) :
    budget a u z (scaled a u z l) = payout a u z (factor a) l := by
  unfold budget payout
  refine sum_congr rfl ?_
  intro q _
  rw [localBudget,scaled,dot_right_smul,scaled_cost (point_positive _ _)]
  ring

theorem payout_nonnegative (d l : Point B → ℝ) (hl : ∀ q, 0 ≤ l q) (hc : ∀ q, l q * d q ≤ 2) :
    0 ≤ payout a u z d l := by
  unfold payout
  exact sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (point_positive a.body q).le (hl q))
      (sub_nonneg.mpr (hc q))) (positive _)

theorem scaled_ledger (hc : Closed a.grid u) (l : Point B → ℝ) :
    let J := scaled a u z l
    reduction a u z J =
      payout a u z (factor a) l + populationGap a.body J + mixing a J + clamping a J := by
  dsimp only
  rw [exact_ledger _ _ _ _ hc,scaled_budget]

theorem scaled_safe (hc : Closed a.grid u) (l : Point B → ℝ)
    (hl : ∀ q, 0 ≤ l q) (hu : ∀ q, l q * factor a q ≤ 2) :
    0 ≤ reduction a u z (scaled a u z l) := by
  apply le_trans _ (arbitrary_lower _ _ _ _ hc)
  rw [scaled_budget]
  exact payout_nonnegative _ _ _ _ _ hl hu

theorem allowance_nn (d : Point B → ℝ) (hd : ∀ q, factor a q ≤ d q) (J : Point B → V) :
    0 ≤ allowance a d J := by
  unfold allowance
  exact sum_nonneg fun q _ => mul_nonneg (sub_nonneg.mpr (hd q))
    (cost_nonnegative (point_positive _ _).le _)

theorem trial_budget (d : Point B → ℝ) (θ : ℝ) (hd : ∀ q, 0 < d q) :
    budget a u z (trial a u z d θ) =
      floorPay a u z d θ + allowance a d (trial a u z d θ) := by
  rw [trial,scaled_budget,payout,floorPay,allowance,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro q _
  rw [scaled,scaled_cost (point_positive _ _)]
  have := hd q
  field_simp
  ring

theorem factor_allowance (J : Point B → V) : allowance a (factor a) J = 0 := by
  simp [allowance]

theorem trial_floor_nn (d : Point B → ℝ) (hd : ∀ q, 0 < d q)
    {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ 2) :
    0 ≤ floorPay a u z d θ := by
  unfold floorPay
  exact sum_nonneg fun q _ => mul_nonneg
    (mul_nonneg (mul_nonneg (point_positive _ _).le (div_nonneg hl (hd q).le))
      (sub_nonneg.mpr hu)) (positive _)

theorem trial_ledger (hc : Closed a.grid u) (d : Point B → ℝ)
    (hd : ∀ q, factor a q ≤ d q) (θ : ℝ) :
    let J := trial a u z d θ
    reduction a u z J =
      floorPay a u z d θ + allowance a d J +
      populationGap a.body J + mixing a J + clamping a J := by
  dsimp only
  rw [exact_ledger _ _ _ _ hc,trial_budget _ _ _ _ _ (fun q => (factor_pos _ q).trans_le (hd q))]

theorem trial_lower (hc : Closed a.grid u) (d : Point B → ℝ)
    (hd : ∀ q, factor a q ≤ d q) (θ : ℝ) :
    floorPay a u z d θ ≤ reduction a u z (trial a u z d θ) := by
  rw [trial_ledger _ _ _ hc d hd]
  obtain ⟨h₁,h₂,h₃⟩ := split_nn a (trial a u z d θ)
  linarith only [h₁,h₂,h₃,allowance_nn a d hd (trial a u z d θ)]

theorem trial_safe (hc : Closed a.grid u) (d : Point B → ℝ)
    (hd : ∀ q, factor a q ≤ d q) {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ 2) :
    0 ≤ reduction a u z (trial a u z d θ) :=
  (trial_floor_nn a u z d (fun q => (factor_pos _ _).trans_le (hd q)) hl hu).trans
    (trial_lower _ _ _ hc d hd θ)

theorem simultaneous (hc : Closed a.grid u) (θ : ℝ) :
    let J := trial a u z (factor a) θ
    reduction a u z J =
      floorPay a u z (factor a) θ + populationGap a.body J + mixing a J + clamping a J := by
  dsimp only
  rw [trial_ledger _ _ _ hc (factor a) (fun _ => le_rfl),factor_allowance,add_zero]

theorem universal (hc : Closed a.grid u) {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ 2) :
    0 ≤ reduction a u z (trial a u z (factor a) θ) :=
  trial_safe _ _ _ hc (factor a) (fun _ => le_rfl) hl hu

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.scaled_cost
#print axioms Kasumi.GrainExchange.scaled_budget
#print axioms Kasumi.GrainExchange.payout_nonnegative
#print axioms Kasumi.GrainExchange.scaled_ledger
#print axioms Kasumi.GrainExchange.scaled_safe
#print axioms Kasumi.GrainExchange.allowance_nn
#print axioms Kasumi.GrainExchange.trial_budget
#print axioms Kasumi.GrainExchange.factor_allowance
#print axioms Kasumi.GrainExchange.trial_floor_nn
#print axioms Kasumi.GrainExchange.trial_ledger
#print axioms Kasumi.GrainExchange.trial_lower
#print axioms Kasumi.GrainExchange.trial_safe
#print axioms Kasumi.GrainExchange.simultaneous
#print axioms Kasumi.GrainExchange.universal
