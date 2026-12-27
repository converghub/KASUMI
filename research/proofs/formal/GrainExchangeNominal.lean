import GrainExchangeFixed
import GrainExchangeGate

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Without packet rounding the local guard accepts every diagonal
proposal in the guaranteed interval. With integer packets no property of
the method used to generate a proposal is needed by the guard. -/

variable (r : C → ℝ) (J : Point B → V)

omit [Fintype B] in
theorem nominal_supported : Supp a (distributed a.map J) := by
  intro i q h
  rw [distributed,h,zero_smul]

omit [Fintype B] in
theorem nominal_work (q : Point B) :
    markerWork a u z (distributed a.map J) q = dot (misfit a u z q) (J q) := by
  simp only [markerWork,distributed,dot_right_smul,← dot_smul,smul_sub,← sum_dot,sum_sub_distrib,
    ← sum_smul,a.map.partition,one_smul]
  rfl

theorem nominal_cost {w m : ℝ} (v : V) :
    cost (w*m) (w • v) = w * cost m v := by
  rw [cost,dot_smul,dot_right_smul,cost]
  by_cases hw : w=0
  · simp [hw]
  · rw [mul_div_mul_left _ _ hw,mul_div_assoc]

omit [Fintype B] in
theorem nominal_charge (q : Point B) :
    markerCharge a r (distributed a.map J) q = charged a r q * cost (nodeMass a.body q) (J q) := by
  simp only [markerCharge,edgeCost,edgeMass,weights,distributed,nominal_cost,← mul_assoc,
    ← sum_mul,add_mul,one_mul,sum_add_distrib,a.map.partition,charged]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype B] in
theorem nominal_margin (θ : ℝ) (hd : ∀ q, 0 < charged a r q) (q : Point B) :
    let d := charged a r
    markerMargin a u z r (distributed a.map (trial a u z d θ)) q =
      nodeMass a.body q * (θ/d q) * (2-θ) * dot (misfit a u z q) (misfit a u z q) := by
  dsimp only
  rw [markerMargin,nominal_work,nominal_charge,trial,scaled,dot_right_smul,
    scaled_cost (point_positive _ _)]
  have := hd q
  field_simp
  ring

theorem nominal_accepted (hr : Covers a r) {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ 2) :
    let P := distributed a.map (trial a u z (charged a r) θ)
    accepted a u z r P = P := by
  have hd (q) := (factor_pos a q).trans_le (charged_ge a hr q)
  funext i q
  rw [accepted,retain,if_pos]
  rw [accept_iff,nominal_margin _ _ _ _ _ hd]
  exact mul_nonneg (mul_nonneg (mul_nonneg (point_positive _ _).le
    (div_nonneg hl (hd q).le)) (sub_nonneg.mpr hu)) (positive _)

variable (t : Packets C (Point B))
def keepTicks (keep : Point B → Bool) (i : C) (q : Point B) :=
  if keep q then t i q else 0

omit [Fintype B] [Fintype C] in
theorem decode_retain (L : ℝ) (keep : Point B → Bool) :
    decode L (keepTicks t keep) = retain (decode L t) keep := by
  funext i q k
  cases h : keep q <;> simp [decode,keepTicks,retain,h]

omit [Fintype B] in
theorem decode_supported (L : ℝ) (ht : ∀ i q, a.map.w i q = 0 → t i q = 0) :
    Supp a (decode L t) := by
  intro i q h
  funext k
  simp [decode,ht i q h]

theorem fixed_guard {L : ℝ} (hL : 0 < L) (hc : Closed a.grid u)
    (ht : ∀ i q, a.map.w i q = 0 → t i q = 0) :
    let r := upLoad a L
    let keep := acceptMask a u z r (decode L t)
    let T := decode L (keepTicks t keep)
    0 ≤ depositLoss a u z T ∧ linearDrift a u z (columnSum T) (rowSum T) = 0 := by
  dsimp only
  rw [decode_retain]
  exact accepted_safe _ _ _ _ _ hc (fun i => (ceil_load a hL i).1) (decode_supported _ _ _ ht)

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.nominal_supported
#print axioms Kasumi.GrainExchange.nominal_work
#print axioms Kasumi.GrainExchange.nominal_cost
#print axioms Kasumi.GrainExchange.nominal_charge
#print axioms Kasumi.GrainExchange.nominal_margin
#print axioms Kasumi.GrainExchange.nominal_accepted
#print axioms Kasumi.GrainExchange.decode_retain
#print axioms Kasumi.GrainExchange.decode_supported
#print axioms Kasumi.GrainExchange.fixed_guard
