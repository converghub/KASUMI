import GrainExchangeDisk
import GrainExchangeLine
import GrainExchangeNominal

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! In the closed-box reversal the local test catches every harmful
marker. Its ideal (unrounded) proposal passes every test. -/

theorem cold_packets (L : ℝ) (i : Three) (q : Point Unit) :
    decode L ticks i q = if i=2 then (1/L:ℝ) • unit 0 else 0 := by
  funext k
  by_cases hi : i=2 <;> by_cases hk : k=0 <;> simp [decode,ticks,hi,hk,unit]

theorem cold_work (L : ℝ) (q : Point Unit) :
    markerWork lineCase (pulse L) 0 (decode L ticks) q = 0 := by
  have hz : siteVelocity lineCase.body 0 q = 0 := rigid_translation _ 0 _
  unfold markerWork
  refine sum_eq_zero ?_
  intro i _
  rw [hz,sub_zero,cold_packets,pulse_cells]
  split <;> simp [dot]

theorem cold_charge {L : ℝ} (hL : 0 < L) (q : Point Unit) :
    0 < markerCharge lineCase (upLoad lineCase L) (decode L ticks) q := by
  have hc (i) : 0 < 1 + upLoad lineCase L i / lineCase.cell i := by
    have hg := load_nn lineCase.map (nodeMass lineCase.body) (point_positive lineCase.body) i
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (hg.trans (ceil_load _ hL _).1) (lineCase.pos _).le)
  unfold markerCharge
  refine sum_pos' (fun i _ => mul_nonneg (hc i).le (edge_nn _ _ _ _)) ⟨2,mem_univ _,?_⟩
  apply mul_pos (hc _)
  rw [edgeCost,cost,cold_packets,if_pos rfl,dot_smul,dot_right_smul,dot_axis]
  have hp : 0 < lineWeight 2 q := by
    have h := hot_range q
    simp +decide [lineWeight]
    linarith
  exact div_pos (mul_pos (one_div_pos.mpr hL) (mul_pos (one_div_pos.mpr hL) zero_lt_one))
    (mul_pos hp (point_positive lineCase.body q))

theorem cold_rejected {L : ℝ} (hL : 0 < L) :
    accepted lineCase (pulse L) 0 (upLoad lineCase L) (decode L ticks) = 0 := by
  funext i q
  rw [accepted,retain,if_neg]
  · rfl
  · rw [accept_iff,markerMargin,cold_work,mul_zero,zero_sub,le_neg_iff_add_nonpos_left,add_zero]
    exact not_le.mpr (cold_charge hL q)

theorem disk_rescued {L : ℝ} (hL : 0 < L) :
    let T := accepted lineCase (pulse L) 0 (upLoad lineCase L) (decode L ticks)
    depositLoss lineCase (pulse L) 0 (decode L ticks) < 0 ∧
      depositLoss lineCase (pulse L) 0 T = 0 ∧
      linearDrift lineCase (pulse L) 0 (columnSum T) (rowSum T) = 0 := by
  refine ⟨(line_reversal hL).2.2.1,?_,deposit_conserved _ _ _ _⟩
  dsimp only
  rw [cold_rejected hL]
  have h0 := loss_curve lineCase (pulse L) 0 0 0 0 (pulse_closed L)
  simp only [zero_smul,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at h0
  have hr : rowSum (0 : Three → Point Unit → V) = 0 := by funext i; simp [rowSum]
  have hs : columnSum (0 : Three → Point Unit → V) = 0 := by funext q; simp [columnSum]
  rw [depositLoss,hr,hs,h0]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.cold_packets
#print axioms Kasumi.GrainExchange.cold_work
#print axioms Kasumi.GrainExchange.cold_charge
#print axioms Kasumi.GrainExchange.cold_rejected
#print axioms Kasumi.GrainExchange.disk_rescued
