import GrainExchangeTick

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Rounding each packet to nearest can create kinetic energy even at
the best diagonal multiplier. The example is exact for all scales L>0,
and its load ceiling is exact at the implementation scale 2^22. -/

theorem line_floor (L : ℝ) :
    floorPay lineCase (pulse L) 0 (factor lineCase) 1 = (1737/32) / L^2 := by
  simp only [floorPay,line_factor,bead_mass,line_slip,dot_smul,dot_right_smul,dot_axis,
    Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool]
  simp +decide [unit,hot,shift,Fin.sum_univ_succ]
  ring

theorem line_ideal {L : ℝ} (hL : 0 < L) :
    0 < depositLoss lineCase (pulse L) 0 (idealLine L) := by
  rw [idealLine,deposit_exact]
  refine lt_of_lt_of_le ?_ (trial_lower _ _ _ (pulse_closed L) _ (fun _ => le_rfl) 1)
  rw [line_floor]
  exact div_pos (by norm_num) (sq_pos_of_pos hL)

theorem tick_rigid_cost (L : ℝ) :
    rigidCost lineCase (columnSum (decode L ticks)) = 48/L^2 := by
  rw [line_columns,rigidCost]
  simp only [together_packet,response_translation,Fintype.sum_unique,bodyK,metric,
    translation,dot_smul,dot_right_smul,dot_axis]
  change (3/4:ℝ)*((8/L)*((8/L)*1)) + dot 0 _ = _
  simp [dot]
  ring

theorem line_share (i : Three) (d : Fin 4) :
    lineCase.grid.share i (.inl d) =
      (if i.castSucc = d then (1/2:ℝ) else 0) + (if i.succ = d then 1/2 else 0) := by
  change halfShare lineGrid i (.inl d) = _
  simp +decide [halfShare,lineGrid,lineSide,Fintype.sum_prod_type,Fintype.sum_bool,
    Fin.sum_univ_succ,add_comm]

theorem line_face_cost (p : Three → V) :
    fluidCost lineCase p =
      ((p 0 0 + p 1 0)/2)^2 / (3/16) + ((p 1 0 + p 2 0)/2)^2 / (3/8) := by
  have hz (q : Three × Bool × Bool) : freeCost lineCase.grid lineCase.cell p (.inr q) = 0 := rfl
  have h₁ : faceMass lineCase.grid lineCase.cell (.inl 1) = 3/16 := by
    simp only [faceMass,Fin.sum_univ_succ,line_share]
    simp +decide [lineCase]
    norm_num
  have h₂ : faceMass lineCase.grid lineCase.cell (.inl 2) = 3/8 := by
    simp only [faceMass,Fin.sum_univ_succ,line_share]
    simp +decide [lineCase]
    norm_num
  have h : fluidCost lineCase p = freeCost lineCase.grid lineCase.cell p (.inl 1) +
      freeCost lineCase.grid lineCase.cell p (.inl 2) := by
    rw [fluidCost,Fintype.sum_sum_type]
    simp only [hz,sum_const_zero,add_zero,Fin.sum_univ_succ]
    change (0:ℝ) + (_ + (_ + (0 + 0))) = _
    simp
  rw [h]
  simp only [freeCost,allCost,h₁,h₂,facePull,Fin.sum_univ_succ,line_share]
  simp +decide [lineCase,mac,lineGrid,lineDir]
  ring

theorem tick_fluid_cost (L : ℝ) :
    fluidCost lineCase (rowSum (decode L ticks)) = 24 / L^2 := by
  rw [line_face_cost]
  simp +decide [line_rows,unit]
  ring

theorem rounded_injection (L : ℝ) :
    depositLoss lineCase (pulse L) 0 (decode L ticks) = -(72 / L^2) := by
  rw [depositLoss,direct_loss _ _ _ _ _ (pulse_closed L),line_work,exchangeCost,
    tick_rigid_cost,tick_fluid_cost]
  ring

theorem line_reversal {L : ℝ} (hL : 0 < L) :
    Rounding L (fun _ _ => true) 0 (idealLine L) (idealLine L) ticks ∧
    0 < depositLoss lineCase (pulse L) 0 (idealLine L) ∧
    depositLoss lineCase (pulse L) 0 (decode L ticks) < 0 ∧
    linearDrift lineCase (pulse L) 0 (columnSum (decode L ticks)) (rowSum (decode L ticks)) = 0 := by
  refine ⟨line_rounding hL,line_ideal hL,?_,deposit_conserved _ _ _ _⟩
  rw [rounded_injection]
  exact neg_neg_of_pos (div_pos (by norm_num) (sq_pos_of_pos hL))

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.line_floor
#print axioms Kasumi.GrainExchange.line_ideal
#print axioms Kasumi.GrainExchange.tick_rigid_cost
#print axioms Kasumi.GrainExchange.line_share
#print axioms Kasumi.GrainExchange.line_face_cost
#print axioms Kasumi.GrainExchange.tick_fluid_cost
#print axioms Kasumi.GrainExchange.rounded_injection
#print axioms Kasumi.GrainExchange.line_reversal
