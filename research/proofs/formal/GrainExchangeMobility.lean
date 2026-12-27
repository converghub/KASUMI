import GrainExchangeDiagonal
import GrainExchangeGram

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Diagonal preconditioning. The Krylov vectors are impulses. The scalar
product weights each support by d / mass, so a weighted matrix application
does not require an extra square root. -/

variable (d : Point B → ℝ)
def resistance (q : Point B) := d q / nodeMass a.body q
def form := weighed (resistance a d)
def act := (relax (resistance a d)).comp (gram a)
def drive := relax (resistance a d) (misfit a u z)

variable (J K : Impulses B)

omit [Fintype B] in
theorem resistance_pos (hd : ∀ q, 0 < d q) (q : Point B) : 0 < resistance a d q :=
  div_pos (hd _) (point_positive _ _)

omit [Fintype B] in
theorem drive_unit : drive a u z d = trial a u z d 1 := by
  funext q
  change (d q / nodeMass a.body q)⁻¹ • misfit a u z q =
    (nodeMass a.body q * (1/d q)) • misfit a u z q
  rw [inv_div,div_eq_mul_one_div]

theorem form_eval :
    form a d J J = ∑ q, d q * cost (nodeMass a.body q) (J q) := by
  rw [form,weighed_eval]
  exact sum_congr rfl fun q _ => by rw [resistance,cost]; ring

theorem form_symmetry : form a d J K = form a d K J := weighed_comm _ _ _

theorem form_nn (hd : ∀ q, 0 < d q) : 0 ≤ form a d J J :=
  weighed_nn _ _ (resistance_pos _ _ hd)

theorem form_pos (hd : ∀ q, 0 < d q) (hJ : J ≠ 0) : 0 < form a d J J :=
  weighed_strict _ _ (resistance_pos _ _ hd) hJ

theorem form_apply (hd : ∀ q, 0 < d q) : form a d J (act a d K) = pair J (gram a K) :=
  pairing_relax _ _ _ (resistance_pos _ _ hd)

theorem form_drive (hd : ∀ q, 0 < d q) :
    form a d J (drive a u z d) = pair J (misfit a u z) :=
  pairing_relax _ _ _ (resistance_pos _ _ hd)

theorem act_symmetric (hd : ∀ q, 0 < d q) :
    form a d J (act a d K) = form a d K (act a d J) := by
  rw [form_apply _ _ _ _ hd,form_apply _ _ _ _ hd,gram_symmetry]

theorem act_null (hd : ∀ q, 0 < d q) : act a d J = 0 ↔ gram a J = 0 := by
  rw [act,LinearMap.comp_apply,← map_zero (relax (resistance a d)),
    (relax_injective _ (resistance_pos _ _ hd)).eq_iff,map_zero]

theorem act_solve (hd : ∀ q, 0 < d q) :
    act a d J = drive a u z d ↔ gram a J = misfit a u z :=
  (relax_injective _ (resistance_pos _ _ hd)).eq_iff

theorem act_compatible (hd : ∀ q, 0 < d q) (hc : Closed a.grid u) (h : act a d J = 0) :
    form a d J (drive a u z d) = 0 := by
  rw [form_drive _ _ _ _ _ hd]
  exact compatible_slip _ _ _ _ hc ((act_null _ _ _ hd).mp h)

theorem act_majorized (hd : ∀ q, factor a q ≤ d q) :
    form a d J (act a d J) ≤ form a d J J := by
  have hp := fun q => (factor_pos _ q).trans_le (hd q)
  rw [form_apply _ _ _ _ hp,gram_cost,form_eval]
  obtain ⟨h₁,h₂,h₃⟩ := split_nn a J
  have h := spread_cost a J
  refine le_trans ?_ (sum_le_sum (fun q _ =>
    mul_le_mul_of_nonneg_right (hd q) (cost_nonnegative (point_positive _ q).le (J q))))
  linarith only [h,h₁,h₂,h₃]

theorem diagonal_slack (hd : ∀ q, factor a q ≤ d q) :
    form a d J J - form a d J (act a d J) =
      allowance a d J + populationGap a.body J + mixing a J + clamping a J := by
  have hp := fun q => (factor_pos _ q).trans_le (hd q)
  rw [form_apply _ _ _ _ hp,gram_cost,form_eval]
  simp only [allowance,sub_mul,sum_sub_distrib]
  linarith only [spread_cost a J]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.resistance_pos
#print axioms Kasumi.GrainExchange.drive_unit
#print axioms Kasumi.GrainExchange.form_eval
#print axioms Kasumi.GrainExchange.form_symmetry
#print axioms Kasumi.GrainExchange.form_nn
#print axioms Kasumi.GrainExchange.form_pos
#print axioms Kasumi.GrainExchange.form_apply
#print axioms Kasumi.GrainExchange.form_drive
#print axioms Kasumi.GrainExchange.act_symmetric
#print axioms Kasumi.GrainExchange.act_null
#print axioms Kasumi.GrainExchange.act_solve
#print axioms Kasumi.GrainExchange.act_compatible
#print axioms Kasumi.GrainExchange.act_majorized
#print axioms Kasumi.GrainExchange.diagonal_slack
