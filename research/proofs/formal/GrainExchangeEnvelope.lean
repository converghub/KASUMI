import GrainExchangeScatter

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! A fully computable envelope from side lengths of componentwise deposit
error boxes. It can use zero radii outside the compact stencil. -/

def magnitudes (v : V) : V := fun i => |v i|
def Boxed (x r : V) := ∀ k, |x k| ≤ r k

theorem box_dot {x r : V} (h : Boxed x r) (v : V) :
    |dot v x| ≤ dot (magnitudes v) r := by
  rw [dot,dot]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum ?_
  intro k _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

theorem box_cost {x r : V} (h : Boxed x r) {m : ℝ} (hm : 0 ≤ m) :
    cost m x ≤ cost m r := by
  unfold cost dot
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) hm
  intro k _
  rw [← sq,← sq]
  exact sq_le_sq' (abs_le.mp (h k)).1 (abs_le.mp (h k)).2

theorem box_sum {Q : Type*} [Fintype Q] {x r : Q → V} (h : ∀ q, Boxed (x q) (r q)) :
    Boxed (∑ q, x q) (∑ q, r q) := by
  intro k
  rw [sum_apply,sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => h q k)

variable (J : Point B → V) (e r : C → Point B → V)
def linearRadius := 2 * ∑ i, ∑ q, dot (magnitudes (probes a u z J i q)) (r i q)
def errorRadius := linearRadius a u z J r + penalty a r

omit [Fintype B] in
theorem columns_box (h : ∀ i q, Boxed (e i q) (r i q)) (q : Point B) :
    Boxed (columnSum e q) (columnSum r q) := box_sum (fun i => h i q)

omit [Fintype C] in
theorem rows_box (h : ∀ i q, Boxed (e i q) (r i q)) (i : C) :
    Boxed (rowSum e i) (rowSum r i) := box_sum (fun q => h i q)

theorem penalty_le (h : ∀ i q, Boxed (e i q) (r i q)) :
    penalty a e ≤ penalty a r := by
  unfold penalty
  exact add_le_add
    (sum_le_sum fun q _ => box_cost (columns_box e r h q) (point_positive _ q).le)
    (sum_le_sum fun i _ => box_cost (rows_box e r h i) (a.pos i).le)

theorem probe_radius (h : ∀ i q, Boxed (e i q) (r i q)) :
    |2 * ∑ i, ∑ q, dot (probes a u z J i q) (e i q)| ≤ linearRadius a u z J r := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),linearRadius]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
    (by norm_num)
  intro i _
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => box_dot (h i q) _)

theorem defect_interval (h : ∀ i q, Boxed (e i q) (r i q)) :
    -errorRadius a u z J r ≤ defect a u z J e ∧
    defect a u z J e ≤ linearRadius a u z J r := by
  obtain ⟨hl,hu⟩ := abs_le.mp (probe_radius a u z J e r h)
  unfold defect errorRadius
  constructor
  · linarith only [hl,penalty_le a e r h]
  · linarith only [hu,penalty_nn a e]

theorem rounded_lower (hc : Closed a.grid u) (h : ∀ i q, Boxed (e i q) (r i q)) :
    budget a u z J - errorRadius a u z J r ≤ depositLoss a u z (perturbed a J e) := by
  rw [sub_eq_add_neg]
  exact (add_le_add_left (defect_interval a u z J e r h).1 _).trans
    (scatter_lower a u z J e hc)

theorem observed_lower (hc : Closed a.grid u) (p : C → Point B → V)
    (h : ∀ i q, Boxed (p i q - distributed a.map J i q) (r i q)) :
    budget a u z J - errorRadius a u z J r ≤ depositLoss a u z p := by
  have h' := rounded_lower a u z J (p - distributed a.map J) r hc h
  rw [perturbed,add_sub_cancel] at h'
  exact h'

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.box_dot
#print axioms Kasumi.GrainExchange.box_cost
#print axioms Kasumi.GrainExchange.box_sum
#print axioms Kasumi.GrainExchange.columns_box
#print axioms Kasumi.GrainExchange.rows_box
#print axioms Kasumi.GrainExchange.penalty_le
#print axioms Kasumi.GrainExchange.probe_radius
#print axioms Kasumi.GrainExchange.defect_interval
#print axioms Kasumi.GrainExchange.rounded_lower
#print axioms Kasumi.GrainExchange.observed_lower
