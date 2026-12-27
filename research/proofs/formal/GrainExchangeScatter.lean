import GrainExchangeDeposit

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Signed work defect for arbitrary per-neighbour perturbations. The
squared penalties depend only on sums by row and by column. The linear
part retains the spatial distribution of quantization within each column. -/

theorem cost_add (m : ℝ) (p r : V) :
    cost m (p+r) = cost m p + 2 * dot (m⁻¹ • p) r + cost m r := by
  simp only [cost,vector_sq,dot_smul,div_eq_mul_inv]
  ring

theorem cost_array {Q : Type*} [Fintype Q] (m : Q → ℝ) (p r : Q → V) :
    (∑ q, cost (m q) (p q + r q)) =
      (∑ q, cost (m q) (p q)) + 2 * (∑ q, dot (specific m p q) (r q)) +
      ∑ q, cost (m q) (r q) := by
  simp only [cost_add,sum_add_distrib,← mul_sum,specific]

variable (J : Point B → V) (e : C → Point B → V)
def perturbed := distributed a.map J + e
def cellProbe (i : C) := cellVelocity a.grid u i - specific a.cell (spread a.map J) i
def nodeProbe (q : Point B) := siteVelocity a.body z q + specific (nodeMass a.body) J q
def probes (i : C) (q : Point B) := cellProbe a u J i - nodeProbe a z J q
def penalty :=
  (∑ q, cost (nodeMass a.body q) (columnSum e q)) +
  ∑ i, cost (a.cell i) (rowSum e i)
def defect :=
  2 * (∑ i, ∑ q, dot (probes a u z J i q) (e i q)) - penalty a e

theorem penalty_nn : 0 ≤ penalty a e :=
  add_nonneg (sum_nonneg fun _ _ => cost_nonnegative (point_positive a.body _).le _)
    (sum_nonneg fun _ _ => cost_nonnegative (a.pos _).le _)

theorem defect_expand :
    defect a u z J e =
      2 * ((∑ i, dot (cellVelocity a.grid u i) (rowSum e i)) -
           (∑ i, dot (specific a.cell (spread a.map J) i) (rowSum e i)) -
           ((∑ q, dot (siteVelocity a.body z q) (columnSum e q)) +
            ∑ q, dot (specific (nodeMass a.body) J q) (columnSum e q))) - penalty a e := by
  unfold defect probes
  rw [← deposit_work (cellProbe a u J) (nodeProbe a z J)]
  simp only [cellProbe,nodeProbe,dot_sub,dot_add,sum_sub_distrib,sum_add_distrib]

omit [Fintype B] in
theorem perturbed_columns : columnSum (perturbed a J e) = J + columnSum e := by
  rw [perturbed,column_add,distributed_columns]

theorem perturbed_rows : rowSum (perturbed a J e) = spread a.map J + rowSum e := by
  rw [perturbed,row_add,distributed_rows]

theorem scatter_ledger (hc : Closed a.grid u) :
    depositLoss a u z (perturbed a J e) =
      budget a u z J + populationGap a.body (J + columnSum e) + mixing a J +
      faceGap a.grid a.cell (spread a.map J + rowSum e) + defect a u z J e := by
  rw [deposit_loss _ _ _ _ hc,← deposit_work,perturbed_columns,perturbed_rows,
    budget_identity,defect_expand,penalty]
  simp only [Pi.add_apply,dot_right_add,sum_add_distrib]
  rw [cost_array _ J (columnSum e),cost_array _ (spread a.map J) (rowSum e)]
  ring

theorem scatter_lower (hc : Closed a.grid u) :
    budget a u z J + defect a u z J e ≤ depositLoss a u z (perturbed a J e) := by
  rw [scatter_ledger _ _ _ _ _ hc]
  have h₁ := population_gap_nn a.body (J + columnSum e)
  have h₂ := (split_nn a J).2.1
  have h₃ := face_gap_nn a.grid a.cell (spread a.map J + rowSum e) a.pos
  linarith only [h₁,h₂,h₃]

theorem scatter_angle (b : B → V) (x : C → V) :
    depositAngular a (perturbed a J e) b x =
      (∑ q, cross (site a.body b q - gather a.map x q) (J q)) +
      ∑ i, ∑ q, cross (site a.body b q - x i) (e i q) := by
  rw [depositAngular,perturbed]
  simp only [Pi.add_apply,cross_ra,sum_add_distrib]
  congr 1
  rw [← deposit_angle,distributed_columns,distributed_rows,transfer_angular,← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by rw [sub_eq_iff_eq_add,← cross_la,sub_add_cancel]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.cost_add
#print axioms Kasumi.GrainExchange.cost_array
#print axioms Kasumi.GrainExchange.penalty_nn
#print axioms Kasumi.GrainExchange.defect_expand
#print axioms Kasumi.GrainExchange.perturbed_columns
#print axioms Kasumi.GrainExchange.perturbed_rows
#print axioms Kasumi.GrainExchange.scatter_ledger
#print axioms Kasumi.GrainExchange.scatter_lower
#print axioms Kasumi.GrainExchange.scatter_angle
