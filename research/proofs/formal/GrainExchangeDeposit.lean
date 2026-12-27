import GrainExchangeBalance

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Deposits are the common currency of the two updates. The same values
are added by destination cell and by source support. This identity survives
quantization when the integer accumulator does not overflow. -/

variable {Q : Type*} [Fintype Q]
def rowSum (p : C → Q → V) (i : C) := ∑ q, p i q
def columnSum (p : C → Q → V) (q : Q) := ∑ i, p i q
def distributed (s : Stencil Q C) (J : Q → V) (i : C) (q : Q) := s.w i q • J q

omit [Fintype Q] in
theorem distributed_columns (s : Stencil Q C) (J : Q → V) :
    columnSum (distributed s J) = J := by
  funext q
  simp only [columnSum,distributed,← sum_smul,s.partition,one_smul]

theorem distributed_rows (s : Stencil Q C) (J : Q → V) :
    rowSum (distributed s J) = spread s J := rfl

omit [Fintype Q] in
theorem column_add (p e : C → Q → V) : columnSum (p+e) = columnSum p + columnSum e := by
  funext q
  simp only [columnSum,Pi.add_apply,sum_add_distrib]

omit [Fintype C] in
theorem row_add (p e : C → Q → V) : rowSum (p+e) = rowSum p + rowSum e := by
  funext i
  simp only [rowSum,Pi.add_apply,sum_add_distrib]

theorem deposit_total (p : C → Q → V) :
    ∑ q, columnSum p q = ∑ i, rowSum p i := by
  unfold columnSum rowSum
  rw [sum_comm]

theorem deposit_work (U : C → V) (S : Q → V) (p : C → Q → V) :
    (∑ i, dot (U i) (rowSum p i)) - (∑ q, dot (S q) (columnSum p q)) =
      ∑ i, ∑ q, dot (U i - S q) (p i q) := by
  simp only [rowSum,columnSum,dot_sum,dot_sub,sum_sub_distrib]
  rw [sum_comm (f:=fun q i => dot (S q) (p i q))]

theorem deposit_angle (X : C → V) (Y : Q → V) (p : C → Q → V) :
    (∑ q, cross (Y q) (columnSum p q)) - (∑ i, cross (X i) (rowSum p i)) =
      ∑ i, ∑ q, cross (Y q - X i) (p i q) := by
  simp only [rowSum,columnSum,cross_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by rw [sub_eq_iff_eq_add,← cross_la,sub_add_cancel]

variable (p : C → Point B → V)
def depositLoss := dropK a u z (columnSum p) (rowSum p)
def depositAngular (b : B → V) (x : C → V) :=
  ∑ i, ∑ q, cross (site a.body b q - x i) (p i q)

theorem deposit_conserved : linearDrift a u z (columnSum p) (rowSum p) = 0 := by
  rw [linear_drift,deposit_total,sub_self]

theorem deposit_torque (b : B → V) (x : C → V) (y : F → V)
    (hg : FaceAligned a.grid x y) :
    angularDrift a u z b y (columnSum p) (rowSum p) = depositAngular a p b x := by
  rw [angular_drift _ _ _ _ _ _ x _ hg,deposit_angle]
  rfl

theorem deposit_loss (hc : Closed a.grid u) :
    depositLoss a u z p =
    2 * (∑ i, ∑ q, dot (cellVelocity a.grid u i - siteVelocity a.body z q) (p i q)) -
      (∑ q, cost (nodeMass a.body q) (columnSum p q)) -
      (∑ i, cost (a.cell i) (rowSum p i)) +
      populationGap a.body (columnSum p) + faceGap a.grid a.cell (rowSum p) := by
  rw [depositLoss,dropK,totalK,totalK,← deposit_work]
  have h := carrier_loss a.grid a.cell u (rowSum p) a.pos hc
  have k := population_gain a.body z (columnSum p)
  linarith only [h,k]

theorem deposit_exact (J : Point B → V) :
    depositLoss a u z (distributed a.map J) = reduction a u z J := by
  rw [depositLoss,distributed_columns,distributed_rows,reduction]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.distributed_columns
#print axioms Kasumi.GrainExchange.distributed_rows
#print axioms Kasumi.GrainExchange.column_add
#print axioms Kasumi.GrainExchange.row_add
#print axioms Kasumi.GrainExchange.deposit_total
#print axioms Kasumi.GrainExchange.deposit_work
#print axioms Kasumi.GrainExchange.deposit_angle
#print axioms Kasumi.GrainExchange.deposit_conserved
#print axioms Kasumi.GrainExchange.deposit_torque
#print axioms Kasumi.GrainExchange.deposit_loss
#print axioms Kasumi.GrainExchange.deposit_exact
