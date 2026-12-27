import GrainExchangeDeposit

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Quadratic response to an arbitrary common impulse packet. Work is
computed at the old state. Cost uses only the increments and can be
evaluated before either state is modified. -/

variable (J : Point B → V) (p : C → V)

def impulseWork := (∑ i, dot (cellVelocity a.grid u i) (p i)) -
  ∑ q, dot (siteVelocity a.body z q) (J q)
def rigidCost := ∑ b, bodyK (a.body b) (response (a.body b) (collect J b))
def fluidCost := ∑ f, freeCost a.grid a.cell p f
def exchangeCost := rigidCost a J + fluidCost a p

theorem rigid_cost_split : (∑ q, cost (nodeMass a.body q) (J q)) =
    rigidCost a J + populationGap a.body J := by
  rw [Fintype.sum_prod_type,rigidCost,populationGap,← sum_add_distrib]
  exact sum_congr rfl fun b _ => projection_decomposition (a.body b) (collect J b)

theorem rigid_cost_nn : 0 ≤ rigidCost a J := by
  unfold rigidCost
  exact sum_nonneg fun b _ => kinetic_nonnegative _ _

omit [Fintype B] in
theorem fluid_cost_nn : 0 ≤ fluidCost a p := by
  unfold fluidCost freeCost allCost
  refine sum_nonneg fun f _ => ?_
  split
  · exact div_nonneg (sq_nonneg _) (face_positive _ _ a.pos _).le
  · exact le_rfl

theorem exchange_cost_nn : 0 ≤ exchangeCost a J p :=
  add_nonneg (rigid_cost_nn a J) (fluid_cost_nn a p)

theorem total_nonnegative : 0 ≤ totalK a u z := by
  unfold totalK carrierK populationK
  exact add_nonneg
    (sum_nonneg fun f _ => mul_nonneg (face_positive _ _ a.pos _).le (sq_nonneg _))
    (sum_nonneg fun b _ => kinetic_nonnegative _ _)

theorem direct_loss (hc : Closed a.grid u) :
    dropK a u z J p = 2*impulseWork a u z J p - exchangeCost a J p := by
  have h := carrier_work a.grid a.cell u p a.pos hc
  have k := population_gain a.body z J
  rw [rigid_cost_split] at k
  rw [dropK,totalK,totalK,impulseWork,exchangeCost,fluidCost]
  linarith only [h,k]

theorem deposit_direct (hc : Closed a.grid u) (A : C → Point B → V) :
    depositLoss a u z A =
      2 * (∑ i, ∑ q, dot (cellVelocity a.grid u i - siteVelocity a.body z q) (A i q)) -
      exchangeCost a (columnSum A) (rowSum A) := by
  rw [depositLoss,direct_loss _ _ _ _ _ hc,impulseWork,deposit_work]

theorem spread_work :
    impulseWork a u z J (spread a.map J) = ∑ q, dot (misfit a u z q) (J q) := by
  rw [impulseWork,transfer_work]
  simp only [misfit,dot_sub,sum_sub_distrib]

theorem spread_cost :
    exchangeCost a J (spread a.map J) + populationGap a.body J + mixing a J + clamping a J =
      ∑ q, factor a q * cost (nodeMass a.body q) (J q) := by
  have h := cell_decomposition a.map (nodeMass a.body) a.cell (point_positive a.body) J
  rw [face_decomposition a.grid a.cell (spread a.map J) a.pos] at h
  simp only [factor,diagonal,add_mul,one_mul,sum_add_distrib]
  rw [rigid_cost_split,exchangeCost,fluidCost,mixing,clamping]
  linarith only [h]

theorem ideal_direct (hc : Closed a.grid u) :
    reduction a u z J =
      2*(∑ q, dot (misfit a u z q) (J q)) - exchangeCost a J (spread a.map J) := by
  rw [reduction,direct_loss _ _ _ _ _ hc,spread_work]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.rigid_cost_split
#print axioms Kasumi.GrainExchange.rigid_cost_nn
#print axioms Kasumi.GrainExchange.fluid_cost_nn
#print axioms Kasumi.GrainExchange.exchange_cost_nn
#print axioms Kasumi.GrainExchange.total_nonnegative
#print axioms Kasumi.GrainExchange.direct_loss
#print axioms Kasumi.GrainExchange.deposit_direct
#print axioms Kasumi.GrainExchange.spread_work
#print axioms Kasumi.GrainExchange.spread_cost
#print axioms Kasumi.GrainExchange.ideal_direct
