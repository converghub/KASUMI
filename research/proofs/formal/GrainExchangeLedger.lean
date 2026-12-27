import GrainExchangeFluid
import GrainExchangePopulation

/-! One simultaneous exchange at fixed positions, masses and orientations.
The two argument arrays are separated so that the ledger can account for
exactly accumulated, independently rounded cell deposits as well. -/
noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

structure Exchange (B C F : Type*) [Fintype C] [Fintype F] where
  body : B → Grain
  cell : C → ℝ
  grid : Faces C F
  map : Stencil (Point B) C
  pos : ∀ i, 0 < cell i

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)
variable (J : Point B → V) (p : C → V)

def misfit (q : Point B) :=
  gather a.map (cellVelocity a.grid u) q - siteVelocity a.body z q

def factor := diagonal a.map (nodeMass a.body) a.cell

def totalK := carrierK a.grid a.cell u + populationK a.body z
def dropK := totalK a u z - totalK a (faceNext a.grid a.cell u p) (grainNext a.body z J)
def reduction := dropK a u z J (spread a.map J)

def localBudget (q : Point B) :=
  2 * dot (misfit a u z q) (J q) - factor a q * cost (nodeMass a.body q) (J q)
def budget := ∑ q, localBudget a u z J q
def mixing := cellGap a.map (nodeMass a.body) a.cell J
def clamping := faceGap a.grid a.cell (spread a.map J)
def missingWork := 2 * (∑ i, dot (cellVelocity a.grid u i) (p i - spread a.map J i)) -
  ∑ i, (cost (a.cell i) (p i) - cost (a.cell i) (spread a.map J i))

theorem factor_ge (q : Point B) : 1 ≤ factor a q :=
  diagonal_one a.map (nodeMass a.body) a.cell (point_positive a.body) a.pos q

theorem factor_pos (q : Point B) : 0 < factor a q := zero_lt_one.trans_le (factor_ge _ _)

theorem split_nn : 0 ≤ populationGap a.body J ∧ 0 ≤ mixing a J ∧ 0 ≤ clamping a J :=
  ⟨population_gap_nn _ _,cell_gap_nn _ _ _ (point_positive _) a.pos _,face_gap_nn _ _ _ a.pos⟩

theorem budget_identity :
    budget a u z J =
      2 * ((∑ i, dot (cellVelocity a.grid u i) (spread a.map J i)) -
            ∑ q, dot (siteVelocity a.body z q) (J q)) -
      (∑ q, cost (nodeMass a.body q) (J q)) -
      ((∑ i, cost (a.cell i) (spread a.map J i)) + mixing a J) := by
  rw [transfer_work,mixing,← cell_decomposition _ _ _ (point_positive _)]
  simp only [budget,localBudget,misfit,dot_sub,factor,diagonal,add_mul,one_mul,
    sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem separate_impulses (hc : Closed a.grid u) :
    dropK a u z J p =
      budget a u z J + populationGap a.body J + mixing a J +
      faceGap a.grid a.cell p + missingWork a u J p := by
  have h := carrier_loss a.grid a.cell u p a.pos hc
  have k := population_gain a.body z J
  rw [dropK,totalK,totalK,budget_identity]
  simp only [missingWork,dot_right_sub,sum_sub_distrib]
  linarith only [h,k]

theorem exact_ledger (hc : Closed a.grid u) :
    reduction a u z J =
      budget a u z J + populationGap a.body J + mixing a J + clamping a J := by
  rw [reduction,separate_impulses _ _ _ _ _ hc,clamping]
  simp [missingWork,dot_zero_vec]

theorem arbitrary_lower (hc : Closed a.grid u) :
    budget a u z J ≤ reduction a u z J := by
  rw [exact_ledger _ _ _ _ hc]
  obtain ⟨h₁,h₂,h₃⟩ := split_nn a J
  linarith only [h₁,h₂,h₃]

theorem equal_budget (hc : Closed a.grid u) :
    reduction a u z J = budget a u z J ↔
      populationGap a.body J = 0 ∧ mixing a J = 0 ∧ clamping a J = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := split_nn a J
  rw [exact_ledger _ _ _ _ hc,add_assoc,add_assoc,add_eq_left,
    add_eq_zero_iff_of_nonneg h₁ (add_nonneg h₂ h₃),
    add_eq_zero_iff_of_nonneg h₂ h₃]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.factor_ge
#print axioms Kasumi.GrainExchange.factor_pos
#print axioms Kasumi.GrainExchange.split_nn
#print axioms Kasumi.GrainExchange.budget_identity
#print axioms Kasumi.GrainExchange.separate_impulses
#print axioms Kasumi.GrainExchange.exact_ledger
#print axioms Kasumi.GrainExchange.arbitrary_lower
#print axioms Kasumi.GrainExchange.equal_budget
