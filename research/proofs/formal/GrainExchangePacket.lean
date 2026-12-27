import GrainExchangeDeposit

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Split the costs by the actual destination packets. This does not
require the rounded impulse to be proportional to its stencil weight.
The condition on zero entries prevents division-by-zero artefacts. -/

variable {I : Type*} [Fintype I]

theorem packet_variance (m : ℝ) (w : I → ℝ) (v : I → V)
    (h : ∀ i, w i = 0 → v i = 0) :
    vectorVariance w (specific w v) / m =
      ((∑ i, w i) / m) * (∑ i, cost (w i) (v i)) - cost m (∑ i, v i) := by
  have h₁ (i : I) : w i • specific w v i = v i := by
    by_cases hi : w i=0
    · rw [hi,zero_smul,h i hi]
    · rw [specific,smul_smul,mul_inv_cancel₀ hi,one_smul]
  have h₂ (i : I) : w i * dot (specific w v i) (specific w v i) = cost (w i) (v i) := by
    rw [← dot_smul,h₁,specific,dot_right_smul,cost,div_eq_mul_inv,mul_comm]
  simp only [vectorVariance,h₁,h₂,sub_div]
  rw [div_mul_eq_mul_div]
  rfl

variable (A : C → Point B → V) (r : C → ℝ)
def Supp := ∀ i q, a.map.w i q = 0 → A i q = 0
def Covers := ∀ i, load a.map (nodeMass a.body) i ≤ r i

def edgeMass := weights a.map (nodeMass a.body)
def edgeCost (i : C) (q : Point B) := cost (edgeMass a i q) (A i q)

def markerVariance (q : Point B) :=
  vectorVariance (fun i => edgeMass a i q)
    (specific (fun i => edgeMass a i q) (fun i => A i q)) / nodeMass a.body q

def depositVariance (i : C) :=
  vectorVariance (edgeMass a i) (specific (edgeMass a i) (A i)) / a.cell i

def loadSurplus (i : C) :=
  ((r i - load a.map (nodeMass a.body) i) / a.cell i) * (∑ q, edgeCost a A i q)

omit [Fintype B] in
theorem edge_mass_nn (i : C) (q : Point B) : 0 ≤ edgeMass a i q :=
  mul_nonneg (a.map.nonneg _ _) (point_positive _ _).le

omit [Fintype B] in
theorem edge_mass_sum (q : Point B) : ∑ i, edgeMass a i q = nodeMass a.body q := by
  simp only [edgeMass,weights,← sum_mul,a.map.partition,one_mul]

omit [Fintype B] in
theorem edge_supported (h : Supp a A) (i : C) (q : Point B) :
    edgeMass a i q = 0 → A i q = 0 := by
  rw [edgeMass,weights,mul_eq_zero,or_iff_left (point_positive _ _).ne']
  exact h _ _

omit [Fintype B] in
theorem edge_nn (i : C) (q : Point B) : 0 ≤ edgeCost a A i q :=
  cost_nonnegative (edge_mass_nn _ _ _) _

omit [Fintype B] in
theorem marker_variance_nn (q : Point B) : 0 ≤ markerVariance a A q :=
  div_nonneg (vector_variance_nn _ (fun i => edge_mass_nn a i q) _)
    (point_positive a.body q).le

theorem deposit_variance_nn (i : C) : 0 ≤ depositVariance a A i :=
  div_nonneg (vector_variance_nn _ (edge_mass_nn a i) _) (a.pos i).le

theorem load_surplus_nn (hr : Covers a r) (i : C) : 0 ≤ loadSurplus a A r i :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr (hr _)) (a.pos _).le)
    (sum_nonneg fun q _ => edge_nn _ _ _ q)

omit [Fintype B] in
theorem marker_variance (h : Supp a A) (q : Point B) :
    markerVariance a A q = (∑ i, edgeCost a A i q) - cost (nodeMass a.body q) (columnSum A q) := by
  rw [markerVariance,packet_variance _ _ _ (fun i => edge_supported _ _ h i q),
    edge_mass_sum,div_self (point_positive _ _).ne',one_mul]
  rfl

theorem deposit_variance (h : Supp a A) (i : C) :
    depositVariance a A i =
      (load a.map (nodeMass a.body) i / a.cell i) * (∑ q, edgeCost a A i q) -
      cost (a.cell i) (rowSum A i) := by
  rw [depositVariance,packet_variance _ _ _ (edge_supported _ _ h i)]
  rfl

theorem covered_variance (h : Supp a A) (i : C) :
    depositVariance a A i + loadSurplus a A r i =
      (r i / a.cell i) * (∑ q, edgeCost a A i q) - cost (a.cell i) (rowSum A i) := by
  rw [deposit_variance _ _ h,loadSurplus]
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.packet_variance
#print axioms Kasumi.GrainExchange.edge_mass_nn
#print axioms Kasumi.GrainExchange.edge_mass_sum
#print axioms Kasumi.GrainExchange.edge_supported
#print axioms Kasumi.GrainExchange.edge_nn
#print axioms Kasumi.GrainExchange.marker_variance_nn
#print axioms Kasumi.GrainExchange.deposit_variance_nn
#print axioms Kasumi.GrainExchange.load_surplus_nn
#print axioms Kasumi.GrainExchange.marker_variance
#print axioms Kasumi.GrainExchange.deposit_variance
#print axioms Kasumi.GrainExchange.covered_variance
