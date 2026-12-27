import GrainExchangeVariance

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! The same nonnegative partition of unity samples cell velocities and
spreads impulses. No lower bound on the spacing between supports is used. -/

structure Stencil (Q C : Type*) [Fintype C] where
  w : C → Q → ℝ
  nonneg : ∀ i q, 0 ≤ w i q
  partition : ∀ q, ∑ i, w i q = 1

variable {Q C : Type*} [Fintype C] [Fintype Q] (s : Stencil Q C)
variable (m : Q → ℝ) (ρ : C → ℝ)
def gather (u : C → V) (q : Q) := ∑ i, s.w i q • u i
def spread (J : Q → V) (i : C) := ∑ q, s.w i q • J q
def weights (i : C) (q : Q) := s.w i q * m q
def load (i : C) := ∑ q, weights s m i q
def crowd (q : Q) := ∑ i, s.w i q * (load s m i / ρ i)
def diagonal (q : Q) := 1 + crowd s m ρ q

omit [Fintype Q] in
theorem weight_nn (hm : ∀ q, 0 < m q) (i : C) (q : Q) :
    0 ≤ weights s m i q := mul_nonneg (s.nonneg _ _) (hm q).le

theorem load_nn (hm : ∀ q, 0 < m q) (i : C) : 0 ≤ load s m i :=
  sum_nonneg fun _ _ => weight_nn s m hm i _

theorem crowd_nn (hm : ∀ q, 0 < m q) (hρ : ∀ i, 0 < ρ i) (q : Q) :
    0 ≤ crowd s m ρ q :=
  sum_nonneg fun i _ => mul_nonneg (s.nonneg _ _) (div_nonneg (load_nn s m hm i) (hρ i).le)

theorem diagonal_one (hm : ∀ q, 0 < m q) (hρ : ∀ i, 0 < ρ i) (q : Q) :
    1 ≤ diagonal s m ρ q := le_add_of_nonneg_right (crowd_nn s m ρ hm hρ q)

theorem diagonal_positive (hm : ∀ q, 0 < m q) (hρ : ∀ i, 0 < ρ i) (q : Q) :
    0 < diagonal s m ρ q := zero_lt_one.trans_le (diagonal_one s m ρ hm hρ q)

theorem load_conserved : ∑ i, load s m i = ∑ q, m q := by
  unfold load weights
  rw [sum_comm]
  simp only [← sum_mul,s.partition,one_mul]

omit [Fintype Q] in
theorem gather_constant (x : V) (q : Q) : gather s (fun _ => x) q = x := by
  rw [gather,← sum_smul,s.partition,one_smul]

theorem transfer_work (u : C → V) (J : Q → V) :
    (∑ i, dot (u i) (spread s J i)) = ∑ q, dot (gather s u q) (J q) := by
  simp only [spread,gather,dot_sum,sum_dot,dot_smul,dot_right_smul]
  rw [sum_comm]

theorem transfer_linear (J : Q → V) : ∑ i, spread s J i = ∑ q, J q := by
  unfold spread
  rw [sum_comm]
  simp only [← sum_smul,s.partition,one_smul]

theorem transfer_angular (x : C → V) (J : Q → V) :
    (∑ i, cross (x i) (spread s J i)) =
      ∑ q, cross (gather s x q) (J q) := by
  simp only [spread,gather,cross_sum,sum_cross,cross_ls,cross_rs]
  rw [sum_comm]

def specific (J : Q → V) (q : Q) := (m q)⁻¹ • J q
def cellGapAt (J : Q → V) (i : C) :=
  vectorVariance (weights s m i) (specific m J) / ρ i
def cellGap (J : Q → V) := ∑ i, cellGapAt s m ρ J i

theorem weighted_cost {b : ℝ} (hb : 0 < b) (a : ℝ) (j : V) :
    a * b * dot (b⁻¹ • j) (b⁻¹ • j) = a * cost b j := by
  rw [dot_smul,dot_right_smul,cost]
  field_simp
  ring

theorem weighted_spread (hm : ∀ q, 0 < m q) (J : Q → V) (i : C) :
    (∑ q, weights s m i q • specific m J q) = spread s J i := by
  simp only [weights,specific,spread,smul_smul,mul_assoc,mul_inv_cancel₀ (hm _).ne',mul_one]

theorem cell_identity (hm : ∀ q, 0 < m q) (J : Q → V) (i : C) :
    cellGapAt s m ρ J i =
      (∑ q, (s.w i q * (load s m i / ρ i)) * cost (m q) (J q)) -
      cost (ρ i) (spread s J i) := by
  rw [cellGapAt,vectorVariance,weighted_spread s m hm,sub_div]
  congr 1
  rw [mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro q _
  change load s m i * (s.w i q * m q * dot ((m q)⁻¹ • J q) ((m q)⁻¹ • J q)) / ρ i = _
  rw [weighted_cost (hm q)]
  ring

theorem cell_decomposition (hm : ∀ q, 0 < m q) (J : Q → V) :
    (∑ q, crowd s m ρ q * cost (m q) (J q)) =
      (∑ i, cost (ρ i) (spread s J i)) + cellGap s m ρ J := by
  simp only [cellGap,cell_identity s m ρ hm,sum_sub_distrib,crowd,sum_mul]
  rw [sum_comm]
  abel

theorem cell_gap_nn (hm : ∀ q, 0 < m q) (hρ : ∀ i, 0 < ρ i) (J : Q → V) :
    0 ≤ cellGap s m ρ J := by
  unfold cellGap cellGapAt
  exact sum_nonneg fun i _ => div_nonneg
    (vector_variance_nn _ (weight_nn s m hm i) _) (hρ i).le

theorem cell_gap_zero (hm : ∀ q, 0 < m q) (hρ : ∀ i, 0 < ρ i) (J : Q → V) :
    cellGap s m ρ J = 0 ↔ ∀ i q r, 0 < s.w i q → 0 < s.w i r →
      specific m J q = specific m J r := by
  have nn (i : C) : 0 ≤ cellGapAt s m ρ J i :=
    div_nonneg (vector_variance_nn _ (weight_nn s m hm i) _) (hρ i).le
  rw [cellGap,sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
  simp only [mem_univ,forall_const]
  apply forall_congr'
  intro i
  rw [cellGapAt,div_eq_zero_iff,or_iff_left (hρ i).ne',vector_variance_zero _ (weight_nn s m hm i)]
  simp only [weights,mul_pos_iff_of_pos_right (hm _)]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.weight_nn
#print axioms Kasumi.GrainExchange.load_nn
#print axioms Kasumi.GrainExchange.crowd_nn
#print axioms Kasumi.GrainExchange.diagonal_one
#print axioms Kasumi.GrainExchange.diagonal_positive
#print axioms Kasumi.GrainExchange.load_conserved
#print axioms Kasumi.GrainExchange.gather_constant
#print axioms Kasumi.GrainExchange.transfer_work
#print axioms Kasumi.GrainExchange.transfer_linear
#print axioms Kasumi.GrainExchange.transfer_angular
#print axioms Kasumi.GrainExchange.weighted_cost
#print axioms Kasumi.GrainExchange.weighted_spread
#print axioms Kasumi.GrainExchange.cell_identity
#print axioms Kasumi.GrainExchange.cell_decomposition
#print axioms Kasumi.GrainExchange.cell_gap_nn
#print axioms Kasumi.GrainExchange.cell_gap_zero
