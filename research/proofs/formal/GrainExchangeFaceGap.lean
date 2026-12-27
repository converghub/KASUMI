import GrainExchangeFaces

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! The cell-to-face gap separates the variance on each shared face from
the velocity increment suppressed at clamped walls. -/

variable {C F : Type*} [Fintype C] [Fintype F]
variable (a : Faces C F) (ρ : C → ℝ) (p : C → V)

def faceVariance (f : F) :=
  scalarVariance (fun i => a.share i f * ρ i) (fun i => p i (a.dir f) / ρ i) /
    faceMass a ρ f
def allCost (f : F) := facePull a p f ^ 2 / faceMass a ρ f
def freeCost (f : F) := if a.free f then allCost a ρ p f else 0
def heldCost (f : F) := if a.free f then 0 else allCost a ρ p f
def faceGap := ∑ f, (faceVariance a ρ p f + heldCost a ρ p f)

theorem face_variance_nn (hρ : ∀ i, 0 < ρ i) (f : F) :
    0 ≤ faceVariance a ρ p f :=
  div_nonneg (variance_nn _ (fun i => mul_nonneg (a.nonneg i f) (hρ i).le) _)
    (face_positive a ρ hρ f).le

theorem face_variance_zero (hρ : ∀ i, 0 < ρ i) (f : F) :
    faceVariance a ρ p f = 0 ↔ ∀ i j, 0 < a.share i f → 0 < a.share j f →
      p i (a.dir f) / ρ i = p j (a.dir f) / ρ j := by
  rw [faceVariance,div_eq_zero_iff,or_iff_left (face_positive a ρ hρ f).ne',
      variance_zero _ (fun i => mul_nonneg (a.nonneg i f) (hρ i).le)]
  simp only [mul_pos_iff_of_pos_right (hρ _)]

theorem held_cost_nn (hρ : ∀ i, 0 < ρ i) (f : F) :
    0 ≤ heldCost a ρ p f := by
  unfold heldCost allCost
  split
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (face_positive a ρ hρ f).le

theorem face_gap_nn (hρ : ∀ i, 0 < ρ i) : 0 ≤ faceGap a ρ p := by
  unfold faceGap
  exact sum_nonneg fun f _ =>
    add_nonneg (face_variance_nn a ρ p hρ f) (held_cost_nn a ρ p hρ f)

theorem face_gap_zero (hρ : ∀ i, 0 < ρ i) :
    faceGap a ρ p = 0 ↔ ∀ f, (∀ i j, 0 < a.share i f → 0 < a.share j f →
      p i (a.dir f) / ρ i = p j (a.dir f) / ρ j) ∧ (a.free f = false → facePull a p f = 0) := by
  rw [faceGap,sum_eq_zero_iff_of_nonneg (fun f _ =>
    add_nonneg (face_variance_nn a ρ p hρ f) (held_cost_nn a ρ p hρ f))]
  simp only [mem_univ,forall_const]
  apply forall_congr'
  intro f
  rw [add_eq_zero_iff_of_nonneg (face_variance_nn a ρ p hρ f)
    (held_cost_nn a ρ p hρ f),face_variance_zero a ρ p hρ]
  cases h : a.free f <;>
    simp [heldCost,h,allCost,div_eq_zero_iff,(face_positive a ρ hρ f).ne']

theorem face_split (hρ : ∀ i, 0 < ρ i) (f : F) :
    (∑ i, a.share i f * (p i (a.dir f) ^ 2 / ρ i)) =
      freeCost a ρ p f + (faceVariance a ρ p f + heldCost a ρ p f) := by
  have h₁ : (∑ i, a.share i f * ρ i * (p i (a.dir f)/ρ i)^2) =
      ∑ i, a.share i f * (p i (a.dir f) ^ 2 / ρ i) := by
    refine sum_congr rfl ?_
    intro i _
    have hi := hρ i
    field_simp
    ring
  have h₂ : (∑ i, a.share i f * ρ i * (p i (a.dir f)/ρ i)) = facePull a p f := by
    unfold facePull
    refine sum_congr rfl ?_
    intro i _
    have hi := hρ i
    field_simp
    ring
  have h₃ : (∑ i, a.share i f * ρ i) = faceMass a ρ f := rfl
  rw [faceVariance,scalarVariance,h₁,h₂,h₃,sub_div,
    mul_div_cancel_left₀ _ (face_positive a ρ hρ f).ne']
  unfold freeCost heldCost allCost
  split_ifs <;> ring

theorem face_decomposition (hρ : ∀ i, 0 < ρ i) :
    (∑ i, cost (ρ i) (p i)) = (∑ f, freeCost a ρ p f) + faceGap a ρ p := by
  rw [faceGap,← sum_add_distrib]
  simp only [← face_split a ρ p hρ]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [count_axes a i (fun d => p i d ^ 2 / ρ i),cost,dot,sum_div]
  simp only [sq]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.face_variance_nn
#print axioms Kasumi.GrainExchange.face_variance_zero
#print axioms Kasumi.GrainExchange.held_cost_nn
#print axioms Kasumi.GrainExchange.face_gap_nn
#print axioms Kasumi.GrainExchange.face_gap_zero
#print axioms Kasumi.GrainExchange.face_split
#print axioms Kasumi.GrainExchange.face_decomposition
