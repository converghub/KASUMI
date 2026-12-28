import DeepFloorSlab

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {p q k m : ℕ} {C F D δ u v J L : ℝ} {r : Finset I → V → ℝ}
  {f : I → ℝ} {b : ℝ} {s : Book}


theorem tail (hJ : 0 < J) (hn : 4 ≤ Fintype.card I)
    (hf : ∑ i, (f i - v) = 0)
    (hb : b = -v*(q+m:ℕ))
    (hL : (∑ i, (f i-v)^2) ≤ 12*J*L) (x : ℕ) :
    Tail (q+x) f b (target v m x) J L := by
  let d := fun i => f i-v
  have hp : 0 < 4*J := by positivity
  refine ⟨fun A => (∑ i ∈ A, d i)^2/(4*J),?_,fun A ha => ⟨by positivity,?_⟩⟩
  · have he := second univ d hf (by rwa [card_univ]) (q+x)
    rw [card_univ] at he
    unfold mass at he ⊢
    rw [← sum_div,div_le_iff₀ hp,mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (by unfold d; linarith only [hL])
      (Nat.cast_nonneg _))
  have he : reading f b A = target v m x + ∑ i ∈ A, d i := by
    unfold reading target d
    rw [hb,sum_sub_distrib,sum_const,nsmul_eq_mul,ha]
    push_cast
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [add_assoc]
  apply add_le_add_left
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  have hs := sq_nonneg (|∑ i ∈ A, d i|-2*J)
  rw [sub_sq,sq_abs] at hs
  linarith only [hs]

omit [DecidableEq I] in
/-- A uniform lower bound on the mean weight of every possible remaining set,
using one cut on the sorted coefficients. -/
theorem trimmed (u t₀ : ℝ) (k : ℕ) (f : I → ℝ)
    (h : ∑ i, max 0 (t₀-f i) ≤ (t₀-u)*(Fintype.card I-k:ℕ)) :
    Remains univ f k u := by
  intro A hA ha
  rw [card_univ] at ha
  rw [show Fintype.card I-k=A.card by omega] at h
  have he : ∑ i ∈ A, (t₀-f i) ≤ (t₀-u)*A.card := calc
    _ ≤ ∑ i ∈ A, max 0 (t₀-f i) := sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => le_max_left _ _).trans h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  linarith only [he]

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.tail
#print axioms Kasumi.Grid.Deep.trimmed
