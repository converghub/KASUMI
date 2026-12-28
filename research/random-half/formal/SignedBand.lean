import Lottery
import Mathlib.Algebra.Order.BigOperators.Expect

/-! The extreme populations for a symmetric band and an absolute sum
of linear errors can be chosen binary, with nonnegative total.
No flow lift is assumed for the larger band used in this upper bound. -/
noncomputable section
namespace Kasumi.Band
open Finset
variable {V : Type} [DecidableEq V]

def signs (P : Finset V) (i : V) : ℝ := if i ∈ P then 1 else -1

theorem signs_total (T P : Finset V) :
    total T (signs P) = 2*((T ∩ P).card:ℝ) - T.card := by
  have h (i : V) : signs P i = (if i ∈ P then (2:ℝ) else 0) - 1 := by
    unfold signs
    split <;> norm_num
  unfold total
  simp_rw [h]
  rw [sum_sub_distrib, sum_ite_mem _ P (fun _ => (2:ℝ)), sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem largest (B : Finset V) (c : V → ℝ) (u : ℕ) (hu : u ≤ B.card) :
    ∃ P ⊆ B, P.card = u ∧ ∀ i ∈ P, ∀ j ∈ B, j ∉ P → c j ≤ c i := by
  obtain ⟨P,hP,hmax⟩ := (powersetCard u B).exists_max_image (fun S => ∑ i ∈ S, c i)
    (powersetCard_nonempty.mpr hu)
  obtain ⟨hp,hq⟩ := mem_powersetCard.mp hP
  refine ⟨P,hp,hq,?_⟩
  intro i hi j hj hjp
  have hmem : j ∉ P.erase i := fun h => hjp (mem_of_mem_erase h)
  have hnew : insert j (P.erase i) ∈ powersetCard u B := by
    refine mem_powersetCard.mpr ⟨insert_subset hj ((erase_subset _ _).trans hp),?_⟩
    rw [card_insert_of_not_mem hmem, card_erase_add_one hi,hq]
  have he := hmax _ hnew
  simp only [sum_insert hmem, sum_erase_eq_sub hi] at he
  linarith only [he]

private theorem positive (A : Finset V) (c r : V → ℝ) (u : ℕ)
    (hu : A.card ≤ 2*u) (hp : A.card ≤ 2*(A.filter (fun i => 0 ≤ c i)).card)
    (hr : ∀ i ∈ A, |r i| ≤ 1) (ht : total A r ≤ 2*(u:ℝ)-A.card) :
    ∃ P ⊆ A, A.card ≤ 2*P.card ∧ P.card ≤ u ∧
      (∑ i ∈ A, c i * r i) ≤ ∑ i ∈ A, c i * signs P i := by
  let B := A.filter (fun i => 0 ≤ c i)
  have hB : B ⊆ A := filter_subset ..
  have key : ∃ P ⊆ B, P.card = min u B.card ∧ ∃ t : ℝ, 0 ≤ t ∧
      (P.card = u ∨ t = 0) ∧ (∀ i ∈ P, t ≤ c i) ∧ ∀ j ∈ A, j ∉ P → c j ≤ t := by
    by_cases h : u < B.card
    · obtain ⟨P,hP,hc,hmax⟩ := largest B c u h.le
      obtain ⟨j,hj,hm⟩ := (B \ P).exists_max_image c (card_pos.mp (by
        have := card_sdiff_add_card_eq_card hP
        omega))
      obtain ⟨hjB,hjP⟩ := mem_sdiff.mp hj
      have h0 := (mem_filter.mp hjB).2
      refine ⟨P,hP,hc.trans (min_eq_left h.le).symm,c j,h0,Or.inl hc,
        fun i hi => hmax i hi j hjB hjP,?_⟩
      intro v hv hvP
      rcases le_total (c v) 0 with hneg|hpos
      · exact hneg.trans h0
      exact hm v (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,hpos⟩,hvP⟩)
    · refine ⟨B,Subset.rfl,(min_eq_right (le_of_not_gt h)).symm,0,le_rfl,Or.inr rfl,
        fun _ hi => (mem_filter.mp hi).2,?_⟩
      intro j hj hjB
      exact le_of_not_gt fun h => hjB (mem_filter.mpr ⟨hj,h.le⟩)
  obtain ⟨P,hP,hc,t,h0,hd,hin,hout⟩ := key
  have hs := hP.trans hB
  change A.card ≤ 2*B.card at hp
  refine ⟨P,hs,by omega,by omega,?_⟩
  have hl : (∑ i ∈ A, (c i - t) * r i) ≤ ∑ i ∈ A, (c i - t) * signs P i := by
    refine sum_le_sum fun i hi => ?_
    unfold signs
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hr i hi)).2 (sub_nonneg.mpr (hin i h))
    · rename_i h
      exact mul_le_mul_of_nonpos_left (abs_le.mp (hr i hi)).1 (sub_nonpos.mpr (hout i hi h))
  have hb : t * total A r ≤ t * total A (signs P) := by
    rcases hd with he|he
    · rw [signs_total,inter_eq_right.mpr hs,he]
      exact mul_le_mul_of_nonneg_left ht h0
    · rw [he,zero_mul,zero_mul]
  simp only [sub_mul,sum_sub_distrib, ← mul_sum] at hl
  unfold total at hb
  linarith only [hl,hb]

theorem support (A : Finset V) (c r : V → ℝ) (u : ℕ)
    (hu : A.card ≤ 2*u) (hr : ∀ i ∈ A, |r i| ≤ 1)
    (ht : |total A r| ≤ 2*(u:ℝ)-A.card) :
    ∃ P ⊆ A, A.card ≤ 2*P.card ∧ P.card ≤ u ∧
      (∑ i ∈ A, c i * r i) ≤ |∑ i ∈ A, c i * signs P i| := by
  by_cases hp : A.card ≤ 2*(A.filter fun i => 0 ≤ c i).card
  · obtain ⟨P,hP,hl,hh,he⟩ := positive A c r u hu hp hr (abs_le.mp ht).2
    exact ⟨P,hP,hl,hh,he.trans (le_abs_self _)⟩
  have hn : A.card ≤ 2*(A.filter fun i => 0 ≤ (-c) i).card := by
    have sub : A \ (A.filter fun i => 0 ≤ c i) ⊆ A.filter fun i => 0 ≤ (-c) i := by
      intro i hi
      obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨hi,neg_nonneg.mpr (le_of_not_ge fun h => hc (mem_filter.mpr ⟨hi,h⟩))⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (filter_subset (fun i => 0 ≤ c i) A)
    omega
  have hb : total A (-r) ≤ 2*(u:ℝ)-A.card := by
    rw [show total A (-r) = -total A r by simp [total,sum_neg_distrib]]
    exact (abs_le'.mp ht).2
  obtain ⟨P,hP,hl,hh,he⟩ := positive A (-c) (-r) u hu hn
    (fun i hi => by simpa using hr i hi) hb
  simp only [Pi.neg_apply,neg_mul, mul_neg,neg_neg,sum_neg_distrib] at he
  exact ⟨P,hP,hl,hh,he.trans (neg_le_abs _)⟩

end Kasumi.Band
#print axioms Kasumi.Band.support
