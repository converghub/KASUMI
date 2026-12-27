import InteriorRankDecision

/-! Any subset containing the strictly interior ranks preserves every symmetric decision. At zero tolerance any one rank suffices. At and above one half the sums alone suffice. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin n)}

def middle (n : ℕ) : Set (Fin n) := { i | 0 < i.val ∧ i.val+1 < n }

theorem second_inside (hn : 3≤n) :
    second hn∈middle n ∧ (second hn).rev∈middle n := by
  simp only [middle,Set.mem_setOf_eq,second,Fin.val_rev]
  omega

theorem middle_or_end (hn : 3≤n) (i : Fin n) :
    i∈middle n ∨ i=first hn ∨ i=(first hn).rev := by
  simp only [middle,Set.mem_setOf_eq,Fin.ext_iff,first,Fin.val_rev]
  omega

theorem all_widths (hn : 3≤n) (hd : 0≤d) (hs : middle n⊆S) : Retains S d := by
  intro f g hf hg _ _ hm h i
  rcases eq_or_ne f g with rfl|hne
  · simpa [travel] using mul_nonneg (by norm_num : (0:ℝ)≤2) hd
  rcases middle_or_end hn i with hi|rfl|rfl
  · exact h _ (hs hi)
  · exact (first_strict hn hf hg hm hne).le.trans (h _ (hs (second_inside hn).1))
  exact (last_strict hn hf hg hm hne).le.trans (h _ (hs (second_inside hn).2))

theorem discard_ends {Y : Type*} (hn : 3≤n) (hd : 0≤d) {A : (Fin n → ℝ) → Y → Prop}
    (ha : SymmetricGoal A) : Raw d A ↔ Reduced (middle n) d A :=
  decision hd (all_widths hn hd Subset.rfl) ha

theorem zero_width (hs : S.Nonempty) : Retains S 0 := by
  intro f g hf hg _ _ hm h i
  obtain ⟨j,hj⟩ := hs
  have he := h j hj
  simp only [travel,mul_zero,abs_nonpos_iff,sub_eq_zero] at he
  rw [common_root hf hg hm he]
  simp [travel]

theorem wide (S : Set (Fin n)) (hd : 1/2≤d) : Retains S d := by
  intro f g _ _ hx hy _ _ i
  rw [travel,abs_le]
  constructor <;> linarith only [hd,(hx i).1,(hx i).2,(hy i).1,(hy i).2]

theorem retains_mono {T : Set (Fin n)} (h : Retains S d) (hs : S⊆T) : Retains T d :=
  fun f g hf hg hx hy hm he => h f g hf hg hx hy hm (fun i hi => he i (hs hi))

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.second_inside
#print axioms Kasumi.InteriorRank.middle_or_end
#print axioms Kasumi.InteriorRank.all_widths
#print axioms Kasumi.InteriorRank.discard_ends
#print axioms Kasumi.InteriorRank.zero_width
#print axioms Kasumi.InteriorRank.wide
#print axioms Kasumi.InteriorRank.retains_mono
