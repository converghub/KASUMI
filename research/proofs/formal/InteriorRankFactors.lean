import InteriorRankDistance

/-! Exact factorization at the three nearby coordinates. The remaining factors converge to a common mass. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable (A : Trio n) {s h : ℝ}

def localWeight (A : Trio n) (s : ℝ) (i : Fin n) :=
  if i=A.lo then 1-s else if i=A.hi then s else s*(1-s)

def part (A : Trio n) (s : ℝ) (i : Fin n) :=
  if i=A.lo then s else if i=A.hi then 1-s else if i=A.mid then 1 else 0

theorem part_three (s : ℝ) : part A s A.lo=s ∧ part A s A.mid=1 ∧ part A s A.hi=1-s := by
  have ⟨hl,hr⟩ := ordered_indices A
  simp [part,hl.ne',hr.ne,(hl.trans hr).ne']

theorem part_id (hi : group A i) (s : ℝ) : part A s i*localWeight A s i=s*(1-s) := by
  have ⟨hl,hr⟩ := ordered_indices A
  rcases hi with rfl|rfl|rfl <;> simp [part,localWeight,hl.ne',hr.ne,(hl.trans hr).ne',mul_comm]

theorem part_zero (hi : ¬ group A i) (s : ℝ) : part A s i=0 := by
  unfold group at hi
  unfold part
  split_ifs <;> tauto

theorem weight_pos (i : Fin n) (hs : s∈Ioo (0:ℝ) 1) : 0<localWeight A s i := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  unfold localWeight
  split_ifs <;> positivity

theorem local_factors (hi : group A i) (hs : s∈Ioo (0:ℝ) 1) (hh : 0<h) :
    size (packed A s h) i=h^2*localWeight A s i*distance (packed A s h) i (remotes A) := by
  have ⟨hl,hr⟩ := ordered_indices A
  have ht := hl.trans hr
  have ⟨hu,hv,hw⟩ := three_values A s h
  have ha : |packed A s h A.lo-packed A s h A.mid|=h*(1-s) := by
    rw [hu,hv,add_sub_cancel_left,abs_of_neg (mul_neg_of_pos_of_neg hh (sub_neg.mpr hs.2))]
    ring
  have hb : |packed A s h A.mid-packed A s h A.hi|=h*s := by
    rw [abs_sub_comm,hw,hv,add_sub_cancel_left,abs_of_pos (mul_pos hh hs.1)]
  have hc : |packed A s h A.lo-packed A s h A.hi|=h := by
    rw [abs_sub_comm,hu,hw,show grid A.mid+h*s-(grid A.mid+h*(s-1))=h by ring,abs_of_pos hh]
  rcases hi with rfl|rfl|rfl
  · rw [split_distance _ hl.ne ht.ne hr.ne,ha,hc,localWeight,if_pos rfl,remotes]
    ring
  · have he : ((Finset.univ.erase A.mid).erase A.lo).erase A.hi=remotes A := by
      ext j
      simp only [remotes,Finset.mem_erase]
      tauto
    rw [split_distance _ hl.ne' hr.ne ht.ne,he,abs_sub_comm _ (packed A s h A.lo),ha,hb,
      localWeight,if_neg hl.ne',if_neg hr.ne]
    ring
  have he : ((Finset.univ.erase A.hi).erase A.lo).erase A.mid=remotes A := by
    ext j
    simp only [remotes,Finset.mem_erase]
    tauto
  rw [split_distance _ ht.ne' hr.ne' hl.ne,he,abs_sub_comm _ (packed A s h A.lo),
    abs_sub_comm _ (packed A s h A.mid),hc,hb,localWeight,if_neg ht.ne',if_pos rfl]
  ring

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.part_three
#print axioms Kasumi.InteriorRank.part_id
#print axioms Kasumi.InteriorRank.part_zero
#print axioms Kasumi.InteriorRank.weight_pos
#print axioms Kasumi.InteriorRank.local_factors
