import InteriorRankTranslate
import InteriorRankStrict

/-! Endpoint displacement bounds, strict in every distinct pair. No assumption on the ambient interval. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def first (hn : 3≤n) : Fin n := ⟨0,by omega⟩
def second (hn : 3≤n) : Fin n := ⟨1,by omega⟩
def travel (f g : Fin n → ℝ) (i : Fin n) := |f i-g i|

theorem first_two (hn : 3≤n) (hf : Monotone f) : ∃ U : List ℝ,
    List.ofFn f=f (first hn)::f (second hn)::U ∧ U≠[] ∧
    f (first hn)≤f (second hn) ∧ ∀ z∈U, f (second hn)≤z := by
  generalize he : List.ofFn f=L
  have hl : L.length=n := by rw [←he,List.length_ofFn]
  have hs := hf.ofFn_sorted
  rw [he] at hs
  match L with
  | [] => simp at hl; omega
  | [x] => simp at hl; omega
  | x::y::U =>
    have hx : f (first hn)=x := by
      have ht := List.getElem_ofFn (f:=f) (i:=0) (by simp;omega)
      simpa only [he,List.getElem_cons_zero,List.getElem_cons_succ] using ht.symm
    have hy : f (second hn)=y := by
      have ht := List.getElem_ofFn (f:=f) (i:=1) (by simp;omega)
      simpa only [he,List.getElem_cons_zero,List.getElem_cons_succ] using ht.symm
    rw [hx,hy]
    simp only [List.Sorted,List.pairwise_cons,List.forall_mem_cons] at hs
    exact ⟨U,rfl,by intro h;rw [h] at hl;simp at hl;omega,hs.1.1,hs.2.1⟩

theorem oriented_end (hn : 3≤n) (hf : Monotone f) (hg : Monotone g)
    (hm : moments f=moments g) (h : f (first hn)<g (first hn)) :
    g (second hn)<f (second hn) ∧ travel f g (first hn)<travel f g (second hn) := by
  obtain ⟨U,hu,hU,_,hx⟩ := first_two hn hf
  obtain ⟨V,hv,_,hy,hz⟩ := first_two hn hg
  have he := equal_chord hm (f (first hn)) (f (second hn))
  have he' := equal_chord hm (g (first hn)) (g (second hn))
  rw [hu,hv,chord_roots] at he he'
  have hb := second_crosses h hy hz he.symm
  refine ⟨hb,?_⟩
  rw [travel,travel,abs_sub_comm,abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr hb)]
  exact missing_length h hy hb hU hx he'

theorem first_strict (hn : 3≤n) (hf : Monotone f) (hg : Monotone g)
    (hm : moments f=moments g) (hne : f≠g) :
    travel f g (first hn)<travel f g (second hn) := by
  rcases lt_or_gt_of_ne (show f (first hn)≠g (first hn) from
    fun h => hne (common_root hf hg hm h)) with h|h
  · exact (oriented_end hn hf hg hm h).2
  simpa only [travel,abs_sub_comm (g _) (f _)] using (oriented_end hn hg hf hm.symm h).2

def reflected (f : Fin n → ℝ) : Fin n → ℝ := fun i => -f i.rev

theorem flip_order (hf : Monotone f) : Monotone (reflected f) :=
  fun _ _ h => neg_le_neg (hf (Fin.rev_le_rev.mpr h))

theorem flip_moments (f : Fin n → ℝ) (j : Fin n) :
    moments (reflected f) j=(-1)^j.val*moments f j := by
  rw [moments,moments]
  rw [←Equiv.sum_comp Fin.revPerm (fun i => f i ^ j.val),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (-f i.rev)^j.val=(-1)^j.val*f i.rev^j.val
  rw [←mul_pow,neg_one_mul]

theorem last_strict (hn : 3≤n) (hf : Monotone f) (hg : Monotone g)
    (hm : moments f=moments g) (hne : f≠g) :
    travel f g (first hn).rev<travel f g (second hn).rev := by
  have hp : moments (reflected f)=moments (reflected g) := by
    funext k
    rw [flip_moments,flip_moments,hm]
  have ht : reflected f≠reflected g := by
    intro h
    apply hne
    funext i
    simpa [reflected] using congrFun h i.rev
  simpa only [travel,reflected,neg_sub_neg,abs_sub_comm (g _) (f _)] using
    first_strict hn (flip_order hf) (flip_order hg) hp ht

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.first_two
#print axioms Kasumi.InteriorRank.oriented_end
#print axioms Kasumi.InteriorRank.first_strict
#print axioms Kasumi.InteriorRank.flip_order
#print axioms Kasumi.InteriorRank.flip_moments
#print axioms Kasumi.InteriorRank.last_strict
