import InteriorRankRoots

/-! Sorting and power sums are permutation invariant. The same implementation serves exact rational data. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

section Sorting
variable {K : Type}

def row (L : List K) (h : L.length=n) (i : Fin n) := L.get (Fin.cast h.symm i)

theorem row_exact (L : List K) (h : L.length=n) : List.ofFn (row L h)=L := by
  subst n
  exact List.ofFn_get _

variable [LinearOrder K]

def ordered (f : Fin n → K) := row ((List.ofFn f).mergeSort (fun x y => decide (x≤y)))
  (n:=n) (by simp)

theorem ordered_list (f : Fin n → K) : (List.ofFn (ordered f)).Perm (List.ofFn f) := by
  rw [ordered,row_exact]
  exact List.mergeSort_perm _ _

theorem ordered_mono (f : Fin n → K) : Monotone (ordered f) := by
  rw [←List.sorted_le_ofFn_iff,ordered,row_exact]
  let cmp := fun a b : K => decide (a≤b)
  have ht : ∀ x y z, cmp x y=true → cmp y z=true → cmp x z=true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have ht' : ∀ x y, (cmp x y || cmp y x)=true := by
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using (le_total (α:=K))
  simpa only [cmp,decide_eq_true_eq] using List.sorted_mergeSort ht ht' (List.ofFn f)

theorem ordered_unique {f g : Fin n → K} (hf : Monotone f) (h : (List.ofFn f).Perm (List.ofFn g)) :
    ordered g=f :=
  List.ofFn_injective (List.eq_of_perm_of_sorted ((ordered_list g).trans h.symm)
    (ordered_mono g).ofFn_sorted hf.ofFn_sorted)

theorem ordered_self {f : Fin n → K} (hf : Monotone f) : ordered f=f :=
  ordered_unique hf (List.Perm.refl _)

theorem ordered_perm {f g : Fin n → K} (hp : (List.ofFn f).Perm (List.ofFn g)) :
    ordered f=ordered g :=
  ordered_unique (ordered_mono g) ((ordered_list g).trans hp.symm)

end Sorting

def Boxed (f : Fin n → ℝ) := ∀ i, f i∈Icc (0:ℝ) 1

theorem in_order (hf : Boxed f) : Boxed (ordered f) := by
  intro i
  have hu := (ordered_list f).mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hu
  rw [←hj]
  exact hf j

theorem same_moments (hp : (List.ofFn f).Perm (List.ofFn g)) : moments f=moments g := by
  funext i
  have he := (hp.map (fun x => x ^ i.val)).sum_eq
  rwa [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn] at he

theorem ordered_moments (f : Fin n → ℝ) : moments (ordered f)=moments f := same_moments (ordered_list f)

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.row_exact
#print axioms Kasumi.InteriorRank.ordered_list
#print axioms Kasumi.InteriorRank.ordered_mono
#print axioms Kasumi.InteriorRank.ordered_unique
#print axioms Kasumi.InteriorRank.ordered_self
#print axioms Kasumi.InteriorRank.ordered_perm
#print axioms Kasumi.InteriorRank.in_order
#print axioms Kasumi.InteriorRank.same_moments
#print axioms Kasumi.InteriorRank.ordered_moments
