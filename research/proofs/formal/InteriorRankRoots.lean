import MomentNext

/-! Equal power sums through order n−1 and constant translations of the monic root polynomial. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def moments (f : Fin n → ℝ) (k : Fin n) : ℝ := ∑ i, f i ^ k.val

def notes (f : Fin n → ℝ) := (List.ofFn f).map loc

def monicRow (f : Fin n → ℝ) := prodP (notes f)

theorem mirror_twice (x : ℝ) : loc (loc x)=x := by unfold loc; ring

theorem note_count (f : Fin n → ℝ) : (notes f).length=n := by simp [notes]

theorem note_power (f : Fin n → ℝ) (k : Fin n) :
    negatives (notes f) k= moments f k := by
  rw [negatives,notes,testSum,List.map_map,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  change loc (loc (f i)) ^ k.val = _
  rw [mirror_twice]

theorem root_formula (U : List ℝ) : prodP (U.map loc)=(U.map (fun x => X-C x)).prod := by
  induction U with
  | nil => simp [prodP]
  | cons h U ih => rw [List.map_cons,prodP,mirror_twice,ih,List.map_cons,List.prod_cons]

theorem monic_product (f : Fin n → ℝ) : monicRow f=∏ i, (X-C (f i)) := by
  rw [monicRow,notes,root_formula,List.map_ofFn,List.prod_ofFn]
  rfl

theorem monic_degree (f : Fin n → ℝ) : (monicRow f).natDegree=n :=
  (prod_degree _).trans (note_count f)

theorem monic_coeff (f : Fin n → ℝ) : (monicRow f).coeff n=1 := by
  have h := (prod_monic (notes f)).coeff_natDegree
  rwa [prod_degree,note_count] at h

theorem monic_eval (f : Fin n → ℝ) (x : ℝ) :
    (monicRow f).eval x=∏ i, (x-f i) := by
  rw [monic_product,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem monic_at (f : Fin n → ℝ) (i : Fin n) : (monicRow f).eval (f i)=0 := by
  rw [monic_eval]
  exact Finset.prod_eq_zero (mem_univ i) (sub_self (f i))

theorem note_coeff (f : Fin n → ℝ) (hk : k≤n) :
    Buried.coeffs (notes f) k=(monicRow f).coeff (n-k) := by
  rw [monicRow,←reverse_coeff _ _ (by rw [note_count];exact hk),note_count]

theorem earlier_power (h : moments f=moments g) (k : ℕ) (hk : k<n) :
    negatives (notes f) k=negatives (notes g) k :=
  (note_power f ⟨k,hk⟩).trans ((congrFun h _).trans (note_power g _).symm)

theorem root_level (h : moments f=moments g) : ∃ a, monicRow f-monicRow g=C a := by
  refine ⟨_,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
    (natDegree_le_iff_coeff_eq_zero.mpr ?_))⟩
  intro k hk
  rw [coeff_sub,sub_eq_zero]
  by_cases h' : n≤k
  · exact match_top (note_count f) (note_count g) h'
  have he := earlier (earlier_power h) (n-k) (by omega)
  rwa [note_coeff f (by omega),note_coeff g (by omega),Nat.sub_sub_self (by omega)] at he

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.mirror_twice
#print axioms Kasumi.InteriorRank.note_count
#print axioms Kasumi.InteriorRank.note_power
#print axioms Kasumi.InteriorRank.root_formula
#print axioms Kasumi.InteriorRank.monic_product
#print axioms Kasumi.InteriorRank.monic_degree
#print axioms Kasumi.InteriorRank.monic_coeff
#print axioms Kasumi.InteriorRank.monic_eval
#print axioms Kasumi.InteriorRank.monic_at
#print axioms Kasumi.InteriorRank.note_coeff
#print axioms Kasumi.InteriorRank.earlier_power
#print axioms Kasumi.InteriorRank.root_level
