import InteriorRankRoots

/-! Conversely, a vertical translation preserves all lower moments. A common root forces equality of the two sorted lists. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

theorem level_coeff (h : monicRow f-monicRow g=C a) (hk : k<n) :
    Buried.coeffs (notes f) k=Buried.coeffs (notes g) k := by
  have he := congrArg (fun p : ℝ[X] => p.coeff (n-k)) h
  simp only [coeff_sub,coeff_C,if_neg (show n-k≠0 by omega),sub_eq_zero] at he
  rw [note_coeff f hk.le,note_coeff g hk.le,he]

theorem level_power (h : monicRow f-monicRow g=C a) (k : ℕ) (hk : k<n) :
    negatives (notes f) k=negatives (notes g) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := level_coeff h hk
    by_cases hk₀ : k=0
    · subst k
      simp [negatives,testSum,notes,Function.comp_def]
    by_cases hk₁ : k=1
    · subst k
      rwa [Moment.coeff_one,Moment.coeff_one,neg_inj] at he
    have hp := at_degree (by omega : 2≤k) (fun i hi => ih i hi (hi.trans hk))
    rw [he,sub_self,mul_zero] at hp
    exact sub_eq_zero.mp (neg_eq_zero.mp hp.symm)

theorem level_moments (h : monicRow f-monicRow g=C a) : moments f=moments g := by
  funext k
  rw [←note_power,←note_power]
  exact level_power h _ k.isLt

theorem perm_monic (h : monicRow f=monicRow g) : (List.ofFn f).Perm (List.ofFn g) := by
  have hp := (perm_of_eq h).map loc
  simpa [notes,List.map_map,Function.comp_def,mirror_twice] using hp

theorem common_root (hf : Monotone f) (hg : Monotone g) (hm : moments f=moments g)
    (h : f i=g j) : f=g := by
  obtain ⟨a,ha⟩ := root_level hm
  have he := congrArg (fun p : ℝ[X] => p.eval (f i)) ha
  simp only [eval_sub,eval_C,monic_at,h,sub_zero] at he
  have hz : a=0 := by simpa [←h,monic_at] using he.symm
  rw [hz,map_zero,sub_eq_zero] at ha
  exact List.ofFn_injective (List.eq_of_perm_of_sorted (perm_monic ha) hf.ofFn_sorted hg.ofFn_sorted)

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.level_coeff
#print axioms Kasumi.InteriorRank.level_power
#print axioms Kasumi.InteriorRank.level_moments
#print axioms Kasumi.InteriorRank.perm_monic
#print axioms Kasumi.InteriorRank.common_root
