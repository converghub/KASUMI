import FiniteWidthResponseMesh

/-! Counting real roots of the sum of the two translates rules out two sign changes in any one of the gaps. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f g : ℕ → ℝ} {w : ℝ}

theorem separate (hm : Mesh n f) (h : i<j) (hj : j<n) (hw : w<1) :
    f i < f j-w := by
  linarith only [hm _ _ h hj,hw]

theorem pair_split (hf : Split q n f) (hc : q.coeff n≠0) (hm : Mesh n f)
    (hw : 0<w) (hw' : w<1) :
    ∃ g, Split (pair q w) n g ∧ ∀ i, i<n → g i∈Ioo (f i-w) (f i) := by
  choose! g h₁ h₂ using fun i hi => pair_root hf hc hm (i:=i) hi hw hw'
  refine ⟨g,⟨(natDegree_add_le ..).trans (max_le hf.1 ?_),?_,h₂⟩,h₁⟩
  · rw [natDegree_comp,natDegree_X_add_C,mul_one];exact hf.1
  intro i j hij hj
  exact (h₁ _ (hij.trans hj)).2.trans ((separate hm hij hj hw').trans (h₁ _ hj).1)

theorem gap_unique (hm : Mesh n f) (hi : i<n) (hw : w<1) (hj : j<n)
    (hx : x∈Ioo (f i-w) (f i)) (hy : x∈Ioo (f j-w) (f j)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge (hx.2.trans (separate hm h hj hw)).le) hy.1)
  · exact h
  exact False.elim ((not_lt_of_ge (hy.2.trans (separate hm h hi hw)).le) hx.1)

theorem no_double (hf : Split q n f) (hc : q.coeff n≠0) (hm : Mesh n f)
    (hi : i<n) (hw : 0<w) (hw' : w<1)
    (hx : f i-w<x) (hxy : x<y) (hy : y<f i)
    (h₁ : (pair q w).eval x=0) (h₂ : (pair q w).eval y=0) : False := by
  obtain ⟨g,hg,hs⟩ := pair_split hf hc hm hw hw'
  have hd : (pair q w).coeff n≠0 := by
    intro he
    have ht := pair_changes hf hc hm hi hw hw'
    have hz := factored hg
    rw [he,map_zero,zero_mul] at hz
    rw [hz,eval_zero,zero_mul] at ht
    exact lt_irrefl _ ht
  obtain ⟨j,hj,hj'⟩ := no_others hg hd h₁
  obtain ⟨k,hk,hk'⟩ := no_others hg hd h₂
  have he := gap_unique hm hi hw' hj (x:=x) ⟨hx,hxy.trans hy⟩ (hj' ▸ hs _ hj)
  have he' := gap_unique hm hi hw' hk (x:=y) ⟨hx.trans hxy,hy⟩ (hk' ▸ hs _ hk)
  subst j k
  exact hxy.ne (hj'.symm.trans hk')

theorem left_nonzero (hf : Split q n f) (hc : q.coeff n≠0) (hm : Mesh n f)
    (hi : i<n) (hx : f i-1<x) (hx' : x<f i) : q.eval x≠0 := by
  intro he
  obtain ⟨j,hj,rfl⟩ := no_others hf hc he
  rcases lt_trichotomy j i with h|h|h
  · linarith only [hx,hm _ _ h hi]
  · subst i;exact lt_irrefl _ hx'
  exact not_le_of_gt (hf.2.1 _ _ h hj) hx'.le

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.separate
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pair_split
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gap_unique
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.no_double
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.left_nonzero
