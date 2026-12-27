import MomentRight

/-! Two level polynomials using more than N+1 distinct nodes share a stationary point off both spectra. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def nodes (S : Train a) := S.points.toFinset.image loc
def allNodes (S T : Train a) := (S.points++T.points).toFinset

theorem belongs {p : ℝ} :
    p ∈ nodes S ↔ eval p (prodP S.points)=0 := by
  simp [nodes,prod_origin]

theorem size_union (S T : Train a) :
    (allNodes S T).card=(nodes S∪nodes T).card := by
  rw [←Finset.card_image_of_injective (allNodes S T) loc_injective]
  simp [nodes,allNodes,Finset.image_union]

theorem between {P : ℝ[X]} (hd : P=derivative (prodP S.points)) (he : P≠0) :
    (nodes S).card ≤ (P.roots.toFinset \ nodes S).card + 1 := by
  apply Finset.card_le_diff_of_interleaved
  intro u hu v hv huv _
  obtain ⟨z,hz,h₁⟩ := exists_deriv_eq_zero huv (prodP S.points).continuousOn
    ((belongs.mp hu).trans (belongs.mp hv).symm)
  refine ⟨z,?_,hz⟩
  rw [Multiset.mem_toFinset,mem_roots he,IsRoot,hd,←Polynomial.deriv]
  exact h₁

theorem open_critical (hn : 0<N) (hp : Pair N S T)
    (hw : N+1<(allNodes S T).card) :
    ∃ z, eval z (derivative (prodP S.points))=0 ∧
      eval z (prodP S.points)≠0 ∧ eval z (prodP T.points)≠0 := by
  let P := derivative (prodP S.points)
  let U := P.roots.toFinset
  have h₀ : (prodP S.points).natDegree=N := (prod_degree _).trans hp.left
  have h : P≠0 := deriv_ne hn h₀
  have hl : U.card≤N-1 := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_derivative_le _).trans (by rw [h₀])))
  obtain ⟨_,hd⟩ := constant_difference hp.left hp.right hp.matches'
  have h₁ := between (S:=S) rfl h
  have h₂ := between (S:=T) (slopes hd) h
  by_contra! he
  have hg : Disjoint (U \ nodes S) (U \ nodes T) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨hv,hz'⟩ := Finset.mem_sdiff.mp hz
    have hq := (Finset.mem_sdiff.mp ht).2
    have hd' : eval z P=0 := (mem_roots h).mp (Multiset.mem_toFinset.mp hv)
    exact hq (belongs.mpr (he z hd' (fun eq => hz' (belongs.mpr eq))))
  have h₃ : (U \ nodes S).card+(U \ nodes T).card≤U.card := by
    rw [←Finset.card_union_of_disjoint hg]
    exact Finset.card_le_card (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)
  change (nodes S).card ≤ (U \ nodes S).card + 1 at h₁
  change (nodes T).card ≤ (U \ nodes T).card + 1 at h₂
  rw [size_union] at hw
  have h₄ := Finset.card_union_le (nodes S) (nodes T)
  omega

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.belongs
#print axioms Kasumi.Buried.Moment.Balanced.size_union
#print axioms Kasumi.Buried.Moment.Balanced.between
#print axioms Kasumi.Buried.Moment.Balanced.open_critical
