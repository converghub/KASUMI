import ImpactQuadraticPivot

/-! Strict descent of a finite rank. Permutations and repeated rows do not create new bases. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {μ : ℝ} {b c : Basis ι} {i : ι}


open Classical

def key (b : Basis ι) := Finset.univ.image (indices b)
def triples (ι : Type*) [Fintype ι] :=
  (Finset.univ : Finset (Fin 3 → ι)).image (fun p => Finset.univ.image p)

theorem key_mono (ht : 0 < t) (hz : Curvature t Z) (h : Optimal Z μ b)
    (hc : Optimal Z μ c) (he : key b ⊆ key c) : μ*b.u ≤ μ*c.u := by
  refine (optimal_extreme ht hz h).2 c.u c.r ?_
  intro j
  have hm := he (Finset.mem_image_of_mem (indices b) (Finset.mem_univ j))
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
  change 0 ≤ eval (Z (indices b j)) c.u c.r
  rw [←hk]
  exact hc.1.feasible k

variable [Fintype ι]

def remaining (Z : ι → Row) (μ : ℝ) (b : Basis ι) :=
  (triples ι).filter fun p => ∃ c, Optimal Z μ c ∧ p = key c ∧ μ*b.u ≤ μ*c.u

theorem rank_bound :
    (remaining Z μ b).card ≤ (Fintype.card ι)^3 := by
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  simp [Fintype.card_fun]

theorem key_mem (h : Optimal Z μ b) : key b ∈ remaining Z μ b :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (indices b)),
    b,h,rfl,le_rfl⟩

theorem rank_decreases (ht : 0 < t) (hz : Curvature t Z) (h : Optimal Z μ b)
    (he : Exchange Z μ b i c) : (remaining Z μ c).card < (remaining Z μ b).card := by
  have hs := progress ht hz h he
  apply Finset.card_lt_card
  constructor
  · intro p hp
    obtain ⟨hm,a,ha,heq,hg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,a,ha,heq,hs.le.trans hg⟩
  intro hg
  obtain ⟨_,a,ha,heq,hv⟩ := Finset.mem_filter.mp (hg (key_mem h))
  exact not_le_of_gt hs (hv.trans (key_mono ht hz ha h heq.ge))

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.key_mono
#print axioms Kasumi.Impact.Envelope.Quadratic.rank_bound
#print axioms Kasumi.Impact.Envelope.Quadratic.key_mem
#print axioms Kasumi.Impact.Envelope.Quadratic.rank_decreases
