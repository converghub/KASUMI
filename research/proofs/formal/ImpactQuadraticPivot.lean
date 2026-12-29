import ImpactQuadraticBasis

/-! Exchange a single violated constraint against a support of size at most three. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {μ : ℝ} {b c : Basis ι} {i : ι}


def working (b : Basis ι) (i : ι) : Option (Fin 3) → ι := fun j => j.elim i (indices b)

structure Exchange (Z : ι → Row) (μ : ℝ) (b : Basis ι) (i : ι) (c : Basis ι) : Prop where
  violated : eval (Z i) b.u b.r < 0
  optimal : Optimal Z μ c
  retained : Feasible (Z ∘ working b i) c.u c.r
  support : ∀ j, indices c j ∈ range (working b i)

theorem progress (ht : 0 < t) (hz : Curvature t Z) (h : Optimal Z μ b)
    (he : Exchange Z μ b i c) : μ*b.u < μ*c.u := by
  have hf : Feasible (active Z b) c.u c.r := fun j => he.retained (some j)
  have hc := (optimal_extreme ht hz h).2 _ _ hf
  apply lt_of_le_of_ne hc
  intro hx
  have hu := mul_left_cancel₀ (left_ne_zero_of_mul h.2.ne') hx
  have hr := score_unique ht hz h hx.symm hf
  have hg : 0 ≤ eval (Z i) c.u c.r := he.retained none
  rw [←hu,hr] at hg
  exact not_lt_of_ge hg he.violated

theorem must_enter (ht : 0 < t) (hz : Curvature t Z) (h : Optimal Z μ b)
    (he : Exchange Z μ b i c) : ∃ j, indices c j = i := by
  by_contra! hh
  apply not_le_of_gt (progress ht hz h he)
  apply (optimal_extreme ht hz he.optimal).2 b.u b.r
  intro j
  obtain ⟨_|a,ha⟩ := he.support j
  · exact (hh j ha.symm).elim
  change 0 ≤ eval (Z (indices c j)) b.u b.r
  rw [← ha]
  exact h.1.feasible a

theorem pivot_exists (ht : 0 < t) (hz : Curvature t Z) (hv : Strict Z v)
    (h : Optimal Z μ b) (hi : eval (Z i) b.u b.r < 0) :
    ∃ c, Exchange Z μ b i c := by
  let g := working b i
  obtain ⟨j,hj⟩ := directed_row h
  have hc : Curvature t (Z ∘ g) := fun m => hz _
  have hs : Strict (Z ∘ g) v := by
    obtain ⟨p,hp⟩ := hv
    exact ⟨p,fun m => hp _⟩
  obtain ⟨u,r,w,hw,hm⟩ := exists_certificate ht hc hs (μ := μ) (i := some j) hj
  refine ⟨⟨u,r,reindex g w⟩,hi,optimal_local hw hm,hw.feasible,?_⟩
  intro a
  fin_cases a
  · exact ⟨w.i,rfl⟩
  · exact ⟨w.j,rfl⟩
  · exact ⟨w.k,rfl⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.progress
#print axioms Kasumi.Impact.Envelope.Quadratic.must_enter
#print axioms Kasumi.Impact.Envelope.Quadratic.pivot_exists
