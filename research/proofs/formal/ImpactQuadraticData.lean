import ImpactQuadraticSearch
import ImpactEnvelopePulse

/-! A solution must work for every smooth reference chart compatible with the same readings. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


structure Solved (Z : ι → Row) (L H : ℝ) : Prop where
  lt : L < H
  interior : ∀ v, Strict Z v ↔ v ∈ Ioo L H
  closed : ∀ v, (∃ s, Feasible Z v s) ↔ v ∈ Icc L H

structure Complete (A : ι → Reading) (t τ σ L H : ℝ) : Prop where
  realized : ∃ F, BoundedLaw t F ∧ Reads A F
  solved : Solved (rows t τ σ A) L H
  pointwise : {u | ∃ F, BoundedLaw t F ∧ Reads A F ∧ F (pair τ σ) = u} = Ioo L H
  local_chart : ∀ f, BoundedLaw t f → Reads A f →
    Window t (pair τ σ) f (range (site ∘ A)) = Ioo L H

theorem observations (t τ σ : ℝ) (A : ι → Reading) :
    Curvature t (rows t τ σ A) := fun i => (row_sign i).le

variable [Finite ι]

theorem inside (ht : 0 < t) (hf : BoundedLaw t f) (hr : Reads A f)
    (hn : pair τ σ ∉ range (site ∘ A)) :
    u ∈ Window t (pair τ σ) f (range (site ∘ A)) ↔ Strict (rows t τ σ A) u :=
  positive_iff ht (finite_range _).isCompact hf hr hn

theorem complete (ht : 0 < t) (he : ∃ F, BoundedLaw t F ∧ Reads A F)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Solved (rows t τ σ A) L H) :
    Complete A t τ σ L H := by
  have hc : ∀ F, BoundedLaw t F → Reads A F →
      Window t (pair τ σ) F (range (site ∘ A)) = Ioo L H :=
    fun _ hF hr => Set.ext fun u => (inside ht hF hr hn).trans (h.interior u)
  refine ⟨he,h,?_,hc⟩
  ext v
  constructor
  · rintro ⟨F,hF,hr,rfl⟩
    exact (hc F hF hr).subset (window_member hF)
  obtain ⟨F,hF,hr⟩ := he
  intro hs
  obtain ⟨G,hG,hg,hv⟩ := (hc F hF hr).superset hs
  exact ⟨G,hG,reads_fits hr hg,hv⟩

theorem solution [Nonempty ι] (ht : 0 < t) (hf : BoundedLaw t f) (hr : Reads A f)
    (hn : pair τ σ ∉ range (site ∘ A)) : ∃ L H, Complete A t τ σ L H := by
  have hc := (finite_range (site ∘ A)).isCompact
  have he := range_nonempty (site ∘ A)
  have h := window_span ht hc hf hn he
  have h0 := h.subset (window_member hf)
  refine ⟨_,_,complete ht ⟨_,hf,hr⟩ hn ⟨h0.1.trans h0.2,?_,?_⟩⟩
  · intro v
    exact (inside ht hf hr hn).symm.trans (Set.ext_iff.mp h v)
  intro v
  rw [← window_closed ht hc hf hn he]
  exact exists_congr fun _ => (priced_iff hr).symm

theorem solve_table [Nonempty ι] (ht : 0 < t) (ha : FitsTable t A)
    (hn : pair τ σ ∉ range (site ∘ A)) : ∃ L H, Complete A t τ σ L H := by
  obtain ⟨F,hF,h⟩ := tight_table ht ha
  exact solution ht hF h hn

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.observations
#print axioms Kasumi.Impact.Envelope.Quadratic.inside
#print axioms Kasumi.Impact.Envelope.Quadratic.complete
#print axioms Kasumi.Impact.Envelope.Quadratic.solution
#print axioms Kasumi.Impact.Envelope.Quadratic.solve_table
