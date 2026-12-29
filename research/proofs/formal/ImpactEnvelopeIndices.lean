import ImpactEnvelopeFour
import ImpactPrice

/-! The observation tests as explicit planar determinants on finite data. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {u : ℝ}


variable {ι : Type*} [Fintype ι] {x : ι → Plane}

def caps (x : ι → Plane) (p : Plane) (f : Plane → ℝ) :=
  Price.cutoffs (fun i => x i 0 - p 0) (fun i => p 1 - x i 1) (f ∘ x)

theorem computed_upper :
    Direct p f (range x) u ↔ ∀ r ∈ caps x p f, u < r := by
  unfold caps
  rw [←Price.threshold_iff]
  constructor
  · rintro ⟨P,T,hP,hT,h⟩
    exact ⟨P,T,hP,hT,fun i => (difference _ P T).mp (h _ (mem_range_self i))⟩
  · rintro ⟨P,T,hP,hT,h⟩
    refine ⟨P,T,hP,hT,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (difference _ _ _).mpr (h i)

theorem extract (hf : Compatible cone f (range x)) (hs : ∀ i, x i ∈ positive)
    (hp : p ∈ positive) (hn : p ∉ range x) :
    u ∈ Spectrum p f (range x) ↔
    (∀ i, tangent f (x i) p < u) ∧ ∀ r ∈ caps x p f, u < r := by
  rw [spectrum_direct (Set.finite_range x).isCompact hf (range_subset_iff.mpr hs)
    hp hn,computed_upper]
  simp [Above]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.computed_upper
#print axioms Kasumi.Impact.Envelope.extract
