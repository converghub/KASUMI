import ImpactMeasureUniform
import ImpactMeasureIdentify

/-! One common potential, arbitrary observed germs. Only the relative complement of their closure is invisible. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Observation
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set (Dual E)} {D S : Set E} {f g : E → ℝ} {p q : E} {t : ℝ}

def hidden (D S : Set E) := D \ closure S

omit [InnerProductSpace ℝ E] in
theorem hidden_open (h : IsOpen D) : IsOpen (hidden D S) :=
  h.inter isClosed_closure.isOpen_compl

structure CompatibleLaw (t : ℝ) (K : Set (Dual E)) (D S : Set E) (f g : E → ℝ) : Prop where
  stable : ∀ p ∈ D, TightAt t K g p
  traces : ∀ p ∈ S, g =ᶠ[𝓝 p] f

theorem close_gap (hf : ∀ p ∈ D, TightAt t K f p) (hg : CompatibleLaw t K D S f g)
    (hp : p ∈ D) (hc : p ∈ closure S) : g p = f p := by
  by_contra hn
  have h := (hg.stable p hp).1.smooth.continuousAt
  have h' := (hf p hp).1.smooth.continuousAt
  obtain ⟨x,hx,hs⟩ := mem_closure_iff_nhds.mp hc _ (show {x | g x ≠ f x} ∈ 𝓝 p from
    (h.sub h').eventually (isOpen_ne.eventually_mem (sub_ne_zero.mpr hn)) |>.mono
      fun x hx => sub_ne_zero.mp hx)
  exact hx (hg.traces _ hs).eq_of_nhds

variable [FiniteDimensional ℝ E]

theorem alternatives (hK : IsOpen K) (hf : ∀ p ∈ D, TightAt t K f p)
    (hg : Probe (hidden D S) g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), CompatibleLaw t K D S f (vary f g a) := by
  filter_upwards [perturb hK hf hg.1 hg.2.1 (hg.2.2.trans fun _ h => h.1)] with a ha
  refine ⟨ha,?_⟩
  intro x hx
  have hn : x ∉ tsupport g := fun h => (hg.2.2 h).2 (subset_closure hx)
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with y hy
  simp [vary,hy]

end Kasumi.Impact.Envelope.Observation
#print axioms Kasumi.Impact.Envelope.Observation.hidden_open
#print axioms Kasumi.Impact.Envelope.Observation.close_gap
#print axioms Kasumi.Impact.Envelope.Observation.alternatives
