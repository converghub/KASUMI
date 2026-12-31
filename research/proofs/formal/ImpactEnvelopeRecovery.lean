import ImpactEnvelopeBatch
import ImpactEnvelopeHidden

/-! All attainable values at an unmeasured thermodynamic state. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {u : ℝ}

def Fits (f F : Plane → ℝ) (S : Set Plane) := ∀ y ∈ S, F =ᶠ[𝓝 y] f

def Above (p : Plane) (f : Plane → ℝ) (S : Set Plane) (u : ℝ) :=
  ∀ y ∈ S, tangent f y p < u

def Spectrum (p : Plane) (f : Plane → ℝ) (S : Set Plane) :=
  {u | ∃ F, Stable F ∧ Fits f F S ∧ F p = u}

theorem compatible_cont (hf : Compatible cone f S) : ContinuousOn f S :=
  fun y hy => (hf.1 y hy).self_of_nhds.smooth.continuousAt.continuousWithinAt

theorem known_stable (hf : Stable f) (hs : S ⊆ positive) : Compatible cone f S := by
  refine ⟨fun y hy => ?_,fun x hx y hy hne =>
    strict_support positive_convex hf (hs hx) (hs hy) hne⟩
  filter_upwards [positive_open.mem_nhds (hs hy)] with x hx
  exact hf x hx

theorem sampled_bounds {D : Set Plane} (hd : Convex ℝ D)
    (hs : S ⊆ D) (hD : p ∈ D) (hn : p ∉ S) (hf : ∀ y ∈ D, GoodAt cone F y)
    (he : Fits f F S) : Above p f S (F p) ∧ Direct p f S (F p) := by
  have hne : ∀ y ∈ S, y ≠ p := fun y hy e => hn (e ▸ hy)
  obtain ⟨P,T,hP,hT,hg⟩ := cone_ex (hf p hD).gradient
  constructor
  · intro y hy
    rw [←tangent_congr (he y hy)]
    exact strict_support hd hf (hs hy) hD (hne y hy)
  · refine ⟨P,T,hP,hT,fun y hy => ?_⟩
    rw [←hg,←(he y hy).eq_of_nhds]
    exact strict_support hd hf hD (hs hy) (hne y hy).symm

theorem stable_both (hc : IsCompact S) (hf : Compatible cone f S) (hn : p ∉ S)
    (hb : Above p f S u) (hu : Direct p f S u) :
    ∃ F, Good cone F ∧ Fits f F S ∧ F p = u := by
  obtain ⟨P,T,hP,hT,h⟩ := hu
  obtain ⟨G,hG,he,hv,_⟩ := extra_jet cone_open cone_convex hc hf hn
    ((slope_mem P T).mpr ⟨hP,hT⟩) (u := u) (fun x hx => ⟨hb x hx,h x hx⟩)
  exact ⟨G,hG,he,hv⟩

theorem spectrum_direct (hc : IsCompact S) (hf : Compatible cone f S)
    (hs : S ⊆ positive) (hp : p ∈ positive) (hn : p ∉ S) :
    u ∈ Spectrum p f S ↔ Above p f S u ∧ Direct p f S u := by
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    exact sampled_bounds positive_convex hs hp hn hF he
  · rintro ⟨hb,hu⟩
    obtain ⟨F,hF,he,hu'⟩ := stable_both hc hf hn hb hu
    exact ⟨F,fun y _ => hF y,he,hu'⟩

theorem spectrum_iff (hc : IsCompact S) (hf : Compatible cone f S)
    (hs : S ⊆ positive) (hp : p ∈ positive) (hn : p ∉ S) :
    u ∈ Spectrum p f S ↔ Above p f S u ∧ Upper p f S u := by
  rw [spectrum_direct hc hf hs hp hn,direct_iff hc (compatible_cont hf)]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.compatible_cont
#print axioms Kasumi.Impact.Envelope.known_stable
#print axioms Kasumi.Impact.Envelope.sampled_bounds
#print axioms Kasumi.Impact.Envelope.stable_both
#print axioms Kasumi.Impact.Envelope.spectrum_direct
#print axioms Kasumi.Impact.Envelope.spectrum_iff
