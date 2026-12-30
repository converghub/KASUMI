import ImpactEnvelopeCompact
import ImpactEnvelopeJet

/-! Prescribing one more law, or a first jet, off an entire compact calibration set. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {S C : Set E}


theorem germ_congr (h : Germ K f p) (he : g =ᶠ[𝓝 p] f) : Germ K g p := by
  filter_upwards [h,he.eventuallyEq_nhds] with z hz hez
  exact local_congr hz hez

theorem transfer_lt {F : E → ℝ} {x y : E} (hx : F =ᶠ[𝓝 x] f) (hy : F =ᶠ[𝓝 y] g)
    (h : tangent f x y < g y) : tangent F x y < F y := by
  rw [tangent_congr hx,hy.eq_of_nhds]
  exact h

theorem bridge [ProperSpace E] (ho : IsOpen K) (hk : Convex ℝ K)
    (hs : IsCompact S) (hc : IsCompact C) (hn : (S ∪ C).Nonempty) (hd : Disjoint S C)
    (hf : Compatible K f S) (hg : Compatible K g C)
    (h : ∀ x ∈ S, ∀ y ∈ C, tangent f x y < g y ∧ tangent g y x < f x) :
    ∃ F, Good K F ∧ (∀ x ∈ S, F =ᶠ[𝓝 x] f) ∧ ∀ y ∈ C, F =ᶠ[𝓝 y] g := by
  classical
  obtain ⟨U,V,hu,hv,hU,hV,hd'⟩ := normal_separation hs.isClosed hc.isClosed hd
  let G := fun z => if z ∈ U then f z else g z
  have l : ∀ x ∈ S, G =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [hu.mem_nhds (hU hx)] with y hy
    exact if_pos hy
  have r : ∀ x ∈ C, G =ᶠ[𝓝 x] g := by
    intro x hx
    filter_upwards [hv.mem_nhds (hV hx)] with y hy
    exact if_neg (fun he => Set.disjoint_left.mp hd' he hy)
  have hG : Compatible K G (S ∪ C) := by
    constructor
    · rintro x (hx|hx)
      · exact germ_congr (hf.1 _ hx) (l _ hx)
      · exact germ_congr (hg.1 _ hx) (r _ hx)
    · rintro x (hx|hx) y (hy|hy) he
      · exact transfer_lt (l _ hx) (l _ hy) (hf.2 x hx y hy he)
      · exact transfer_lt (l _ hx) (r _ hy) (h x hx y hy).1
      · exact transfer_lt (r _ hx) (l _ hy) (h y hy x hx).2
      · exact transfer_lt (r _ hx) (r _ hy) (hg.2 x hx y hy he)
  obtain ⟨F,hF,he⟩ := compact_extension ho hk (hs.union hc) hn hG
  exact ⟨F,hF,fun x hx => (he _ (Or.inl hx)).trans (l x hx),
    fun x hx => (he _ (Or.inr hx)).trans (r x hx)⟩

theorem extra_jet [ProperSpace E] (ho : IsOpen K) (hk : Convex ℝ K)
    (hs : IsCompact S) (hf : Compatible K f S) (hp : p ∉ S) {u : ℝ}
    {L : Dual E} (hL : L ∈ K)
    (h : ∀ x ∈ S, tangent f x p < u ∧ u + L (x-p) < f x) :
    ∃ F, Good K F ∧ (∀ x ∈ S, F =ᶠ[𝓝 x] f) ∧ F p = u ∧ fderiv ℝ F p = L := by
  obtain ⟨g,hg,hgp,hgd⟩ := jet ho p u hL
  have hd : Disjoint S {p} := disjoint_singleton_right.mpr hp
  have hc : Compatible K g {p} :=
    compatible_of_matches hg (fun _ _ => EventuallyEq.rfl)
  have hl : ∀ x ∈ S, ∀ y ∈ ({p} : Set E), tangent f x y < g y ∧ tangent g y x < f x := by
    rintro x hx y (rfl : y = p)
    simpa only [tangent,hgp,hgd] using h x hx
  obtain ⟨F,hF,hS,hC⟩ := bridge ho hk hs isCompact_singleton
    ⟨p,Or.inr rfl⟩ hd hf hc hl
  have eq := hC p rfl
  exact ⟨F,hF,hS,eq.eq_of_nhds.trans hgp,eq.fderiv_eq.trans hgd⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.germ_congr
#print axioms Kasumi.Impact.Envelope.transfer_lt
#print axioms Kasumi.Impact.Envelope.bridge
#print axioms Kasumi.Impact.Envelope.extra_jet
