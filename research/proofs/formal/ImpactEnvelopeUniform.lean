import ImpactEnvelopeFinite
import ImpactDual

/-! A uniform strictly feasible margin for the compact family of all triples. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


abbrev Quote := ℝ × ℝ

def prices (δ : ℝ) := Icc δ δ⁻¹ ×ˢ Icc δ δ⁻¹

theorem smaller_box {δ ε : ℝ} (hδ : 0 < δ) (he : δ ≤ ε) :
    prices ε ⊆ prices δ := by
  have h : Icc ε ε⁻¹ ⊆ Icc δ δ⁻¹ :=
    Icc_subset_Icc he (by simpa only [one_div] using one_div_le_one_div_of_le hδ he)
  exact Set.prod_mono h h

variable {ι : Type*}
def triple (r : ι → Quote → ℝ) (δ : Ioi (0 : ℝ)) : Set (Fin 3 → ι) :=
  {x | ∃ p ∈ prices δ, ∀ j, (δ : ℝ) < r (x j) p}

variable {r : ι → Quote → ℝ}

theorem strict_triple {x : Fin 3 → ι} {p : Quote} (hP : 0 < p.1) (hT : 0 < p.2)
    (h : ∀ i, 0 < r (x i) p) : ∃ δ, x ∈ triple r δ := by
  have ha : ∀ᶠ a : ℝ in 𝓝 0, ∀ j, a < r (x j) p :=
    eventually_all.mpr fun j => eventually_lt_nhds (h j)
  have hD : 0 < min (min p.1 p.2) (min p.1⁻¹ p.2⁻¹) := by positivity
  obtain ⟨a,ha0,he,hb⟩ := choose_small ha hD
  simp only [lt_min_iff] at hb
  exact ⟨⟨a,ha0⟩,p,⟨⟨hb.1.1.le,(le_inv_comm₀ hP ha0).mpr hb.2.1.le⟩,
    ⟨hb.1.2.le,(le_inv_comm₀ hT ha0).mpr hb.2.2.le⟩⟩,he⟩

theorem triple_directed (r : ι → Quote → ℝ) :
    Directed (fun s t => s ⊆ t) (triple r) := by
  have h {a b : Ioi (0 : ℝ)} (hab : a ≤ b) : triple r b ⊆ triple r a := by
    rintro x ⟨p,hp,he⟩
    exact ⟨p,smaller_box a.property hab hp,fun i => lt_of_le_of_lt hab (he i)⟩
  exact fun a b => ⟨min a b,h (min_le_left _ _),h (min_le_right _ _)⟩

variable [TopologicalSpace ι]

theorem triple_open (hr : ∀ p, Continuous (fun i => r i p))
    (δ : Ioi (0 : ℝ)) : IsOpen (triple r δ) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨p,hp,h⟩
  have hs : ∀ᶠ y in 𝓝 x, ∀ j : Fin 3, (δ : ℝ) < r (y j) p :=
    eventually_all.mpr fun j =>
      ((hr p).comp (continuous_apply j)).continuousAt.eventually (lt_mem_nhds (h j))
  exact hs.mono fun _ he => ⟨p,hp,he⟩

theorem triple_margin [CompactSpace ι] (hr : ∀ p, Continuous (fun i => r i p))
    (h : ∀ x : Fin 3 → ι, ∃ p : Quote, 0 < p.1 ∧ 0 < p.2 ∧ ∀ i, 0 < r (x i) p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 3 → ι, ∃ p ∈ prices δ, ∀ i, δ < r (x i) p := by
  have hc : univ ⊆ ⋃ δ, triple r δ := by
    intro x _
    obtain ⟨p,ha,hb,he⟩ := h x
    exact mem_iUnion.mpr (strict_triple ha hb he)
  obtain ⟨δ,hδ⟩ := isCompact_univ.elim_directed_cover (triple r)
    (triple_open hr) hc (triple_directed r)
  exact ⟨δ,δ.property,fun x => hδ (mem_univ x)⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.smaller_box
#print axioms Kasumi.Impact.Envelope.strict_triple
#print axioms Kasumi.Impact.Envelope.triple_directed
#print axioms Kasumi.Impact.Envelope.triple_open
#print axioms Kasumi.Impact.Envelope.triple_margin
