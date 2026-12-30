import ImpactArcObserverLedger
import ImpactEnvelopeIndices

/-! Finite arithmetic on measured first jets. The exact candidate rate set requires neither an unknown extension away from measured states nor the truth at the hidden state. A direct inspection there is handled separately. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {A B V : Set Plane} {a : ℝ} {v m : Models r}

def positions (r : Rig) (A : Set Plane) : (Bool ⊕ A) → Plane :=
  Sum.elim (port (pairOf r)) (fun z => z.val)
def jets (v : Models r) (A : Set Plane) := germAt v.F ∘ positions r A

def invert (r : Rig) (q : ℝ) := outletEnergy r - q / flux r
def support (j : Sample) (p : Plane) := j.u + j.d (p - j.x)

variable {ι : Type} [Fintype ι]
def ceilings (p : Plane) (R : ι → Sample) :=
  Envelope.Price.cutoffs (fun i => (R i).x 0 - p 0) (fun i => p 1 - (R i).x 1)
    (fun i => (R i).u)

def permits (p : Plane) (R : ι → Sample) (u : ℝ) :=
  ((∃ i, (R i).x = p) → ∀ i, (R i).x = p → (R i).u = u) ∧
  ((∀ i, (R i).x ≠ p) → (∀ i, support (R i) p < u) ∧ ∀ t ∈ ceilings p R, u < t)

theorem query {p : Plane} {F : Plane → ℝ} (x : ι → Plane) (hF : Envelope.Stable F)
    (hp : p ∈ positive) (hx : range x ⊆ positive) (u : ℝ) :
    u ∈ Spectrum p F (range x) ↔ permits p (germAt F ∘ x) u := by
  by_cases hn : p ∈ range x
  · obtain ⟨i,hi⟩ := hn
    constructor
    · rintro ⟨G,_,he,rfl⟩
      refine ⟨fun _ j hj => ?_,fun h => (h i hi).elim⟩
      change x j = p at hj
      change F (x j) = G p
      rw [hj]
      exact (he _ ⟨i,hi⟩).eq_of_nhds.symm
    exact fun h => ⟨F,hF,fun _ _ => .rfl,by
      have hh : F (x i) = u := h.1 ⟨i,hi⟩ i hi
      rwa [hi] at hh⟩
  rw [extract (known_stable hF hx) (fun i => hx (mem_range_self i)) hp hn]
  exact ⟨fun h => ⟨fun ht => (hn ht).elim,fun _ => h⟩,fun h =>
    h.2 (fun i hi => hn ⟨i,hi⟩)⟩

theorem sites_eq (r : Rig) (A : Set Plane) : range (positions r A) = stations r ∪ A := by
  ext z
  constructor
  · rintro ⟨i|i,rfl⟩
    · exact .inl (visible r i)
    exact .inr i.property
  rintro (⟨i,rfl⟩|hz)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr ⟨z,hz⟩,rfl⟩

theorem inverse_price (r : Rig) (q : ℝ) : price r (invert r q) = q := by
  rw [price,invert,sub_sub_cancel,mul_div_cancel₀ _ (positive_flux r).ne']

theorem measured_rates (v : Models r) {A : Set Plane} [Fintype A]
    (hs : A ⊆ positive) (q : ℝ) :
    q ∈ rates v A ↔ permits (hidden r) (jets v A) (invert r q) := by
  have hS : range (positions r A) ⊆ positive := by
    rw [sites_eq]
    exact union_subset (positive_stations r) hs
  rw [jets,←query _ v.stable (missing r).1 hS,sites_eq,rates_eq]
  exact ⟨fun ⟨x,hx,he⟩ => ((reverse_price r).injective
    (he.trans (inverse_price r q).symm)) ▸ hx,fun hq => ⟨_,hq,inverse_price r q⟩⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.query
#print axioms Kasumi.Impact.Atlas.ArcObserver.sites_eq
#print axioms Kasumi.Impact.Atlas.ArcObserver.inverse_price
#print axioms Kasumi.Impact.Atlas.ArcObserver.measured_rates
