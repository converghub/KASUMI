import ImpactArcObserverSpectrum

/-! Sharp heat rates for the physical solid shock. Missing any of three upper-energy constraints extends the lower rate by one eighth of the half-width. Missing the remaining constraint extends the upper rate by one quarter. -/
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

def width (r : Rig) (a : ℝ) := flux r * radius a
def band (v : Models r) (a : ℝ) :=
  Ioo (Rail.Stability.heat v - width r a) (Rail.Stability.heat v + width r a)
def excursion (v : Models r) (a : ℝ) (i : Four.Site) :=
  Rail.Stability.heat v + (if i = .D then 5/4 else -(9/8)) * width r a

theorem width_pos (r : Rig) (ha : 0 < a) : 0 < width r a :=
  mul_pos (positive_flux r) (by unfold radius; positivity)

theorem target_away (r : Rig) (ha : 0 < a) :
    hidden r ∉ targets (hidden r) a := unobserved _ ha

theorem trial_price (v : Models r) (a : ℝ) {i : Four.Site} (hi : i ∈ Four.probes) :
    price r (value (germAt v.F (hidden r)) a (Four.trial i).U) = excursion v a i := by
  rw [excursion,←from_energy v]
  rcases hi with (rfl|rfl|rfl|rfl) <;>
    simp [value,germAt,Four.trial,mid,price,width,radius] <;> ring

variable (H : Ready v.F (hidden r) (stations r ∪ A) V a)
  (I : Installed v.F (hidden r) (stations r ∪ A) a m.F)
include H I

theorem band_exact (hb : B ⊆ stations r ∪ A ∪ targets (hidden r) a)
    (ht : targets (hidden r) a ⊆ B) : rates m B = band v a := by
  have hsub : stations r ∪ B ⊆ stations r ∪ A ∪ targets (hidden r) a :=
    union_subset (subset_union_left.trans subset_union_left) hb
  rw [rates_eq,full_interval H I hsub (ht.trans subset_union_right),price_interval,
    band,←from_energy v]
  unfold price width
  ring_nf

theorem band_missed (hb : B ⊆ stations r ∪ A ∪ targets (hidden r) a)
    {i : Four.Site} (hi : i ∈ Four.probes) (hm : probeAt (hidden r) a i ∉ B) :
    excursion v a i ∈ rates m B \ band v a := by
  have hsub : stations r ∪ B ⊆ stations r ∪ A ∪ targets (hidden r) a :=
    union_subset (subset_union_left.trans subset_union_left) hb
  have ht : probeAt (hidden r) a i ∈ targets (hidden r) a := ⟨i,hi,rfl⟩
  have hn : probeAt (hidden r) a i ∉ stations r ∪ B :=
    fun h => h.elim (fun hh => Set.disjoint_left.mp (off_catalogue H)
      (mem_insert_of_mem _ (.inl hh)) ht) hm
  obtain ⟨h₁,_⟩ := omission H I hsub hi hn
  refine ⟨?_,?_⟩
  · rw [rates_eq,←trial_price v a hi]
    exact ⟨_,h₁,rfl⟩
  rw [band,excursion,mem_Ioo]
  have hw := width_pos r H.scale
  split_ifs <;> intro he <;> linarith

theorem band_iff (hb : B ⊆ stations r ∪ A ∪ targets (hidden r) a) :
    rates m B = band v a ↔ targets (hidden r) a ⊆ B := by
  refine ⟨?_,band_exact H I hb⟩
  intro he
  rintro _ ⟨i,hi,rfl⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := band_missed H I hb hi hn
  exact h₂ (he ▸ h₁)

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.width_pos
#print axioms Kasumi.Impact.Atlas.ArcObserver.target_away
#print axioms Kasumi.Impact.Atlas.ArcObserver.trial_price
#print axioms Kasumi.Impact.Atlas.ArcObserver.band_exact
#print axioms Kasumi.Impact.Atlas.ArcObserver.band_missed
#print axioms Kasumi.Impact.Atlas.ArcObserver.band_iff
