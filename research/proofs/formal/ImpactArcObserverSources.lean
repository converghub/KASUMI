import ImpactArcObserverStrip

/-! Separate provenance of the two open thermal constraints. Three genuine germ settings suffice for the lower heat rate and one suffices for the upper heat rate. Fixed stations cost no new probes. -/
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

theorem sources (v : Models r) (hc : IsCompact A) (hs : A ⊆ positive) (hn : hidden r ∉ A) :
    ∃ l u : ℝ, rates v A = Ioo l u ∧
      (∃ L ⊆ A, L.ncard ≤ 3 ∧ ∀ q ∈ rates v L, l < q) ∧
      (∃ U ⊆ A, U.ncard ≤ 1 ∧ ∀ q ∈ rates v U, q < u) := by
  obtain ⟨y,hy,x,hx,d,hd,hr⟩ := extrema v hc hs hn
  have bound {T : Set Plane} (ht : T ⊆ A) (m : Models r)
      (hm : Envelope.Fits v.F m.F T) :
      Above (hidden r) v.F (stations r ∪ T) (m.F (hidden r)) ∧
      Upper (hidden r) v.F (stations r ∪ T) (m.F (hidden r)) := by
    obtain ⟨hl,hu⟩ := sampled_bounds positive_convex
      (union_subset (positive_stations r) (ht.trans hs)) (missing r).1
      (fun hx => hx.elim (elsewhere r) (fun h => hn (ht h))) m.stable
      (f := v.F) (fun z hz => hz.elim (same_stations v m z) (hm z))
    exact ⟨hl,direct_bound hu⟩
  refine ⟨_,_,hr,⟨A ∩ range x,inter_subset_left,?_,?_⟩,
    ⟨A ∩ {y},inter_subset_left,?_,?_⟩⟩
  · refine (Set.ncard_le_ncard inter_subset_right (finite_range x)).trans ?_
    rw [←image_univ]
    exact (Set.ncard_image_le (finite_univ (α := Fin 3))).trans
      (by rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin])
  · rintro _ ⟨m,hm,rfl⟩
    rw [←from_energy m]
    apply reverse_price r
    exact (bound inter_subset_left m hm).2 x
      (fun i => (hx i).imp_right fun hi => ⟨hi,i,rfl⟩) d hd
  · exact (Set.ncard_le_ncard inter_subset_right (finite_singleton y)).trans
      (ncard_singleton y).le
  rintro _ ⟨m,hm,rfl⟩
  rw [←from_energy m]
  exact reverse_price r ((bound inter_subset_left m hm).1 y
    (hy.imp_right fun h => ⟨h,rfl⟩))

theorem max_on {α : Type} {C : Set α} (g : α → ℝ) (hf : C.Finite) (hn : C.Nonempty) :
    ∃ x ∈ C, ∀ y ∈ C, g y ≤ g x := by
  classical
  obtain ⟨x,hx,h⟩ := hf.toFinset.exists_max_image g (by simpa using hn)
  exact ⟨x,by simpa using hx,fun y hy => h y (by simpa)⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.sources
#print axioms Kasumi.Impact.Atlas.ArcObserver.max_on
