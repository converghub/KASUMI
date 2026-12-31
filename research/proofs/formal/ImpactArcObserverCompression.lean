import ImpactArcObserverArchive

/-! Active constraints on a completed branch. Four additional germs preserve the whole set of compatible heat rates even for a compact prior catalogue. The two original stations remain free. -/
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

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

theorem positive_stations (r : Rig) : stations r ⊆ positive := by
  rintro _ ⟨i,rfl⟩
  exact port_positive _ _

theorem elsewhere (r : Rig) : hidden r ∉ stations r :=
  fun hp => (missing r).2 (subset_closure hp)

theorem at_point {A : Set Plane} (ha : hidden r ∈ A) :
    rates v A = {Rail.Stability.heat v} := by
  ext q
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact (same_hidden m v).mpr (hm _ ha).eq_of_nhds
  exact fun hq => ⟨v,fun _ _ => .rfl,hq.symm⟩

theorem four_rates {A : Set Plane} (hc : IsCompact A) (hs : A ⊆ positive) :
    ∃ T : Finset Plane, ↑T ⊆ A ∧ T.card ≤ 4 ∧ rates v A = rates v ↑T := by
  classical
  by_cases hp : hidden r ∈ A
  · exact ⟨{hidden r},by simpa,by simp,(at_point v hp).trans
      (at_point v (A := ↑({hidden r} : Finset Plane)) (by simp)).symm⟩
  have hall := union_subset (positive_stations r) hs
  obtain ⟨B,hB,h4,he⟩ := four ((finite r).isCompact.union hc) (known_stable v.stable hall)
    hall (missing r).1 (fun hy => hy.elim (elsewhere r) hp)
  let T := B.filter (· ∈ A)
  have hT : (↑T : Set Plane) ⊆ A := fun _ hx => (Finset.mem_filter.mp hx).2
  have hsmall : (↑B : Set Plane) ⊆ stations r ∪ ↑T := by
    intro x hx
    exact (hB hx).imp_right (fun hy => Finset.mem_filter.mpr ⟨hx,hy⟩)
  refine ⟨T,hT,(Finset.card_filter_le _ _).trans h4,?_⟩
  rw [rates_eq,rates_eq]
  exact congrArg (Set.image (price r)) (Set.Subset.antisymm
    (shrink_spectrum (union_subset_union_right _ hT))
    ((shrink_spectrum hsmall).trans he.ge))

theorem finite_points : (points f c h v P).Finite := by
  classical
  exact (probes P).toFinset.finite_toSet.subset fun _ hy => List.mem_toFinset.mpr hy

theorem four_record (hp : ¬ informative f c h v P)
    (hs : points f c h v P ⊆ positive) :
    ∃ T : Finset Plane, ↑T ⊆ points f c h v P ∧ T.card ≤ 4 ∧
      possible f c h v P = rates v ↑T := by
  rw [blind_possible f c h v P hp]
  exact four_rates v (finite_points f c h v P).isCompact hs

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.positive_stations
#print axioms Kasumi.Impact.Atlas.ArcObserver.elsewhere
#print axioms Kasumi.Impact.Atlas.ArcObserver.at_point
#print axioms Kasumi.Impact.Atlas.ArcObserver.four_rates
#print axioms Kasumi.Impact.Atlas.ArcObserver.finite_points
#print axioms Kasumi.Impact.Atlas.ArcObserver.four_record
