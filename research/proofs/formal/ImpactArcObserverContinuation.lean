import ImpactArcObserverFuture

/-! A sharp universal experiment after any blind adaptive history. Preserving this particular interval using the old catalogue and the four new settings requires inspecting all four. An informative scalar instead collapses the interval to one value. -/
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

variable (m : Models r) (Q : Protocol (scene f c h v)) {V : Set Plane} {a : ℝ}

variable (hp : ¬ informative f c h v P) (H : Sharp v (points f c h v P) V a m)
include hp H

theorem prior : logbook P m.F = logbook P v.F :=
  (blind_record f c h v P hp m).mpr (fun _ hy => H.keep _ (mem_insert_of_mem _ (.inr hy)))

theorem four_sampled :
    worlds f c h v m (extend (sample _ (quartet (hidden r) a)) P) = band v a := by
  rw [continued_sample f c h v P m hp (prior f c h v P m hp H),quartet_sites]
  exact (H.iff_all _ (union_subset_union_left _ subset_union_right)).mpr subset_union_right

theorem continued_criterion
    (hb : examined f c h v m Q ⊆ stations r ∪ points f c h v P ∪ targets (hidden r) a) :
    worlds f c h v m (extend Q P) = band v a ↔
      silent f c h v m Q ∧ targets (hidden r) a ⊆ examined f c h v m Q := by
  by_cases hs : silent f c h v m Q
  · rw [continued_rates f c h v P m Q hp (prior f c h v P m hp H) hs,
      H.iff_all _ (union_subset (subset_union_right.trans subset_union_left) hb),
      and_iff_right hs]
    refine ⟨fun ht x hx => ?_,fun ht => ht.trans subset_union_right⟩
    exact (ht hx).resolve_left fun hy =>
      Set.disjoint_left.mp H.off (mem_insert_of_mem _ (.inr hy)) hx
  rw [continued_active f c h v P m Q hs,iff_false_intro hs,false_and,iff_false]
  intro he
  have hw := H.positiveWidth
  have hh : Rail.Stability.heat v + width r a / 2 ∈ band v a :=
    ⟨by linarith,by linarith⟩
  rw [←he,mem_singleton_iff,H.same] at hh
  linarith

theorem missing_candidate
    (hb : examined f c h v m Q ⊆ stations r ∪ points f c h v P ∪ targets (hidden r) a)
    (hs : silent f c h v m Q) {i : Four.Site} (hi : i ∈ Four.probes)
    (hn : probeAt (hidden r) a i ∉ examined f c h v m Q) :
    excursion v a i ∈ worlds f c h v m (extend Q P) \ band v a := by
  rw [continued_rates f c h v P m Q hp (prior f c h v P m hp H) hs]
  exact H.loss _ (union_subset (subset_union_right.trans subset_union_left) hb) i hi
    (fun he => he.elim (fun hy => Set.disjoint_left.mp H.off
      (mem_insert_of_mem _ (.inr hy)) ⟨i,hi,rfl⟩) hn)

theorem minimum_inspections
    (hb : examined f c h v m Q ⊆ stations r ∪ points f c h v P ∪ targets (hidden r) a)
    (he : worlds f c h v m (extend Q P) = band v a) :
    4 ≤ (inspections m.F Q).length := by
  classical
  have ht := ((continued_criterion f c h v P m Q hp H hb).mp he).2
  let xs := inspections m.F Q
  have hsub : targets (hidden r) a ⊆ (↑xs.toFinset : Set Plane) :=
    fun _ hx => List.mem_toFinset.mpr (ht hx)
  have hd := Set.ncard_le_ncard hsub xs.toFinset.finite_toSet
  rw [H.size,Set.ncard_coe_Finset] at hd
  exact hd.trans xs.toFinset_card_le

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.prior
#print axioms Kasumi.Impact.Atlas.ArcObserver.four_sampled
#print axioms Kasumi.Impact.Atlas.ArcObserver.continued_criterion
#print axioms Kasumi.Impact.Atlas.ArcObserver.missing_candidate
#print axioms Kasumi.Impact.Atlas.ArcObserver.minimum_inspections
