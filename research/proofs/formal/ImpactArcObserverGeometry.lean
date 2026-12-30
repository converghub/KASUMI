import ImpactArcObserverCentral

/-! The four new thermodynamic settings depend only on the mixed state and a positive scale. Their geometry is independent of the constitutive law. -/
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

variable {p : Plane} {F G : Plane → ℝ} {A V : Set Plane} {a u P T : ℝ}

variable (H : Ready F p A V a)

def probeAt (p : Plane) (a : ℝ) (i : Four.Site) := p + a • (Four.x i - Four.p)
def targets (p : Plane) (a : ℝ) := probeAt p a '' Four.probes

theorem count_targets (p : Plane) (ha : 0 < a) : (targets p a).ncard = 4 := by
  let b : Sample := ⟨p,0,0⟩
  have hd : Function.Injective (probeAt p a) := (distinct_position b ha).comp Four.x_injective
  rw [targets,ncard_image_of_injective _ hd]
  simpa only [Four.extra,ncard_image_of_injective _ Four.x_injective] using Four.extra_card

theorem finite_targets (p : Plane) (a : ℝ) : (targets p a).Finite :=
  (Set.toFinite _).image _

theorem distinct_probe (p : Plane) (ha : 0 < a) : Function.Injective (probeAt p a) :=
  (distinct_position ⟨p,0,0⟩ ha).comp Four.x_injective

theorem unobserved (p : Plane) (ha : 0 < a) : p ∉ targets p a := by
  rintro ⟨i,_,hi⟩
  apply Four.away i
  apply distinct_position ⟨p,0,0⟩ ha
  simpa only [position,sub_self,smul_zero,add_zero,probeAt] using hi

include H

theorem location : targets p a ⊆ V ∩ positive := by
  rintro _ ⟨i,_,rfl⟩
  exact ⟨(H.rows i).1,(H.rows i).2.1⟩

theorem connected (i : Four.Site) {y : Plane} (hy : y ∈ insert p A) :
    linked (germAt F y) (scaled (germAt F p) a (row i)) := by
  rcases hy with rfl|hy
  · apply linked_symm
    have h := (scale_linked (germAt F y) H.scale (row i) (central mid 10 2)).mpr
      ((linked_tests i).mpr (Four.interior_tests (by norm_num [mid]) i))
    rwa [preserve] at h
  exact (H.rows i).2.2.2 y hy

theorem off_catalogue : Disjoint (insert p A) (targets p a) := by
  apply Set.disjoint_left.mpr
  rintro y hy ⟨i,_,rfl⟩
  exact linked_ne (connected H i hy) rfl

theorem all_positive : insert p A ∪ targets p a ⊆ positive :=
  union_subset (insert_subset H.origin H.positiveSites) ((location H).trans inter_subset_right)

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.count_targets
#print axioms Kasumi.Impact.Atlas.ArcObserver.finite_targets
#print axioms Kasumi.Impact.Atlas.ArcObserver.distinct_probe
#print axioms Kasumi.Impact.Atlas.ArcObserver.unobserved
#print axioms Kasumi.Impact.Atlas.ArcObserver.location
#print axioms Kasumi.Impact.Atlas.ArcObserver.connected
#print axioms Kasumi.Impact.Atlas.ArcObserver.off_catalogue
#print axioms Kasumi.Impact.Atlas.ArcObserver.all_positive
