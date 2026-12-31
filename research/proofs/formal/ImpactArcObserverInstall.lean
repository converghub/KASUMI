import ImpactArcObserverGeometry

/-! Install the four probe germs in a single smooth law while preserving the full original germ at the hidden point and on every prior measurement. -/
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

structure Installed (F : Plane → ℝ) (p : Plane) (A : Set Plane) (a : ℝ) (G : Plane → ℝ) : Prop where
  good : Good cone G
  keep : Envelope.Fits F G (insert p A)
  record : ∀ i ∈ Four.probes, germAt G (probeAt p a i) = scaled (germAt F p) a (row i)

include H

theorem interpolate_rows :
    ∃ G, Good cone G ∧ ∀ i, germAt G (probeAt p a i) = scaled (germAt F p) a (row i) := by
  let b := germAt F p
  let j := fun i => scaled b a (row i)
  choose g hg hu hd using fun i => Envelope.jet cone_open (probeAt p a i) (j i).u
    (H.rows i).2.2.1
  have hs : Separated (probeAt p a) g := by
    intro i k hik
    have ht : 0 < gap (j i) (j k) := by
      rw [show gap (j i) (j k) = _ from gap_eq b a (row i) (row k)]
      exact mul_pos (sq_pos_of_pos H.scale) (sub_pos.mpr (Four.gap i k hik))
    rw [tangent,hu,hd,hu]
    exact sub_pos.mp ht
  letI : Nonempty Four.Site := ⟨.A⟩
  obtain ⟨G,hG,he⟩ := interpolate cone_open cone_convex
    (fun i => Eventually.of_forall (hg i)) hs
  refine ⟨G,hG,fun i => ?_⟩
  rw [germ_eq (he i),germAt,hu,hd]
  rfl

theorem install : ∃ G, Installed F p A a G := by
  obtain ⟨g,hg,hr⟩ := interpolate_rows H
  have hs := known_stable H.law (insert_subset H.origin H.positiveSites)
  have ht : Compatible cone g (targets p a) :=
    compatible_of_matches hg (fun _ _ => .rfl)
  have hc : ∀ y ∈ insert p A, ∀ x ∈ targets p a,
      tangent F y x < g x ∧ tangent g x y < F y := by
    rintro y hy _ ⟨i,_,rfl⟩
    rw [←linked_tangent,hr]
    exact connected H i hy
  obtain ⟨G,hG,he,hn⟩ := bridge cone_open cone_convex (H.compact.insert p)
    (finite_targets p a).isCompact ⟨p,.inl (mem_insert _ _)⟩ (off_catalogue H) hs ht hc
  exact ⟨G,hG,he,fun i hi => (germ_eq (hn _ ⟨i,hi,rfl⟩)).trans (hr i)⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.interpolate_rows
#print axioms Kasumi.Impact.Atlas.ArcObserver.install
