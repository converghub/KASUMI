import ImpactTrackingLensLedger

/-! The distributional coupled law, attached capillarity and verified caloric branch on the actual reinforced state. The caloric proof does not rely on rejecting the shorter ellipticity test. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Reinforced (Material experiment)
open Film (sign)
variable {r : Rig} {f : Profile} {c : Arc} {S : Material} {L T : ℝ}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))


open Rail.Stability (Models heat curved Verified LocalAgreement)

structure FieldLaw (r : Rig) (f : Profile) (c : Arc) (S : Material) (v : Models r) : Prop where
  coupled : Flow.CoupledLaw (experiment r f c S) (curved r f c (heat v)) (Rim.domain r c)
  distribution : Flow.Distribution (experiment r f c S) (curved r f c (heat v)) (Rim.domain r c)
  capillary : Surface.Conserves (experiment r f c S) (Rim.membranes c) (Rim.domain r c)
  attached : OnEdges (Surface.Attached (curved r f c (heat v)) (Rim.membranes c))
    (experiment r f c S) (Rim.domain r c)
  caloric : ∀ x ∈ Rim.domain r c, ∀ i, let m := select (experiment r f c S) x
    LocalAgreement v c i m x ∧ Verified v c i m x
  streams : Rail.Window.Streams r f c S
  mixture : Rail.Window.Mixture r f c S

include hp in
theorem field_law (same : r.material true = r.material false) (v : Models r) :
    FieldLaw r f c S v := by
  have hc := Reinforced.smooth_mesh hp (Rim.smooth r f c)
  have hl := Reinforced.coupled hp (Rail.Window.preserves f c r S _)
    (Rail.Stability.curved_solution v f c (Subset.refl _))
  have hs := (Reinforced.conserves_iff hp).mpr (Rim.conserved r f c)
  have ht : Reinforced.KeepsTags S (Rim.membranes c) := fun _ _ _ => rfl
  have hw := (Reinforced.presents_iff hp ht).mpr (Rim.presents r f c (Rim.domain r c))
  have he (i : Bool) : Rail.Window.flux r f c S i = Rim.entropyFlux r f c i :=
    Reinforced.readout_eq hp (fun _ _ => rfl)
  have hj := Rim.perfect_second_law r f c ((Rail.perfect_slip_iff r).mpr same)
  refine ⟨hl,Flow.distributional hc hl,hs,
    (Surface.conservation_iff (Rim.open_domain r c) hc hl hw).mp hs,
    fun _ hx i => Rail.Window.selected_local f c hx i S v,?_,?_⟩
  · simp only [Rail.Window.Streams,he]
    exact hj
  simp only [Rail.Window.Mixture,he]
  exact Rim.mixture_of_streams r f c hj

include hp in
theorem field_report (same : r.material true = r.material false) (v : Models r)
    (hL : 0 < L) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    let ws := Rail.AppMaterial.tracking r c L
    let A := slab 0 T ws
    let J := curved r f c (heat v)
    let m := experiment r f c S
    let d := Rail.Window.report r f c S ws 0 T (heat v)
    FieldLaw r f c S v ∧ (∀ i, EntropyReport r f c S i L T) ∧
    (∀ i k, net m (Flow.flux i k) A (fun _ => 1) =
      account (Flow.source i k) (Flow.rhs J i k) m (Control.unit A)) ∧
    Balance.Closed d ∧ 0 < d.front ∧ 0 < d.drag ∧ 0 < d.fluid ∧ 0 < d.solid ∧ 0 < d.slip :=
  ⟨field_law hp same v,entropy_report hp same hL hT ht,
    (laws hp v (Rail.AppMaterial.moving hL hT ht)).2.2⟩

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.field_law
#print axioms Kasumi.Impact.Atlas.TrackingLens.field_report
