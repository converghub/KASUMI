import ImpactTrackingLensFront
import ImpactTrackingLensStorage

/-! Heat readings and conservation from the same substituted mesh. The first variation matching hypothesis suffices for the balances, independently of the time of validity of an ellipticity estimate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.Stability (heat Models curved arcBook)
open Rail.Window (report)
open Reinforced (Material experiment)

variable {r : Rig} {f : Profile} {c : Arc} {T L a b q : ℝ} {S : Material}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))

def reading (r : Rig) (f : Profile) (c : Arc) (S : Material) (g : Lens) (T a b q : ℝ) :=
  let p := experiment r f c S
  let J := curved r f c q
  net p current (slab 0 T (moving r c g a b)) (fun _ => 1) -
    Flow.work p J (mask r c g T a b)

include hp

theorem unchanged (ws : List Wall) (T q : ℝ) :
    report r f c S ws 0 T q = arcBook r f c ws 0 T q :=
  Reinforced.ledger_eq hp (Rail.Window.preserves f c r S _) _ _ _

theorem laws (v : Models r) {ws : List Wall} (s : Rim.Sample r c ws 0 T) :
    let p := experiment r f c S
    let J := curved r f c (heat v)
    let A := slab 0 T ws
    let d := report r f c S ws 0 T (heat v)
    Flow.CoupledLaw p J (cell A) ∧ Flow.Distribution p J (cell A) ∧
    (∀ i k, net p (Flow.flux i k) A (fun _ => 1) =
      account (Flow.source i k) (Flow.rhs J i k) p (Control.unit A)) ∧
    Balance.Closed d ∧ 0 < d.front ∧ 0 < d.drag ∧ 0 < d.fluid ∧ 0 < d.solid ∧ 0 < d.slip := by
  have hc : Flow.SmoothFlux (experiment r f c S) :=
    Reinforced.smooth_mesh hp (Rim.smooth r f c)
  have hl : Flow.CoupledLaw (experiment r f c S) (curved r f c (heat v))
      (cell (slab 0 T ws)) :=
    Reinforced.coupled hp (Rail.Window.preserves f c r S _) (Rail.Stability.curved_solution v f c s.inside)
  dsimp only
  rw [unchanged hp]
  exact ⟨hl, Flow.distributional hc hl, phase_flux s.compact hc hl,
    (Rail.Stability.arc_balance v f c s).2.2⟩

theorem read_total (v : Models r) (g : Lens) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    reading r f c S g T a b (heat v) =
      Control.total (report r f c S (moving r c g a b) 0 T (heat v)) := by
  have s := sample g hb hT ht
  have hc : Flow.SmoothFlux (experiment r f c S) :=
    Reinforced.smooth_mesh hp (Rim.smooth r f c)
  have hm : Flow.MeasurableHeat (experiment r f c S) (curved r f c (heat v)) :=
    Reinforced.measurable hp (Rail.Window.preserves f c r S _) (Rail.Stability.curved_measurable f c r _)
  exact (five_flux s.compact hc (laws hp v s).1 hm).1.trans total_eq.symm

theorem constant_storage (g : Lens) (T a b q : ℝ) :
    let d := report r f c S (moving r c g a b) 0 T q
    d.last = d.first := by
  dsimp only
  rw [unchanged hp]
  exact constant r f c (lens_spatial c g) (lens_stationary c g) T q

theorem export_heat (v : Models r) (g : Lens) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) :
    let d := report r f c S (moving r c g a b) 0 T (heat v)
    reading r f c S g T a b (heat v) = d.exterior-d.work := by
  have h := (laws hp v (sample g hb hT ht)).2.2.2.1.1
  rw [constant_storage hp,sub_self,zero_add] at h
  exact (read_total hp v g hb hT ht).trans h.symm

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.unchanged
#print axioms Kasumi.Impact.Atlas.TrackingLens.laws
#print axioms Kasumi.Impact.Atlas.TrackingLens.read_total
#print axioms Kasumi.Impact.Atlas.TrackingLens.constant_storage
#print axioms Kasumi.Impact.Atlas.TrackingLens.export_heat
