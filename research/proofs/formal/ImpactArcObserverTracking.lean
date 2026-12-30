import ImpactArcObserverInstrument

/-! A single moving box suffices for every calibrated thermal reconstruction and every other observation window. Subtracting different boxes of equal duration cancels the unknown exactly. -/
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

open Control
open Rail.AppMaterial (tracking)
variable {T L T' L' : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L)
variable (hT' : 0 < T') (ht' : T' ≤ r.d.ν/r.d.k) (hL' : 0 < L')

def meter := Calorimetry.capture (follow f c h v hT ht hL)

theorem aperture_meter : aperture f c h v (meter f c h v hT ht hL) = 2*T*c.R := by
  apply mul_left_cancel₀ (positive_flux r).ne'
  rw [←gain_eq]
  exact capture_gain f c h v hT ht hL

theorem nonzero : 0 < gain f c h v (meter f c h v hT ht hL) := by
  rw [meter,capture_gain]
  exact mul_pos (positive_flux r) (mul_pos (mul_pos two_pos hT) c.radius)

theorem registered (m : Models r) :
    display (meter f c h v hT ht hL) m.F =
      (Rail.Window.report r f c S (tracking r c L) 0 T (Rail.Stability.heat m)).front := by
  rw [meter,←book_front,Calorimetry.book,exact_loads]
  rfl

theorem recover (m : Models r) :
    let u := meter f c h v hT ht hL
    (display u m.F - intercept f c h v u) / (2*T*c.R) = Rail.Stability.heat m := by
  rw [←aperture_meter f c h v hT ht hL]
  exact from_window f c h v _ (nonzero f c h v hT ht hL).ne' m

theorem recover_book (m : Models r) {ws : List Wall} {a b : ℝ}
    (u : Rim.Sample r c ws a b) :
    let read := meter f c h v hT ht hL
    let q := (display read m.F - intercept f c h v read) / (2*T*c.R)
    Calorimetry.book (region f c h v u) m.F =
      Rail.Window.report r f c S ws a b q := by
  dsimp only
  have he := recover f c h v hT ht hL m
  dsimp only at he
  rw [he,Calorimetry.book,exact_loads]
  rfl

def compareBoxes : Gauge (scene f c h v) := fun b =>
  if b then slabSensor (follow f c h v hT ht hL)
  else slabSensor (follow f c h v hT' ht' hL')

theorem duration_iff :
    gain f c h v (compareBoxes f c h v hT ht hL hT' ht' hL') = 0 ↔ T = T' := by
  rw [aperture_zero]
  change exposure r (Control.unit (slab 0 T (tracking r c L))) -
    exposure r (Control.unit (slab 0 T' (tracking r c L'))) = 0 ↔ _
  rw [Rail.AppMaterial.solid_exposure _ _ hT hL,Rail.AppMaterial.solid_exposure _ _ hT' hL',
    sub_eq_zero,mul_left_inj' c.radius.ne',mul_right_inj' two_ne_zero]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.aperture_meter
#print axioms Kasumi.Impact.Atlas.ArcObserver.nonzero
#print axioms Kasumi.Impact.Atlas.ArcObserver.registered
#print axioms Kasumi.Impact.Atlas.ArcObserver.recover
#print axioms Kasumi.Impact.Atlas.ArcObserver.recover_book
#print axioms Kasumi.Impact.Atlas.ArcObserver.duration_iff
