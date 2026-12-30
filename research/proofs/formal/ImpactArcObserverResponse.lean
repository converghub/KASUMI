import ImpactArcObserverBranch
import ImpactPopulationDomain

/-! Linear response on any signed pair of windows. The intercept retains precisely the other joints. It uses the actual mesh geometry and does not require a reference value for the marked shock. -/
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

def blank (φ : Scalar) (r : Rig) (f : Profile) (c : Rim.Arc) :=
  arcHeats r f c φ 0 0

def intercept := blank (s true).φ r f c - blank (s false).φ r f c
def aperture := exposure r (s true).φ - exposure r (s false).φ

theorem one_readout (u : Sensor (scene f c h v)) (q : ℝ) :
    arcHeats r f c u.φ q 0 = blank u.φ r f c + exposure r u.φ * q := by
  have hm (a : ℝ) : arcHeats r f c u.φ a 0 = Rim.heats r f c u.φ 0 +
      (a - Rail.Stability.reference r) * exposure r u.φ := by
    change surface (Rim.mesh r f c) (Flow.front (curved r f c a)) u.φ = _
    rw [curved_shock,surface_add (Rim.measurable _ _ _).front (regular_delta _ _)
      (sensing u).nice (sensing u).finite,curved_delta]
    rfl
  rw [blank,hm,hm]
  ring

theorem scalar (m : Models r) :
    display s m.F = intercept f c h v s + aperture f c h v s * Rail.Stability.heat m := by
  have hs (u : Sensor (scene f c h v)) :
      Calorimetry.shock (scene f c h v) m.F u.φ =
        blank u.φ r f c + exposure r u.φ * Rail.Stability.heat m := by
    rw [Calorimetry.shock,exact_loads f c h v]
    change Flow.heats (experiment r f c S) _ _ _ = _
    rw [Rail.Window.test_eq f c h]
    exact one_readout f c h v u _
  rw [display,hs,hs,intercept,aperture]
  ring

theorem gain_eq : gain f c h v s = flux r * aperture f c h v s := by
  rw [gain,mass,mass,aperture,mul_sub]

theorem aperture_zero : gain f c h v s = 0 ↔ aperture f c h v s = 0 := by
  rw [gain_eq,mul_eq_zero,or_iff_right (positive_flux r).ne']

theorem from_window (hn : gain f c h v s ≠ 0) (m : Models r) :
    (display s m.F - intercept f c h v s) / aperture f c h v s = Rail.Stability.heat m := by
  rw [scalar,add_sub_cancel_left,mul_div_cancel_left₀ _]
  exact fun e => hn ((aperture_zero f c h v s).mpr e)

def outletEnergy (r : Rig) := (pairOf r).down (pairOf r).R
def price (r : Rig) (u : ℝ) := flux r * (outletEnergy r - u)

theorem from_energy (m : Models r) : price r (m.F (hidden r)) = Rail.Stability.heat m := by
  change flux r * ((pairOf r).down (pairOf r).R - _) =
    flux r * (m.F (pairOf r).R - m.F (hidden r))
  rw [←show m.F (pairOf r).R = (pairOf r).down (pairOf r).R from m.match_pair.2.eq_of_nhds]

theorem same_hidden (l m : Models r) :
    Rail.Stability.heat l = Rail.Stability.heat m ↔ l.F (hidden r) = m.F (hidden r) := by
  rw [←from_energy l,←from_energy m,price,price,
    mul_right_inj' (positive_flux r).ne',sub_right_inj]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.one_readout
#print axioms Kasumi.Impact.Atlas.ArcObserver.scalar
#print axioms Kasumi.Impact.Atlas.ArcObserver.gain_eq
#print axioms Kasumi.Impact.Atlas.ArcObserver.aperture_zero
#print axioms Kasumi.Impact.Atlas.ArcObserver.from_window
#print axioms Kasumi.Impact.Atlas.ArcObserver.from_energy
#print axioms Kasumi.Impact.Atlas.ArcObserver.same_hidden
