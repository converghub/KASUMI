import ImpactArcObserverSupport

/-! A single compression of the realized measurements controls all moving volumes at once. The full feasible ledger uses observable constitutive laws and the two supplied trajectory error bounds. Thermal uncertainty is propagated through shock and pressure work with opposite signs. -/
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

variable (e : Stream) {ε q : ℝ} {A B : Set Plane}
variable {Z Y : Set (Report (scene f c h v))}

open Control Film
variable (U : Region (scene f c h v)) (D τ σ : ℝ)

def ledgers (ε : ℝ) :=
  {M | ∃ G d x y z, observable (scene f c h v) G ∧ bounded ε d ∧
    noisy P G d = noisy P v.F e ∧ CoupledErrors D τ σ x y z ∧ flowTable U G x y z = M}

theorem nonnegative_aperture :
    0 ≤ aperture f c h v (Calorimetry.capture U) := by
  have he : aperture f c h v (Calorimetry.capture U) = exposure r (slabSensor U).φ := by
    apply mul_left_cancel₀ (positive_flux r).ne'
    rw [←gain_eq,Calorimetry.capture,gauge_gain]
  rw [he]
  exact exposure_nonneg f c h v _

theorem ledger_image (ε : ℝ) :
    ledgers f c h v P e U D τ σ ε =
      project U D (intercept f c h v (Calorimetry.capture U))
        (aperture f c h v (Calorimetry.capture U)) τ σ (feasibleRates f c h v P e ε) := by
  ext M
  constructor
  · rintro ⟨G,d,x,y,z,hg,hd,hn,hr,rfl⟩
    obtain ⟨m,rfl⟩ := (family f c h v G).mp hg
    obtain ⟨u,t,hu,ht,rfl,rfl,rfl⟩ := error_coordinates.mp hr
    exact ⟨_,⟨m,d,hd,hn,rfl⟩,u,t,hu,ht,by rw [restore U hg,scalar]⟩
  rintro ⟨_,⟨m,d,hd,hn,rfl⟩,u,t,hu,ht,rfl⟩
  have hg := (family f c h v m.F).mpr ⟨m,rfl⟩
  exact ⟨m.F,d,D+u,t-u,-t,hg,hd,hn,error_coordinates.mpr ⟨u,t,hu,ht,rfl,rfl,rfl⟩,
    by rw [restore U hg,scalar]⟩

def archives (ε : ℝ) (T : Set Plane) (Y : Set (Report (scene f c h v))) :=
  let W := compatibleRates f c h v ε T Y
  feasibleRates f c h v P e ε = W ∧
  ∀ (U : Region (scene f c h v)) (D τ σ : ℝ), 0 ≤ τ → 0 ≤ σ →
    let α := intercept f c h v (Calorimetry.capture U)
    let β := aperture f c h v (Calorimetry.capture U)
    ledgers f c h v P e U D τ σ ε = project U D α β τ σ W ∧
    precise U D α β τ σ W

theorem all_volumes (he : bounded ε e) (hs : scanned f c h v P e ⊆ positive) :
    ∃ T ⊆ scanned f c h v P e, ∃ Y ⊆ received f c h v P e,
      T.ncard + Y.ncard ≤ 4 ∧ archives f c h v P e ε T Y := by
  obtain ⟨T,hT,Y,hY,h₄,hr⟩ := four_noisy f c h v P e he hs
  obtain ⟨ho,hc⟩ := closed_rates f c h v P e he hs
  refine ⟨T,hT,Y,hY,h₄,hr,fun U D τ σ ht hs => ?_⟩
  rw [←hr]
  exact ⟨ledger_image f c h v P e U D τ σ ε,sharp_support U D _ _ τ σ
    (nonnegative_aperture f c h v U) ht hs ho hc⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.nonnegative_aperture
#print axioms Kasumi.Impact.Atlas.ArcObserver.ledger_image
#print axioms Kasumi.Impact.Atlas.ArcObserver.all_volumes
