import ImpactStableRecover

/-! Computing the sharp limits from traces, the known gas and liquid and the area of the solid shock. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

/-- The budget does not need a reference solid isentrope, the advected
material label or a zero for entropy. Each product T Δs is label-invariant. -/
theorem from_states (r : Rig) {h : ℝ} (hh : 0 < h) :
    cap r = min (r.o.d*r.o.piston/2)
      (r.o.Z * ((temperature (phase r true true) * h) *
        (entropy (phase r true true) h - entropy (phase r true false) h))) := by
  let a := r.material true
  have H := thermal a r.o.rise
  have hu : ∀ x, entropy x h = entropy x 1 / h := by
    intro x
    rw [entropy,entropy,div_one]
  rw [cap,ceiling,(r.fits true).v,←H,(r.fits true).Z]
  rw [hu,hu,←sub_div,mul_assoc (temperature _),mul_div_cancel₀ _ hh.ne']
  rfl

def visibleFlux (r : Rig) (f : Profile) (x : X) :=
  if 1 < x 2 then (0:ℝ) else 2*(wave r f x).shock

theorem zero_charge (r : Rig) (q : ℝ) (y : Vec) :
    delta q (longitudinalFace r f y) =
      if 1 < face (shock r.D) y 2 then 2*q else 0 := by
  simp [delta,solidWave,longitudinalFace,meet,point,show (shock r.D).n = 1 from rfl]

theorem visible (h : Sees r φ) :
    floor r f φ = area (shock r.D) (visibleFlux r f ∘ face (shock r.D)) φ := by
  have hw := (wave_nice r f Flow.Rates.shock (by
    simp only [Curved.waveRate,Flow.physical,Crossing.heat_formula,one_mul]
    exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _)))).comp
      (face_cont (shock r.D))
  have hx := area_able (shock r.D)
    ((nice (continuous_const (y := (2:ℝ)))).mul hw) h.bounded h.compact
  have hy := area_able (shock r.D)
    (normal_regular (shock r.D) (reference r) (stack r f false) (stack r f true))
      h.bounded h.compact
  rw [floor,shock_integral,←delta_eq f,mesh,surface_split,zero_stack,zero_stack,zero_add,
    zero_add,area,area,area]
  erw [←integral_sub hx hy]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change 2*(wave r f (face (shock r.D) y)).shock * φ _ -
    delta (reference r) (longitudinalFace r f y) * φ _ = visibleFlux r f (face (shock r.D) y)*φ _
  rw [zero_charge,visibleFlux]
  split
  · rename_i h
    rw [wave,if_neg (not_le.mpr (zero_lt_one.trans h)),if_neg (not_le.mpr h)]
    simp [frontRate,reference,Flow.physical]
  ring

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.from_states
#print axioms Kasumi.Impact.Atlas.Rail.Stability.zero_charge
#print axioms Kasumi.Impact.Atlas.Rail.Stability.visible
