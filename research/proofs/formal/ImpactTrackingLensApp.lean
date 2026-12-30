import ImpactTrackingLensBox

/-! Application API. The six conventional reference walls and the moving lens use the identical chamber and material. A signal is an exterior thermal flux with reversible work removed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (Inputs Legal rig vessel vortex coefficient tracking read)
open Rail.Stability (heat cap Models)
open Reinforced (material experiment)

variable {z : Inputs} (h : Legal z) {q : ℝ}

include h in
theorem length_pos : 0 < (z.length:ℝ) := by exact_mod_cast h.2.2.2.2.2.1
include h in
theorem duration_pos : 0 < (z.duration:ℝ) := by exact_mod_cast h.2.2.2.2.2.2.1
theorem duration_le : (z.duration:ℝ) ≤ (rig h).d.ν / (rig h).d.k := by
  change _ ≤ Reinforced.window (rig h)
  rw [←(Rail.AppMaterial.times h).1]
  exact_mod_cast h.2.2.2.2.2.2.2.1

def shape (h : Legal z) (g : Lens) := scale (length_pos h) g
def rate (h : Legal z) := (z.fraction:ℝ) * cap (rig h)
def signal (h : Legal z) (q : ℝ) (g : Lens) :=
  let r := rig h
  let c := vessel h.2.2.2
  reading r (vortex h) c (material r (coefficient z)) (shape h g)
    z.duration (-(c.R/2)) (c.R/2) q

def amount (h : Legal z) := (z.length:ℝ) *
  blockMass (rig h) (-((z.radius:ℝ)/2)) ((z.radius:ℝ)/2)

theorem amount_eq :
    amount h = 2*(z.length:ℝ)*z.radius*(Rail.density (rig h) false + Rail.density (rig h) true) := by
  unfold amount blockMass
  ring

theorem amount_pos : 0 < amount h :=
  mul_pos (length_pos h) (block_positive (rig h) (span_band (vessel h.2.2.2)).ordered)

theorem rate_mem : rate h ∈ Ioo 0 (cap (rig h)) := by
  obtain ⟨hp,hf⟩ := h.2.2.2.2.2.2.2.2
  have hc := Rail.Stability.cap_pos (rig h)
  exact ⟨mul_pos (by exact_mod_cast hp) hc,mul_lt_of_lt_one_left hc (by exact_mod_cast hf)⟩

theorem realizes (hq : q ∈ Ioo 0 (cap (rig h))) : ∃ v : Models (rig h), heat v = q :=
  (Rail.Stability.exact_choice (Rail.Stability.positive_solid (rig h)) q).mpr hq

theorem reference (q : ℝ) :
    let r := rig h
    let c := vessel h.2.2.2
    rectangle r (vortex h) c (material r (coefficient z)) (length_pos h) z.duration
      (-(c.R/2)) (c.R/2) q = read h q :=
  same_box (Rail.AppMaterial.packet _ _ _ _) (length_pos h) (duration_pos h) (duration_le h) q

theorem app_storage (q : ℝ) : (read h q).last = (read h q).first := by
  rw [←reference h]
  exact rectangle_storage (Rail.AppMaterial.packet _ _ _ _) _ _ _ _ _

theorem app_closed (hq : q ∈ Ioo 0 (cap (rig h))) :
    Balance.Closed (read h q) := by
  obtain ⟨v,rfl⟩ := realizes h hq
  rw [←reference h]
  exact rectangle_closed (Rail.AppMaterial.packet _ _ _ _) v (length_pos h)
    (span_band (vessel h.2.2.2)) (duration_pos h) (duration_le h)

theorem app_response (hq : q ∈ Ioo 0 (cap (rig h))) (g : Lens) :
    signal h q g = matrixRead g (vessel h.2.2.2) (read h q) := by
  obtain ⟨v,rfl⟩ := realizes h hq
  rw [←reference h]
  exact response (Rail.AppMaterial.packet _ _ _ _) v (length_pos h) g
    (span_band (vessel h.2.2.2)) (duration_pos h) (duration_le h)

theorem app_shear (q : ℝ) :
    let d := read h q
    let T := (z.duration:ℝ)
    let B := amount h
    d.drag = B * (z.drift:ℝ)^2 * (1-Real.exp (-2*T)) ∧
    d.fluid = B * (z.alpha:ℝ)^2 * z.nu * T / 3 ∧
    d.solid = B * (z.alpha:ℝ)^2 * (z.nu-(z.stiffness:ℝ)*T/2) * T * 7/3 ∧
    d.slip = B * z.nu * z.alpha * z.slip * T := by
  rw [←reference h]
  exact (rectangle_laws (Rail.AppMaterial.packet (rig h) (coefficient z) (vortex h) _)
    (length_pos h) (span_band (vessel h.2.2.2)) (duration_pos h) (duration_le h) q).2

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.length_pos
#print axioms Kasumi.Impact.Atlas.TrackingLens.duration_pos
#print axioms Kasumi.Impact.Atlas.TrackingLens.duration_le
#print axioms Kasumi.Impact.Atlas.TrackingLens.amount_eq
#print axioms Kasumi.Impact.Atlas.TrackingLens.amount_pos
#print axioms Kasumi.Impact.Atlas.TrackingLens.rate_mem
#print axioms Kasumi.Impact.Atlas.TrackingLens.realizes
#print axioms Kasumi.Impact.Atlas.TrackingLens.reference
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_storage
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_closed
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_response
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_shear
