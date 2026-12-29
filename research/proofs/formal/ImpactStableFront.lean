import ImpactStablePair
import ImpactRailJoints

/-! Pointwise replacements at every longitudinal solid trace including the edges. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine

variable {a : Fluid} {δ : ℝ} {hp : 0 < a.p} {hd : 0 < δ}
variable (w : Reconstruction a hp hd) (d : Drive) (u : ℝ) (i : Bool) (x : X)

theorem front (hy : x 2 < 2) :
    Interface.SolidFront (body d a u 1 true i)
      (body d (a.post δ hd.le) (u-a.v δ) (a.r δ)⁻¹ true i) x axis (u-a.s δ)
      (lawFor w (factor_pos i x hy)) (entropy a (factor i x))
      (entropy (a.post δ hd.le) (factor i x)) :=
  Interface.Germ.transfer_front (solid_front d a u i x hd hy)
    (before w (factor_pos i x hy)) (after w (factor_pos i x hy))

theorem moving (hy : x 2 < 2) :
    Interface.Law (body d a u 1 true i)
      (body d (a.post δ hd.le) (u-a.v δ) (a.r δ)⁻¹ true i) x axis (u-a.s δ)
      (a.input δ - heat w) (heat w) 0 0 0 := by
  have h := Interface.Law.solid (front w d u i x hy)
  rw [Interface.isentropic,Interface.heating,pre_flux] at h
  simp only [if_pos (a.Z_pos hd.le).le,Interface.volume] at h
  rw [←measured_work w (factor_pos i x hy),←measured_heat w (factor_pos i x hy)]
  exact h

variable {r : Rig} {hpr : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hpr r.o.rise)

def rate (r : Rig) (q : ℝ) := Flow.physical 1 (stressRise r - q) q 0 0 0

theorem material (hy : x 2 < 2) :
    Adjoins (Curved.shock r.D) x (layers r true false) (layers r true true) (rate r (heat v)) := by
  intro n
  have e := moving v r.d (initial r) n x hy
  rw [plane_speed,branch_speed,(r.fits true).r,stress_power] at e
  have j := material_join r true x hy n
  exact ⟨j.1,Flow.Joint.moving (Curved.shock_frame r.D x) e,j.2.2⟩

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.front
#print axioms Kasumi.Impact.Atlas.Rail.Stability.moving
#print axioms Kasumi.Impact.Atlas.Rail.Stability.material
