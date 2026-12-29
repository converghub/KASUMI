import ImpactArcObserverAtomic

/-! Expose one solid atom, counted with the mass flux through both streams. Signed windows can cancel it. -/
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

variable {φ : Scalar}

theorem one_stream (r : Rig) {l z : Flow.Mesh Bool} (i : Bool) :
    (∫ y, carrierMass (mark r) (shock r.D) l z φ i y) = flux r / 2 * exposure r φ := by
  rw [exposure,area,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [carrierMass,mark,solidWave,point,meet,show (shock r.D).n = 1 from rfl,
    eq_self,true_and]
  split <;> simp only [sole,abs_of_pos (positive_flux r),inactive,abs_zero] <;> ring

theorem emitted (r : Rig) {l z : Flow.Mesh Bool} (hp : Calorimetry.Window φ) (i : Bool) :
    transport (carrierMass (mark r) (shock r.D) l z φ i)
      (Calorimetry.corner (mark r) (shock r.D) l z i) =
      ENNReal.ofReal (flux r / 2 * exposure r φ) • Measure.dirac (hidden r) := by
  obtain ⟨hi,hd,hn,hm⟩ := carriers (trace r (.split (shock r.D) l z)) hp i
  rw [←one_stream r (l := l) (z := z) i (φ := φ)]
  apply point_mass hi hd hn hm
  intro y hy
  by_cases h₁ : solidWave (meet (shock r.D) l z y)
  · simp [Calorimetry.corner,mark,h₁,sole]
  exact (hy (by simp [carrierMass,mark,h₁,inactive])).elim

theorem dirac (s : Sensor (scene f c h v)) :
    recorded (scene f c h v) s.φ =
      ENNReal.ofReal (flux r * exposure r s.φ) • Measure.dirac (hidden r) := by
  change population (mark r) (experiment r f c S) s.φ = _
  rw [experiment,Rim.mesh,Reinforced.mesh,population,empty,empty,zero_add,zero_add,
    captured,Fintype.sum_bool,emitted r (sensing s),emitted r (sensing s),←add_smul]
  have hn : 0 ≤ exposure r s.φ := integral_nonneg fun _ =>
    mul_nonneg (ite_nonneg zero_le_two le_rfl) (s.pos _)
  have hm := mul_nonneg (half_pos (positive_flux r)).le hn
  rw [←ENNReal.ofReal_add hm hm,show flux r / 2 * exposure r s.φ + flux r / 2 * exposure r s.φ =
    flux r * exposure r s.φ by ring]

theorem exposure_nonneg (s : Sensor (scene f c h v)) : 0 ≤ exposure r s.φ :=
  integral_nonneg fun _ => mul_nonneg (ite_nonneg zero_le_two le_rfl) (s.pos _)

open scoped Classical

theorem measured (s : Sensor (scene f c h v)) (A : Set Plane) :
    (recorded (scene f c h v) s.φ).real A =
      if hidden r ∈ A then flux r * exposure r s.φ else 0 := by
  classical
  rw [dirac f c h v,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (positive_flux r).le (exposure_nonneg f c h v s))]
  split
  · next he => rw [Measure.dirac_apply_of_mem he,ENNReal.toReal_one,mul_one]
  next he => simp [he]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.one_stream
#print axioms Kasumi.Impact.Atlas.ArcObserver.emitted
#print axioms Kasumi.Impact.Atlas.ArcObserver.dirac
#print axioms Kasumi.Impact.Atlas.ArcObserver.exposure_nonneg
#print axioms Kasumi.Impact.Atlas.ArcObserver.measured
