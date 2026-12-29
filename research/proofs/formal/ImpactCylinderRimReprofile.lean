import ImpactCylinderRimPerturb

/-! The local profile perturbation changes only the shock integral when
the drive is fixed. Varying the drive leaves both gas traces unaffected. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control
variable {T a b : ℝ} {r}

theorem profiled_front (hD : r.D = 0) (t : ℝ) (ht : -1 < t) (d : Rail.Drive) :
    (report {r with d := d} (varied f t ht) c v T a b).front =
      (report r f c v T a b).front + t * driftFront r f c T a b := by
  rw [← (flat_channels (varied f t ht) v c (r := {r with d := d}) hD).1,
    ← (flat_channels f v c hD).1,Rail.shock_integral,Rail.shock_integral]
  let φ := lensTest rectangular c T a b
  let G := shock r.D
  let w := fun y => 2 * (Rail.wave r f (face G y)).shock
  have hw : Nice w :=
    (nice continuous_const).mul ((Rail.wave_nice r f Flow.Rates.shock (by
      simp only [Curved.waveRate,Flow.physical,Crossing.heat_formula,one_mul]
      exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _)))).comp (face_cont G))
  have hi : Integrable (fun y => w y * φ (face G y)) volume :=
    area_able G hw (unit_nice _) (unit_compact (lens_compact _ _))
  have hj : Integrable (fun y => frontSlope r f y * φ (face G y)) volume :=
    area_able G (front_nice r f) (unit_nice _) (unit_compact (lens_compact _ _))
  change (∫ y, 2*(Rail.wave r (varied f t ht) (face (shock r.D) y)).shock * φ (face G y)) =
    (∫ y, w y * φ (face G y)) + t * (∫ y, frontSlope r f y * φ (face G y))
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [w,G]
  rw [front_variation]
  ring

theorem readings_unchanged (r : Rig) (t : ℝ) (ht : -1 < t) (d : Rail.Drive)
    (s z M N ω : ℝ) :
    readings {r with d := d} (varied f t ht) c v i s z M N ω ↔
      readings r f c v i s z M N ω := by
  have hu := (unchanged f ht).eq_of_nhds
  have hd := (unchanged f ht).deriv_eq
  have he (q : Rig) (b : Body) : Crossing.curlZ (Boost.body v b) (wavePoint q v s z) =
      Crossing.curlZ b ![s,q.D*s,-1/2,z] := by
    simp only [Crossing.curlZ,wavePoint,Boost.grad_body,Boost.pull_neg]
  simp only [readings]
  erw [normal_formula {r with d := d} (varied f t ht) c v i s z,normal_formula r f c v i s z]
  simp only [wave_traces,wave_point,he,Crossing.curl_formula]
  simp only [Boost.laboratoryMach,Boost.body,wavePoint,Function.comp_apply,Boost.pull_neg,
    Crossing.branch,Crossing.speed,Crossing.density,show (![s,r.D*s,-1/2,z] : X) 2 = -1/2 from rfl,hu,hd]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.profiled_front
#print axioms Kasumi.Impact.Atlas.Cylinder.readings_unchanged
