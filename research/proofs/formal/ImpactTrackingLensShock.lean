import ImpactTrackingLensThermo
import ImpactTrackingLensPressure
import ImpactArcProfilePositive
import ImpactArcProfileWeight

/-! Application formulas for the four front contributions and signed reversible work. These identities hold for every rate, with strict bounds for admissible rates. -/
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


def design (h : Legal z) := Rail.ArcProfile.design z.curl (ε := z.variation)
  (by exact_mod_cast h.1.2.2.2.1) (by exact_mod_cast h.1.2.2.2.2) (rig h).p.M

theorem section_data :
    let p := design h
    let f := vortex h
    let c := vessel h.2.2.2
    let R := c.R
    weighted f c = R*(2+R) + R*Rail.ArcProfile.factor p *
      (Real.log (Rail.ArcProfile.den p (Rail.ArcProfile.left R)) -
       Real.log (Rail.ArcProfile.den p (1/2))) ∧
    lowerWeighted f c = Rail.ArcProfile.lowerWeight p R ∧
    upperWeighted f c = weighted f c - lowerWeighted f c ∧
    inverseWeighted f c = R*(2+R) + R*Rail.ArcProfile.factor p *
      (Rail.ArcProfile.correction p (1/2) - Rail.ArcProfile.correction p (Rail.ArcProfile.left R)) := by
  intro p f c R
  exact ⟨Rail.ArcProfile.full_weight p c.radius,Rail.ArcProfile.lower_weight p c.radius,
    weights _ _,Rail.ArcProfile.full_inverse p c.radius⟩

theorem app_front (q : ℝ) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let T := (z.duration:ℝ)
    let e := 2*T*c.R
    let g := gasState r
    let m := r.material false
    (read h q).front = 2*T*g.heat r.o.d * weighted f c + e * m.heat r.o.d + e*q := by
  intro r f c T e g m
  refine (rectangle_front_work (Rail.AppMaterial.packet r (coefficient z) f c)
    (length_pos h) (duration_pos h) (duration_le h) q).1.trans ?_
  unfold frontFloor coldFront g m
  rw [gas_heat,(r.fits false).heat]

theorem app_front_parts (q : ℝ) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let T := (z.duration:ℝ)
    let e := 2*T*c.R
    let k := 2*T*(gasState r).heat r.o.d
    (read h q).front = k * upperWeighted f c +
      (k * lowerWeighted f c + e * Rail.Stability.reference r) + e*q := by
  intro r f c T e k
  have he : (r.material false).heat r.o.d = Rail.Stability.reference r :=
    (r.fits true).heat
  rw [app_front,weights]
  rw [←he]
  unfold k e T c r f
  ring

theorem app_work (q : ℝ) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let T := (z.duration:ℝ)
    let e := 2*T*c.R
    let g := gasState r
    let m := r.material false
    let shift := 2*T*Rim.gap c * g.v r.o.d * lowerWeighted f c
    (read h q).work = 2*T*isentropic g r.o.d * weighted f c - shift +
      e*isentropic m r.o.d + e*(m.input r.o.d-q) ∧ 0 < shift := by
  intro r f c T e g m shift
  constructor
  · refine (rectangle_front_work (Rail.AppMaterial.packet r (coefficient z) f c)
      (length_pos h) (duration_pos h) (duration_le h) q).2.trans ?_
    unfold workCeiling coldWork shift reduction g m
    rw [gas_isentropic,gas_acceleration,←work_isentropic _ r.o.rise.le,
      Rail.work_split,Rail.stress_power]
    unfold e
    ring
  have hp : c.R/2 < lowerWeighted f c := (Rail.ArcProfile.phase_bounds (design h) c.radius).1
  exact mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two (duration_pos h)) (Rim.gap_pos c))
    (div_pos r.o.rise (g.Z_pos r.o.rise.le))) ((half_pos c.radius).trans hp)

theorem app_range (hq : q ∈ Ioo 0 (cap (rig h))) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let T := (z.duration:ℝ)
    let w := 2*T*c.R*cap r
    let lo := frontFloor r f c T
    let hi := workCeiling r f c T
    (read h q).front ∈ Ioo lo (lo + w) ∧ (read h q).work ∈ Ioo (hi - w) hi := by
  intro r f c T w lo hi
  obtain ⟨ha,hb⟩ := rectangle_front_work (Rail.AppMaterial.packet r (coefficient z) f c)
    (length_pos h) (duration_pos h) (duration_le h) q
  have he := mul_pos (mul_pos zero_lt_two (duration_pos h)) c.radius
  have hp := mul_pos he hq.1
  have ht := mul_lt_mul_of_pos_left hq.2 he
  exact ⟨ha.symm ▸ ⟨lt_add_of_pos_right _ hp,add_lt_add_left ht _⟩,
    hb.symm ▸ ⟨sub_lt_sub_left ht _,sub_lt_self _ hp⟩⟩

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.section_data
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_front
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_front_parts
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_work
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_range
