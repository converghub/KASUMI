import ImpactTrackingLensSection

/-! Area integrals of the reference front and its pressure work. A dependence on the arc cut remains in the work, while the shock heat factor is common to both cold phases. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.ArcProfile (above)
open Rail.Stability (exposure)
variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) {T L : ℝ}


def weighted (f : Profile) (c : Arc) := Rail.ArcProfile.reading (Rail.ArcProfile.strip c.R) f.u
def upperWeighted (f : Profile) (c : Arc) := Rail.ArcProfile.reading (above c.R) f.u
def lowerWeighted (f : Profile) (c : Arc) := Rail.ArcProfile.reading (Rail.ArcProfile.lower c.R) f.u
def inverseWeighted (f : Profile) (c : Arc) :=
  Rail.ArcProfile.reading (Rail.ArcProfile.strip c.R) (fun y => (f.u y)⁻¹)

theorem weights : upperWeighted f c = weighted f c - lowerWeighted f c :=
  Rail.ArcProfile.partition c.radius f.smooth.continuous

theorem const_weight (a b d e : ℝ) :
    sectionValue c (fun y => a * f.u y) (fun y => b * f.u y) (fun _ => d) (fun _ => e) =
      a * upperWeighted f c + b * lowerWeighted f c + c.R*(d+e) := by
  simp only [sectionValue,upperWeighted,lowerWeighted,Rail.ArcProfile.reading,integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem wave_shock (x : Vec) :
    2 * (Rail.wave r f (face (shock r.D) x)).shock =
      stackValue c (fun y => 2 * Crossing.heatFactor r.p * f.u y)
        (fun y => 2 * Crossing.heatFactor r.p * f.u y)
        (fun _ => 2 * r.o.loss (r.material false).g.γ)
        (fun _ => 2 * Rail.Stability.reference r) (x 2,x 1) := by
  simp only [Rail.wave,Curved.shock_face,stackValue,Matrix.cons_val,ite_self]
  split_ifs <;> simp [Rail.frontRate,Curved.waveRate,Flow.physical,Crossing.heat_formula,
    Rail.Stability.reference,mul_assoc]

theorem wave_work (x : Vec) :
    2 * (Rim.wave r f c (face (shock r.D) x)).work =
      stackValue c (fun y => 2 * Crossing.reversibleFactor r.p * f.u y)
        (fun y => 2 * Offset.workFactor (Rim.gap c) r.p * f.u y)
        (fun _ => 2 * (Rail.stressRise r - r.o.loss (r.material false).g.γ))
        (fun _ => 2 * (Rail.stressRise r - Rail.Stability.reference r)) (x 2,x 1) := by
  simp only [Rim.wave,Rim.level_eq,sub_nonpos,Rail.wave,Curved.shock_face,stackValue,Matrix.cons_val]
  have hm : x 1 ≤ height c.R (x 2) → x 1 ≤ 0 :=
    fun h => h.trans (by linarith [height_lt c.R c.radius (x 2)])
  split_ifs <;> first | tauto | simp [Rail.frontRate,Curved.waveRate,Flow.physical,
    Crossing.work_formula,Offset.wave_work,Offset.work_formula,Rail.Stability.reference,mul_assoc]

def reduction (r : Rig) (f : Profile) (c : Arc) (T : ℝ) :=
  2*T*Rim.gap c * (r.p.M * (1 - 1 / (Crossing.down r.p).m)) * lowerWeighted f c

def coldFront (r : Rig) (f : Profile) (c : Arc) (T : ℝ) :=
  2*T*Crossing.heatFactor r.p * weighted f c

def coldWork (r : Rig) (f : Profile) (c : Arc) (T : ℝ) :=
  2*T*Crossing.reversibleFactor r.p * weighted f c - reduction r f c T

theorem shock_zero (hT : 0 < T) :
    Rail.heats r f (mask r c g T (-(c.R/2)) (c.R/2)) 0 =
      coldFront r f c T + 2*T*c.R*(r.o.loss (r.material false).g.γ + Rail.Stability.reference r) := by
  rw [Rail.shock_integral,moving_cross_section c r g hT
    (continuous_const.mul f.smooth.continuous) (continuous_const.mul f.smooth.continuous)
    continuousOn_const continuousOn_const (wave_shock r f c),const_weight,weights,coldFront]
  ring

theorem work_zero (hT : 0 < T) :
    Rim.work r f c (mask r c g T (-(c.R/2)) (c.R/2)) =
      coldWork r f c T + 2*T*c.R*(2*Rail.stressRise r -
        r.o.loss (r.material false).g.γ - Rail.Stability.reference r) := by
  rw [Rim.work_integral,moving_cross_section c r g hT
    (continuous_const.mul f.smooth.continuous) (continuous_const.mul f.smooth.continuous)
    continuousOn_const continuousOn_const (wave_work r f c),const_weight,weights,coldWork,
    reduction,Offset.workFactor]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.weights
#print axioms Kasumi.Impact.Atlas.TrackingLens.const_weight
#print axioms Kasumi.Impact.Atlas.TrackingLens.wave_shock
#print axioms Kasumi.Impact.Atlas.TrackingLens.wave_work
#print axioms Kasumi.Impact.Atlas.TrackingLens.shock_zero
#print axioms Kasumi.Impact.Atlas.TrackingLens.work_zero
