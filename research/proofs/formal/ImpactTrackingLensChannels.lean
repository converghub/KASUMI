import ImpactTrackingLensBulk
import ImpactTrackingLensSeam
import ImpactTrackingLensBalance

/-! Four separable responses and one common front value for every shape. Only the thermal discontinuity uses the prescribed downstream heat rate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.Stability (heat Models curved arcBook)
open Rail.Window (report)
open Reinforced (Material experiment)

variable {r : Rig} {f : Profile} {c : Arc} {T L a b q : ℝ} {S : Material}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))

def frontAmount (r : Rig) (f : Profile) (c : Arc) (T a b q : ℝ) :=
  Rail.heats r f (mask r c rectangular T a b) 0 +
    (q - Rail.Stability.reference r)*(2*T*(b-a))

include hp

theorem entries (g : Lens) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    let d := report r f c S (moving r c g a b) 0 T q
    d.front = frontAmount r f c T a b q ∧
    d.drag = sectionScale r T a b (driftWeight r)*sectionMoment g c driftZone ∧
    d.fluid = sectionScale r T a b (layerWeight r false)*sectionMoment g c (lossZone false) ∧
    d.solid = sectionScale r T a b (layerWeight r true)*sectionMoment g c (lossZone true) ∧
    d.slip = blockMass r a b * r.d.ν * T * r.d.α * r.d.V * g.span 1 := by
  dsimp only
  rw [unchanged hp,Rail.Stability.arc_shift f c (sample g hb hT ht)]
  let φ := mask r c g T a b
  change Rim.heats r f c φ 0 + (q-Rail.Stability.reference r) * Rail.Stability.exposure r φ = _ ∧
    Rim.heats r f c φ 1 = _ ∧ Rim.heats r f c φ 2 = _ ∧ Rim.heats r f c φ 3 = _ ∧
    Rim.heats r f c φ 4 = _
  rw [Rim.heats_eq r f c φ]
  refine ⟨?_,drag r f c g hb.ordered,viscous r f c g false hb.ordered,
    viscous r f c g true hb.ordered,slip r f c g hT hb.ordered⟩
  unfold φ
  rw [frontAmount,front r f c g rectangular,exposure_eq r c g hT hb.ordered]

theorem flat (hL : 0 < L) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (q : ℝ) :
    let d := report r f c S (moving r c (scale hL rectangular) a b) 0 T q
    let B := L * blockMass r a b
    d.front = frontAmount r f c T a b q ∧
    d.drag = B * r.d.W^2 * (1-Real.exp (-2*T)) ∧
    d.fluid = B * r.d.α^2 * r.d.ν * T / 3 ∧
    d.solid = B * r.d.α^2 * (r.d.ν-r.d.k*T/2) * T * 7/3 ∧
    d.slip = B * r.d.ν * r.d.α * r.d.V * T := by
  intro d B
  obtain ⟨hf,hd,hl,hs,hv⟩ := entries hp (scale hL rectangular) hb hT ht q
  obtain ⟨h₀,h₁,h₂⟩ := rectangle_moments c
  refine ⟨hf,?_,?_,?_,?_⟩
  · refine hd.trans ?_
    have hw : (∫ t, (Ioo 0 T).indicator (driftWeight r) t) =
        r.d.W^2 - Rail.drift r.d T^2 := drag_time r hT
    have he : Real.exp (-T)^2 = Real.exp (-2*T) := by
      rw [←Real.exp_nat_mul]
      norm_num
    rw [scale_integral hL,h₀,sectionScale,hw,Rail.drift,mul_pow,he]
    unfold B blockMass
    ring
  · refine hl.trans ?_
    rw [scale_integral hL,h₁,sectionScale,layer_time r false T hT]
    simp [B,blockMass,Rail.modulus]
    ring
  · refine hs.trans ?_
    rw [scale_integral hL,h₂,sectionScale,layer_time r true T hT]
    simp [B,blockMass,Rail.modulus]
    ring
  refine hv.trans ?_
  simp [scale,rectangular,B]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.entries
#print axioms Kasumi.Impact.Atlas.TrackingLens.flat
