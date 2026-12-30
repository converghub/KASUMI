import ImpactTrackingLensVertical
import ImpactTrackingLensEntropyFrame
import ImpactTrackingLensEntropyBulk

/-! A direct wall evaluation of the entropy carried by conduction on the top of the solid. The outward reading is obtained independently of the production integrals. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Reinforced (Material experiment)
open Film (sign)
variable {r : Rig} {f : Profile} {c : Arc} {S : Material} {L T : ℝ}
variable (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))


open Rail.AppMaterial (tracking)

def entropyPanel (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) :=
  normalFlow (Rim.entropyCurrent r c i) (experiment r f c S) T
    (shifted (travel r) (cuts c L 1 true))

theorem entropy_upper (r : Rig) (c : Arc) (i j : Bool) (x : X)
    (same : r.material true = r.material false) (hy : x 2 = 2) :
    Rim.entropyCurrent r c i (Rail.layers (rest r) true j) 2 x =
      massTemp r j * (topRate r i (x 0) / (2+sign i)) := by
  have hm : Rail.phase r true j = Rail.phase r false j := by simp only [Rail.phase,same]
  change (Rail.phase r true j).ρ * 0 * _ +
      (Rail.phase r true j).ρ * Rail.exported r.d true i x /
        (temperature (Rail.phase r true j) * (4-x 2+sign i)) = _
  rw [top_export _ _ _ hy,hy,mul_zero,zero_mul,zero_add,Rail.phase_density,hm,
    show (4:ℝ)-2=2 by norm_num,massTemp,div_mul_eq_div_div]
  ring

theorem entropy_top_trace (r : Rig) (f : Profile) (c : Arc) (i : Bool) (L : ℝ)
    (same : r.material true = r.material false) (y : Vec) :
    inwardCurrent (Rim.entropyCurrent r c i) (Rim.mesh (rest r) f c) 2 (cuts c L 1 true) y =
      massTemp r (downstream (y 1)) * (topRate r i (y 0) / (2+sign i)) := by
  let g := Control.plane 2 2
  have hy : face g y 2 = 2 := ins_self _ _ _
  change Rim.entropyCurrent r c i (near g (-1) _ y) 2 (face g y) = _
  rw [top_state,entropy_upper _ _ _ _ _ same hy]
  rfl

include hp in
theorem entropy_top (same : r.material true = r.material false)
    (hL : 0 < L) (hT : 0 < T) (i : Bool) :
    entropyPanel r f c S i L T = entropyTop r c i L T := by
  obtain ⟨hw,ha,hb⟩ := cut_spatial c true L 1
  have he : viewport (cuts c L 1 true) T = column T L (Ioc (-(c.R/2)) (c.R/2)) :=
    Set.ext (y_visible c true L T)
  have hg : (cuts c L 1 true).wall.g = Control.plane 2 2 := rfl
  rw [entropyPanel,transported r f c hp _ (fun _ _ => rfl) (entropy_boost r c i) T _ hw ha hb,
    trace_form _ _ _ _ hg,he,flat_column hL T _ measurableSet_Ioc (massTemp r)
      (fun t => topRate r i t / (2 + sign i)) (fun y _ => entropy_top_trace r f c i L same y),
    integral_div,top_integral r i hT,Real.volume_real_Ioc,max_eq_left (by linarith [c.radius]),
    show (cuts c L 1 true).wall.s = -1 from rfl,entropyTop,massOverTemp]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_upper
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_top_trace
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_top
