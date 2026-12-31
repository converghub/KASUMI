import ImpactTrackingLensShockEntropy

/-! Entropy flux on the internal slip sheet in both compressed states. The curved and flat free interfaces have zero entropy jump. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


def massTemp (r : Rig) (j : Bool) :=
  Rail.density r j / temperature (Rail.phase r false j)

def massOverTemp (r : Rig) (c : Arc) (L : ℝ) :=
  c.R*L*(massTemp r false + massTemp r true)

def throughSlip (r : Rig) (i : Bool) :=
  r.d.ν*r.d.α*r.d.V / (3 + sign i)

def entropySlip (r : Rig) (c : Arc) (i : Bool) (L T : ℝ) :=
  massOverTemp r c L * (T*r.d.ν*r.d.α*r.d.V) / (3 + sign i)

theorem local_slip (same : r.material true = r.material false) (x : X) (hy : x 2 = 1) :
    Rail.slipEntropy r i j x = massTemp r j * throughSlip r i := by
  rw [((Rail.perfect_slip_iff r).mpr same i j x hy).2.2.1,Rail.frictionHeat,
    massTemp,throughSlip]
  change _ / (temperature (Rail.phase r false j) * (4-x 2+sign i)) = _
  rw [hy,show (4:ℝ)-1=3 by norm_num,div_mul_eq_div_div]
  ring

theorem slip_branch (same : r.material true = r.material false) (φ : Scalar) :
    surface (Rim.stack r f c j) (jump (Rim.entropyCurrent r c i)) φ =
      area (Rail.plane 1) (fun _ => massTemp r j * throughSlip r i) φ := by
  have he : jump (Rim.entropyCurrent r c i) ∘ Rim.arcFace r f c j = 0 :=
    funext (Rim.arc_entropy r f c i j)
  have hf : jump (Rim.entropyCurrent r c i) ∘ Rim.freeFace r f c j = 0 :=
    funext (Rim.free_entropy r f c i j)
  have hs : jump (Rim.entropyCurrent r c i) ∘ Rail.slipFace r j =
      fun _ => massTemp r j * throughSlip r i :=
    funext fun y => (Rim.slip_entropy r c i j y).trans
      (local_slip r i j same _ (Rail.plane_height _ _))
  have hy (y : Vec) : face (Rail.plane 1) y ∈ side (Rail.plane 0) 1 := by
    simp [side,Rail.plane_level,Rail.plane_height]
  simp only [Rim.arcFace,Rim.freeFace,Rail.slipFace,Rim.lower,Rail.top] at he hf hs
  simp only [Rim.stack,Rim.lower,Rail.top,surface_split,surface_leaf,zero_add,he,hf,hs]
  simp [area,indicator_of_mem (hy _)]

theorem entropy_seam (same : r.material true = r.material false)
    (hL : 0 < L) (hT : 0 < T) :
    surface (Rim.stack r f c j) (jump (Rim.entropyCurrent r c i))
      (Rail.cutTrace r j (Control.unit (slab 0 T (tracking r c L)))) =
    massTemp r j * throughSlip r i * c.R*T*L := by
  rw [slip_branch _ _ _ _ _ same,flat_mask _ _ hL,area,integral_const_mul]
  simp only [cut_sheet,Boost.chart_integral]
  let g := scale hL rectangular
  have he := Cylinder.separate ((Ioo (-(c.R/2)) (c.R/2)).indicator (fun _ => (1:ℝ)))
    (fun y => (Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
      (halfRange j (g.span 1)).indicator (fun _ => (1:ℝ)) (y 1))
  rw [coordinates,half_integral j _ (g.positive _),
    open_length _ _ (span_band c).ordered,open_length 0 T hT,sub_zero] at he
  refine (congrArg (massTemp r j * throughSlip r i * ·) he).trans ?_
  simp only [g,scale,rectangular]
  ring

theorem entropy_surface (same : r.material true = r.material false)
    (hL : 0 < L) (hT : 0 < T) :
    surface (Rim.mesh r f c) (jump (Rim.entropyCurrent r c i))
      (Control.unit (slab 0 T (tracking r c L))) =
      entropyShock r f c i T + entropySlip r c i L T := by
  rw [Rim.mesh,surface_split]
  let φ := Control.unit (slab 0 T (tracking r c L))
  change surface _ _ (Rail.cutTrace r false φ) + surface _ _ (Rail.cutTrace r true φ) +
    area _ (jump (Rim.entropyCurrent r c i) ∘ Rim.longitudinalFace r f c) _ = _
  unfold φ
  rw [entropy_seam _ _ _ _ _ same hL hT,entropy_seam _ _ _ _ _ same hL hT,
    entropy_shock _ _ _ _ same hL hT,entropySlip,massOverTemp,throughSlip]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.local_slip
#print axioms Kasumi.Impact.Atlas.TrackingLens.slip_branch
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_seam
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_surface
