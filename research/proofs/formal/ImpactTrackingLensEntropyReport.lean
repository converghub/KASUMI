import ImpactTrackingLensEntropyTop

/-! Entropy observations of the substituted solution. The values are evaluated on the moving box with the original one-sided traces, including those of the reinforced phases. -/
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

def entropyFront (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) :=
  area (shock r.D) (jump (Rim.entropyCurrent r c i) ∘ Rail.Window.boundary r f c S)
    (Control.unit (slab 0 T (tracking r c L)))

def entropySeams (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) :=
  ∑ j : Bool, surface (Reinforced.mesh S (Rim.stack r f c j))
    (jump (Rim.entropyCurrent r c i)) (Rail.cutTrace r j (Control.unit (slab 0 T (tracking r c L))))

def netEntropy (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) :=
  net (experiment r f c S) (Rim.entropyCurrent r c i) (slab 0 T (tracking r c L)) (fun _ => 1)

def entropyOut (r : Rig) (f : Profile) (c : Arc) (i : Bool) (L T : ℝ) :=
  entropyShock r f c i T + entropyTop r c i L T

structure EntropyReport (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) : Prop where
  front : entropyFront r f c S i L T = entropyShock r f c i T
  seam : entropySeams r f c S i L T = entropySlip r c i L T
  bulk : Flow.component (experiment r f c S) (Rim.volumeEntropy i)
    (Control.unit (slab 0 T (tracking r c L))) = entropyBulk r c i L T
  top : entropyPanel r f c S i L T = entropyTop r c i L T
  balance : netEntropy r f c S i L T = entropyShock r f c i T +
    entropySlip r c i L T + entropyBulk r c i L T
  value : netEntropy r f c S i L T = entropyOut r f c i L T
  positive : 0 < entropyShock r f c i T ∧ 0 < entropySlip r c i L T ∧ 0 < entropyBulk r c i L T

theorem front_integral (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) :
    entropyFront r f c S i L T =
      area (shock r.D) (jump (Rim.entropyCurrent r c i) ∘ Rim.longitudinalFace r f c)
        (Control.unit (slab 0 T (tracking r c L))) := by
  simp only [entropyFront,area,Function.comp_apply,Rail.Window.boundary,Reinforced.meet_mesh]
  rfl

theorem mass_temp_pos (r : Rig) (j : Bool) : 0 < massTemp r j :=
  div_pos (Rail.density_pos r j) (temperature_pos _)

theorem through_pos (r : Rig) (c : Arc) (hL : 0 < L) (hT : 0 < T) (i : Bool) :
    0 < entropySlip r c i L T :=
  div_pos (mul_pos (mul_pos (mul_pos c.radius hL) (add_pos (mass_temp_pos r false) (mass_temp_pos r true)))
    (mul_pos (mul_pos (mul_pos hT r.d.viscosity) r.d.shear) r.d.slip))
    (by cases i <;> norm_num [sign])

theorem seams_split (r : Rig) (f : Profile) (c : Arc) (S : Material) (i : Bool) (L T : ℝ) :
    surface (experiment r f c S) (jump (Rim.entropyCurrent r c i))
      (Control.unit (slab 0 T (tracking r c L))) =
      entropyFront r f c S i L T + entropySeams r f c S i L T := by
  rw [experiment,Rim.mesh,Reinforced.mesh,surface_split,entropySeams,Fintype.sum_bool]
  rw [add_comm (_+_),add_comm (surface _ _ _) (surface _ _ _)]
  rfl

include hp in
theorem entropy_report (same : r.material true = r.material false) (hL : 0 < L)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (i : Bool) : EntropyReport r f c S i L T := by
  have s : Rim.Sample r c (tracking r c L) 0 T := Rail.AppMaterial.moving hL hT ht
  have ha := entropy_shock r f c i same hL hT
  have hb := entropy_bulk r f c i same hL hT ht
  have hc := entropy_surface r f c i same hL hT
  have hn := Rim.entropy_net r f c i _ s.compact s.inside
  rw [hb,hc,add_comm] at hn
  have hnet : netEntropy r f c S i L T =
      entropyShock r f c i T + entropySlip r c i L T + entropyBulk r c i L T := by
    rw [netEntropy,experiment,Reinforced.net_eq (C := Rim.entropyCurrent r c i) hp (fun _ _ => rfl)]
    exact hn
  refine ⟨(front_integral _ _ _ _ _ _ _).trans ha,?_,?_,entropy_top hp same hL hT i,hnet,?_,?_⟩
  · apply add_left_cancel (a := entropyShock r f c i T)
    have he := seams_split r f c S i L T
    rw [front_integral,ha,experiment,
      Reinforced.surfaces (F := jump (Rim.entropyCurrent r c i)) hp (fun _ => rfl)] at he
    exact he.symm.trans hc
  · rw [experiment,Reinforced.components (V := Rim.volumeEntropy i) _ _ (fun _ => rfl)]
    exact hb
  · rw [hnet,entropyBulk,entropyOut]
    ring
  rw [←ha,←hb]
  exact ⟨Rim.entropy_front_pos r f c i (Rim.sees s),through_pos r c hL hT i,
    Rim.entropy_volume_pos r f c i (Rim.sees s) (unit_support.trans s.inside)⟩

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.front_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.mass_temp_pos
#print axioms Kasumi.Impact.Atlas.TrackingLens.through_pos
#print axioms Kasumi.Impact.Atlas.TrackingLens.seams_split
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_report
