import ImpactCylinderRimPhysical

/-! Homogeneity with respect to the observed transverse band. Arbitrary
additional frame changes leave the reconstructed heat rows unchanged. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

def shockSlice (r : Rig) (f : Profile) (c : Arc) (T : ℝ) (y : Fin 2 → ℝ) :=
  2*(Rail.wave r f ![y 0,0,y 1,0]).shock *
    ({w : Fin 2 → ℝ | w 0 ∈ Ioo 0 T ∧ w 1 ∈ Ioo (-2-c.R) 2}).indicator (fun _ => (1:ℝ)) y

variable {r} {a b T u z : ℝ}

theorem shock_slice (hD : r.D = 0) (y : Vec) :
    2*(Rail.wave r f (face (shock r.D) y)).shock *
      lensTest rectangular c T a b (face (shock r.D) y) =
    (Ioo a b).indicator (fun _ => (1:ℝ)) (y 2) * shockSlice r f c T (base y) := by
  have hv : (Rail.wave r f (face (shock r.D) y)).shock =
      (Rail.wave r f ![y 0,0,y 1,0]).shock := by
    rw [Curved.shock_face]
    simp [Rail.wave,hD]
    split
    · simp [Curved.waveRate,Flow.physical,Crossing.heat_formula]
    rfl
  rw [hv]
  classical
  simp only [lensTest,Control.unit,indicator_apply,lens_mem,Curved.shock_face,shockSlice]
  simp [hD,rectangular,base,indicator_apply]
  split_ifs <;> tauto

theorem front_length (hD : r.D = 0) (h : a < b) :
    (report r f c v T a b).front = (b-a) * ∫ y, shockSlice r f c T y := by
  rw [← (flat_channels f v c hD).1,Rail.shock_integral,area]
  simp only [shock_slice f c hD]
  have hh := separate ((Ioo a b).indicator (fun _ => (1:ℝ))) (shockSlice r f c T)
  rw [open_length a b h] at hh
  exact hh

theorem width_scale (w : Vec) (hD : r.D = 0) (h : a < b) (k : u < z) (hT : 0 < T) :
    (b-a) • physicalChannels (report r f c w T u z) =
      (z-u) • physicalChannels (report r f c v T a b) := by
  obtain ⟨hd,hf,hs,hl⟩ := chamber_laws f c v hD h hT
  obtain ⟨hd',hf',hs',hl'⟩ := chamber_laws f c w hD k hT
  funext i
  fin_cases i <;> simp [physicalChannels,front_length f c v hD h,front_length f c w hD k,
    hd,hf,hs,hl,hd',hf',hs',hl',blockMass] <;> ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.shock_slice
#print axioms Kasumi.Impact.Atlas.Cylinder.front_length
#print axioms Kasumi.Impact.Atlas.Cylinder.width_scale
