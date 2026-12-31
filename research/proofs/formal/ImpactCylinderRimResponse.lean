import ImpactCylinderRimSeam
import ImpactCylinderRimMoments

/-! Forward law for a general shape. A single scalar observation is a
linear measurement of the five distinct physical heat integrals on the
reference chamber. No calibration solution is used. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

variable {r c} {T a b : ℝ}

theorem flat_test (c : Arc) (hD : r.D = 0) :
    lensTest rectangular c T a b = Control.unit (slab 0 T (sides r c T a b)) := by
  have he : cell (slab 0 T (lensWalls rectangular c a b)) =
      cell (slab 0 T (sides r c T a b)) := by
    ext x
    rw [lens_mem]
    simp [sides,slab,box,cell,after_eq,before_eq,hD,rectangular]
    tauto
  rw [lensTest,Control.unit,Control.unit,he]

theorem flat_channels (c : Arc) (hD : r.D = 0) :
    let y := Rail.heats r f (lensTest rectangular c T a b)
    let m := report r f c v T a b
    y 0 = m.front ∧ y 1 = m.drag ∧ y 2 = m.fluid ∧ y 3 = m.solid ∧ y 4 = m.slip := by
  rw [flat_test c hD,← Rim.heats_eq r f c,band_report]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def matrixRead (g : Lens) (c : Arc) (m : Balance.Ledger) :=
  m.front + sectionMoment g c driftZone/2 * m.drag +
    3*sectionMoment g c (lossZone false) * m.fluid +
    3/7*sectionMoment g c (lossZone true) * m.solid + g.span 1 * m.slip

theorem shape_response (g : Lens) (hD : r.D = 0) (hb : Band c a b)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    thermalRead g r f c v T a b = matrixRead g c (report r f c v T a b) := by
  obtain ⟨hf,hd,hu,hs,hl⟩ := flat_channels f v (T:=T) (a:=a) (b:=b) c hD
  have hv (k : Bool) (l : Lens) :
      Rail.heats r f (lensTest l c T a b) (if k then 3 else 2) =
        sectionScale r T a b (layerWeight r k) * sectionMoment l c (lossZone k) := by
    cases k
    · exact volume_loss f c false l hD hb.ordered
    exact volume_loss f c true l hD hb.ordered
  have h₀ (l : Lens) : Rail.heats r f (lensTest l c T a b) 2 = _ := hv false l
  have h₁ (l : Lens) : Rail.heats r f (lensTest l c T a b) 3 = _ := hv true l
  obtain ⟨hr₀,hr₁,hr₂⟩ := rectangle_moments c
  rw [lens_heat f v g hb ht,Fin.sum_univ_five,matrixRead,← hf,← hd,← hu,← hs,← hl,
      lens_shock f c g hD,lens_slip f c g hD hT hb.ordered]
  simp only [volume_drag f c _ hD hb.ordered,h₀,h₁,hr₀,hr₁,hr₂]
  ring

theorem baseline_read (hD : r.D = 0) (hb : Band c a b)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    thermalRead rectangular r f c v T a b = Control.total (report r f c v T a b) := by
  obtain ⟨h₀,h₁,h₂⟩ := rectangle_moments c
  rw [shape_response f v _ hD hb hT ht,matrixRead,h₀,h₁,h₂,Control.total]
  simp only [rectangular]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.flat_test
#print axioms Kasumi.Impact.Atlas.Cylinder.flat_channels
#print axioms Kasumi.Impact.Atlas.Cylinder.shape_response
#print axioms Kasumi.Impact.Atlas.Cylinder.baseline_read
