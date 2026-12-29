import ImpactCylinderRimLens

/-! The shock functional is invariant under every positive shape. The
slip sheet reads out just the value of the shape on the material seam. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

variable (g : Lens) {r} {T a b : ℝ}

theorem lens_shock (hD : r.D = 0) :
    Rail.heats r f (lensTest g c T a b) 0 =
      Rail.heats r f (lensTest rectangular c T a b) 0 := by
  rw [Rail.shock_integral,Rail.shock_integral]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => congrArg (2 * (Rail.wave r f (face (shock r.D) y)).shock * ·) ?_
  classical
  change lensTest g c T a b (face (shock r.D) y) =
    lensTest rectangular c T a b (face (shock r.D) y)
  rw [lensTest,lensTest,Control.unit,Control.unit,indicator_apply,indicator_apply]
  simp [lens_mem,Curved.shock_face,hD,neg_lt_zero.mpr (g.positive (y 1)),g.positive,rectangular]

def halfRange (j : Bool) (w : ℝ) := if j then Ioo 0 w else Ioo (-w) 0

theorem half_integral (h : ℝ) (hh : 0 < h) :
    (∫ u, (halfRange j h).indicator (fun _ => (1:ℝ)) u) = h := by
  cases j
  · simpa [halfRange] using open_length (-h) 0 (neg_lt_zero.mpr hh)
  simpa [halfRange] using open_length 0 h hh

theorem indicator_product (p q u z w : Prop) [Decidable p] [Decidable q]
    [Decidable u] [Decidable z] [Decidable w] (h : p ∧ q ↔ u ∧ z ∧ w) :
    (if p then if q then (1:ℝ) else 0 else 0) =
      (if u then 1 else 0) * ((if z then 1 else 0) * (if w then 1 else 0)) := by
  rw [← ite_and,if_congr h rfl rfl]
  by_cases hu : u
  · by_cases hz : z <;> simp [hu,hz]
  simp [hu]

theorem seam_cut (hD : r.D = 0) (y : Vec) :
    Rail.cutTrace r j (lensTest g c T a b) (face (Rail.plane 1) y) =
      (Ioo a b).indicator (fun _ => (1:ℝ)) (y 2) *
        ((Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
          (halfRange j (g.span 1)).indicator (fun _ => (1:ℝ)) (y 1)) := by
  have h₀ : face (Rail.plane 1) y 0 = y 0 := ins_other 2 _ y 0
  have h₁ : face (Rail.plane 1) y 1 = y 1 := ins_other 2 _ y 1
  have h₂ : face (Rail.plane 1) y 3 = y 2 := ins_other 2 _ y 2
  have h₃ : -2-c.R < 1 := by linarith [c.radius]
  have he : (face (Rail.plane 1) y ∈ side (shock r.D) (if j then 1 else -1) ∧
      face (Rail.plane 1) y ∈ cell (slab 0 T (lensWalls g c a b))) ↔
      y 2 ∈ Ioo a b ∧ y 0 ∈ Ioo 0 T ∧ y 1 ∈ halfRange j (g.span 1) := by
    cases j <;> simp [lens_mem,side,Curved.shock_level,hD,h₀,h₁,h₂,Rail.plane_height,
      h₃,halfRange]
    · have hl : y 1 < 0 → y 1 < g.span 1 := fun hy => hy.trans (g.positive _)
      tauto
    have hu : 0 < y 1 → -g.span 1 < y 1 := fun hy => (neg_lt_zero.mpr (g.positive _)).trans hy
    tauto
  classical
  simp only [Rail.cutTrace,lensTest,Control.unit,indicator_apply]
  exact indicator_product _ _ _ _ _ he

theorem seam_formula (hD : r.D = 0) (hT : 0 < T) (h : a < b) :
    Rail.seamPart r j (lensTest g c T a b) =
      2*Rail.frictionHeat r j * ((b-a) * (T * g.span 1)) := by
  rw [Rail.seamPart,area,integral_const_mul]
  simp only [seam_cut c j g hD]
  have he := separate ((Ioo a b).indicator (fun _ => (1:ℝ)))
    (fun y => (Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
      (halfRange j (g.span 1)).indicator (fun _ => (1:ℝ)) (y 1))
  rw [coordinates,half_integral j _ (g.positive _),open_length a b h,open_length 0 T hT,
    sub_zero] at he
  exact congrArg (2 * Rail.frictionHeat r j * ·) he

theorem lens_slip (hD : r.D = 0) (hT : 0 < T) (h : a < b) :
    Rail.heats r f (lensTest g c T a b) 4 =
      g.span 1 * Rail.heats r f (lensTest rectangular c T a b) 4 := by
  rw [Rail.slip_integral,Rail.slip_integral]
  simp only [seam_formula _ _ _ hD hT h,rectangular]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.lens_shock
#print axioms Kasumi.Impact.Atlas.Cylinder.half_integral
#print axioms Kasumi.Impact.Atlas.Cylinder.indicator_product
#print axioms Kasumi.Impact.Atlas.Cylinder.seam_cut
#print axioms Kasumi.Impact.Atlas.Cylinder.seam_formula
#print axioms Kasumi.Impact.Atlas.Cylinder.lens_slip
