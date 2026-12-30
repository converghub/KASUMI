import ImpactTrackingLensGeometry

/-! The shear on the graph of the slip sheet has unit measure factor. The downstream and upstream traces remain separate; their common width is the value of the lens at height one. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}

theorem seam_chart (y : Vec) :
    Boost.chart (travel r) 2 y = ![y 0,y 1-r.D*y 0,y 2] := by
  funext k
  fin_cases k
  · exact Boost.chart_time _ _ _
  · rfl
  change y 2 - 0*y 0 = y 2
  ring

def sideMask (g : Lens) (j : Bool) (T a b : ℝ) (y : Vec) :=
  (Ioo a b).indicator (fun _ => (1:ℝ)) (y 2) *
    ((Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
      (halfRange j (g.span 1)).indicator (fun _ => (1:ℝ)) (y 1))

theorem cut_sheet (y : Vec) :
    Rail.cutTrace r j (mask r c g T a b) (face (Rail.plane 1) y) =
      sideMask g j T a b (Boost.chart (travel r) 2 y) := by
  have h₀ : face (Rail.plane 1) y 0 = y 0 := ins_other 2 _ y 0
  have h₁ : face (Rail.plane 1) y 1 = y 1 := ins_other 2 _ y 1
  have h₂ : face (Rail.plane 1) y 3 = y 2 := ins_other 2 _ y 2
  have h₃ : -2-c.R < 1 := by linarith [c.radius]
  have he : (face (Rail.plane 1) y ∈ side (shock r.D) (if j then 1 else -1) ∧
      face (Rail.plane 1) y ∈ cell (slab 0 T (moving r c g a b))) ↔
      y 2 ∈ Ioo a b ∧ y 0 ∈ Ioo 0 T ∧ y 1 - r.D*y 0 ∈ halfRange j (g.span 1) := by
    cases j <;> simp only [moving_mem,side,Curved.shock_level,h₀,h₁,h₂,
      Rail.plane_height,halfRange,mem_Ioo,mem_setOf_eq,abs_lt]
    · constructor
      · rintro ⟨hw,ht,_,hz,hl,_⟩
        exact ⟨hz,ht,hl,by norm_num at hw;linarith⟩
      · rintro ⟨hz,ht,hl,hu⟩
        exact ⟨by norm_num;linarith,ht,⟨h₃,by norm_num⟩,hz,hl,hu.trans (g.positive _)⟩
    constructor
    · rintro ⟨hw,ht,_,hz,_,hu⟩
      exact ⟨hz,ht,by norm_num at hw;linarith,hu⟩
    rintro ⟨hz,ht,hl,hu⟩
    exact ⟨by norm_num;linarith,ht,⟨h₃,by norm_num⟩,hz,
      (neg_lt_zero.mpr (g.positive _)).trans hl,hu⟩
  classical
  simp only [Rail.cutTrace,mask,Control.unit,indicator_apply,sideMask,seam_chart]
  exact indicator_product _ _ _ _ _ he

theorem slip_sheet (hT : 0 < T) (h : a < b) :
    Rail.seamPart r j (mask r c g T a b) =
      2*Rail.frictionHeat r j * ((b-a)*(T*g.span 1)) := by
  rw [Rail.seamPart,area,integral_const_mul]
  simp only [cut_sheet,Boost.chart_integral]
  have he := Cylinder.separate ((Ioo a b).indicator (fun _ => (1:ℝ)))
    (fun y => (Ioo 0 T).indicator (fun _ => (1:ℝ)) (y 0) *
      (halfRange j (g.span 1)).indicator (fun _ => (1:ℝ)) (y 1))
  rw [coordinates,half_integral j _ (g.positive _),open_length a b h,open_length 0 T hT,
    sub_zero] at he
  exact congrArg (2 * Rail.frictionHeat r j * ·) he

theorem slip (hT : 0 < T) (h : a < b) :
    Rail.heats r f (mask r c g T a b) 4 =
      blockMass r a b * r.d.ν * T * r.d.α * r.d.V * g.span 1 := by
  rw [Rail.slip_integral,slip_sheet _ _ _ _ hT h,slip_sheet _ _ _ _ hT h]
  simp only [blockMass,Rail.frictionHeat]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.seam_chart
#print axioms Kasumi.Impact.Atlas.TrackingLens.cut_sheet
#print axioms Kasumi.Impact.Atlas.TrackingLens.slip_sheet
#print axioms Kasumi.Impact.Atlas.TrackingLens.slip
