import ImpactTrackingLensFaces

/-! Geometry of the six actual trace integrals. A later upper wall owns the meeting edge, whereas a previous wall clips by a strict inequality. -/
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


def viewport (u : Cut) (T : ℝ) : Set Vec :=
  {y | y ∈ visible u.wall u.later ∧ face u.wall.g y ∈ cell u.prior ∧
    face u.wall.g y 0 ∈ Ioo 0 T}

def inwardCurrent (C : Flow.State Bool → Current) (p : Flow.Mesh Bool) (k : Slot) (u : Cut) (y : Vec) :=
  C (near u.wall.g u.wall.s p y) k (face u.wall.g y)

theorem trace_form (C : Flow.State Bool → Current) (p : Flow.Mesh Bool) (T : ℝ) {k : Slot} {t : ℝ} (u : Cut)
    (h : u.wall.g = Control.plane k t) :
    normalFlow C p T u = -u.wall.s * ∫ y, (viewport u T).indicator (inwardCurrent C p k u) y := by
  classical
  rw [normalFlow,outgoing,area,clip_eq]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [Control.inside,actual,normal,h,plane_work,inwardCurrent,viewport,indicator_apply,mem_setOf_eq,mem_Ioo]
  split_ifs <;> first | tauto | simp

theorem plane_look {a b : Slot} (ha : a ≠ b) (u v s : ℝ) (y : Vec) :
    look (Control.plane a u) (Control.plane b v) s y = face (Control.plane a u) y b - v := by
  rw [look]
  change (if face (Control.plane a u) y b - v = 0 then
    s * dx a (level (Control.plane b v)) (face (Control.plane a u) y) else _) = _
  rw [level_plane,if_neg ha,mul_zero]
  split <;> first | rfl | exact Eq.symm (by assumption)

theorem behind {a : Slot} {u v : ℝ} (h : u < v) (y : Vec) :
    y ∈ Control.inclusion (lower a u) (upper a v) := by
  have he : level (Control.plane a v) (face (Control.plane a u) y) = u-v :=
    congrArg (· - v) (ins_self a u y)
  norm_num [Control.inclusion,lower,upper,look,he,(sub_neg.mpr h).ne,sub_nonpos.mpr h.le]

theorem plane_x (u : ℝ) (y : Vec) :
    face (Control.plane 1 u) y = ![y 0,u,y 1,y 2] := by
  funext k
  fin_cases k <;> rfl

theorem plane_y (u : ℝ) (y : Vec) :
    face (Control.plane 2 u) y = ![y 0,y 1,u,y 2] := by
  funext k
  fin_cases k <;> rfl

theorem plane_z (u : ℝ) (y : Vec) :
    face (Control.plane 3 u) y = ![y 0,y 1,y 2,u] := by
  funext k
  fin_cases k <;> rfl

theorem x_visible (hL : 0 < L) (T : ℝ) (y : Vec) :
    y ∈ viewport (cuts c L 0 j) T ↔
      y 0 ∈ Ioo 0 T ∧ (y 2,y 1) ∈ transverse c := by
  have hl : -L < L := by linarith
  have he := behind (a := 1) hl y
  cases j <;> simp +decide only [viewport,cuts,if_true,if_false,Bool.false_eq_true,visible,
    cell,after_eq,before_eq,mem_inter_iff,mem_univ,mem_setOf_eq,he,true_and,and_true]
  all_goals simp only [mem_setOf_eq,Control.inclusion,lower,upper,
    plane_look (by decide : (1:Slot) ≠ 2),plane_look (by decide : (1:Slot) ≠ 3),
    plane_x,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    transverse,Rail.ArcProfile.lowerY,mem_prod,mem_Ioc,hl,true_and,and_true,sub_nonpos,not_le]
  all_goals norm_num
  all_goals tauto

theorem y_visible (L : ℝ) (T : ℝ) (y : Vec) :
    y ∈ viewport (cuts c L 1 j) T ↔
      y 0 ∈ Ioo 0 T ∧ y 1 ∈ Ioo (-L) L ∧ y 2 ∈ Ioc (-(c.R/2)) (c.R/2) := by
  have hl : -2-c.R < 2 := by linarith [c.radius]
  have he := behind (a := 2) hl y
  cases j <;> simp +decide only [viewport,cuts,if_true,if_false,Bool.false_eq_true,visible,
    cell,after_eq,before_eq,mem_inter_iff,mem_univ,mem_setOf_eq,he,true_and,and_true]
  all_goals simp only [mem_setOf_eq,Control.inclusion,lower,upper,
    plane_look (by decide : (2:Slot) ≠ 3),plane_y,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,mem_Ioo,mem_Ioc,hl,true_and,and_true,sub_nonpos,not_le]
  all_goals norm_num
  all_goals tauto

theorem z_visible (L T : ℝ) (y : Vec) :
    y ∈ viewport (cuts c L 2 j) T ↔
      y 0 ∈ Ioo 0 T ∧ y 1 ∈ Ioo (-L) L ∧ y 2 ∈ Ioo (-2-c.R) 2 := by
  have hl : -(c.R/2) < c.R/2 := by linarith [c.radius]
  have he := behind (a := 3) hl y
  cases j <;> simp +decide only [viewport,cuts,if_true,if_false,Bool.false_eq_true,visible,
    cell,after_eq,before_eq,mem_inter_iff,mem_univ,mem_setOf_eq,he,true_and,and_true]
  all_goals simp only [mem_setOf_eq,plane_z,lower,upper,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,mem_Ioo,hl,true_and,and_true]
  all_goals tauto

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.trace_form
#print axioms Kasumi.Impact.Atlas.TrackingLens.plane_look
#print axioms Kasumi.Impact.Atlas.TrackingLens.behind
#print axioms Kasumi.Impact.Atlas.TrackingLens.plane_x
#print axioms Kasumi.Impact.Atlas.TrackingLens.plane_y
#print axioms Kasumi.Impact.Atlas.TrackingLens.plane_z
#print axioms Kasumi.Impact.Atlas.TrackingLens.x_visible
#print axioms Kasumi.Impact.Atlas.TrackingLens.y_visible
#print axioms Kasumi.Impact.Atlas.TrackingLens.z_visible
