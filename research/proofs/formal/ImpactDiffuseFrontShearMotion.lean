import ImpactDiffuseFrontShearGradient

/-!
Global material motion. The compression map is strictly increasing, continuous and invertible.
The transverse shift depends only on time and the first reference coordinate. Gluing both
sides produces a time-preserving homeomorphism of space-time.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (q : ℝ) (Y x : X)

def compress := if q ≤ 0 then q else D.r⁻¹*q
def recover := if q ≤ 0 then q else D.r*q

theorem compress_continuous : Continuous (compress D) :=
  continuous_id.if_le (continuous_const.mul continuous_id) continuous_id continuous_const
    (fun _ h => by simp only [id_eq] at h ⊢; rw [h,mul_zero])

theorem recover_continuous : Continuous (recover D) :=
  continuous_id.if_le (continuous_const.mul continuous_id) continuous_id continuous_const
    (fun _ h => by simp only [id_eq] at h ⊢; rw [h,mul_zero])

theorem recover_left : recover D (compress D q) = q := by
  by_cases h : q ≤ 0
  · rw [compress,if_pos h,recover,if_pos h]
  have hp := mul_pos (inv_pos.mpr D.r_pos) (not_le.mp h)
  rw [compress,if_neg h,recover,if_neg (not_le.mpr hp),←mul_assoc,
    mul_inv_cancel₀ D.r_pos.ne',one_mul]

theorem recover_right : compress D (recover D q) = q := by
  by_cases h : q ≤ 0
  · rw [recover,if_pos h,compress,if_pos h]
  have hp := mul_pos D.r_pos (not_le.mp h)
  rw [recover,if_neg h,compress,if_neg (not_le.mpr hp),←mul_assoc,
    inv_mul_cancel₀ D.r_pos.ne',one_mul]

theorem order_preserved : StrictMono (compress D) := by
  intro u v huv
  by_cases hv : v ≤ 0
  · rw [compress,if_pos (huv.le.trans hv),compress,if_pos hv]
    exact huv
  by_cases hu : u ≤ 0
  · rw [compress,if_pos hu,compress,if_neg hv]
    exact hu.trans_lt (mul_pos (inv_pos.mpr D.r_pos) (not_le.mp hv))
  rw [compress,if_neg hu,compress,if_neg hv]
  exact mul_lt_mul_of_pos_left huv (inv_pos.mpr D.r_pos)

def track : X := ![Y 0,D.speed*Y 0 + compress D (label D Y),Y 2,Y 3+offset D P Y]
def origin := recover D (x 1-D.speed*x 0)-D.m*x 0
def foot : X := ![x 0,origin D x,x 2,0]
def initial : X := ![x 0,origin D x,x 2,x 3-offset D P (foot D x)]

theorem offset_eq (h : Y 0 = x 0) (g : Y 1 = x 1) : offset D P Y = offset D P x := by
  simp only [offset,potential,watch,h,g]

theorem origin_track : origin D (track D P Y) = Y 1 := by
  change recover D ((D.speed*Y 0 + compress D (label D Y))-D.speed*Y 0)-D.m*Y 0 = _
  rw [add_sub_cancel_left,recover_left,label,add_sub_cancel_right]

theorem initial_track : initial D P (track D P Y) = Y := by
  have he := offset_eq D P (foot D (track D P Y)) Y rfl (origin_track D P Y)
  rw [initial,he,origin_track]
  funext i
  fin_cases i <;> simp +decide [track]

theorem track_initial : track D P (initial D P x) = x := by
  have he := offset_eq D P (initial D P x) (foot D x) rfl rfl
  have hl : label D (initial D P x) = recover D (x 1-D.speed*x 0) :=
    sub_add_cancel _ _
  rw [track,hl,recover_right,he]
  funext i
  fin_cases i <;> simp +decide [initial]

theorem label_continuous : Continuous (label D) :=
  (continuous_apply (1:Slot)).add (continuous_const.mul (continuous_apply (0:Slot)))

theorem track_continuous : Continuous (track D P) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply (0:Slot)
  · exact (continuous_const.mul (continuous_apply (0:Slot))).add
      ((compress_continuous D).comp (label_continuous D))
  · exact continuous_apply (2:Slot)
  exact (continuous_apply (3:Slot)).add (offset_continuous D P)

theorem initial_continuous : Continuous (initial D P) := by
  have ht := continuous_apply (π:=fun _ : Slot => ℝ) (0:Slot)
  have hx : Continuous (origin D) := ((recover_continuous D).comp
    ((continuous_apply (1:Slot)).sub (continuous_const.mul ht))).sub (continuous_const.mul ht)
  have hf : Continuous (foot D) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact ht
    · exact hx
    · exact continuous_apply (2:Slot)
    exact continuous_const (y:=(0:ℝ))
  apply continuous_pi
  intro i
  fin_cases i
  · exact ht
  · exact hx
  · exact continuous_apply (2:Slot)
  exact (continuous_apply (3:Slot)).sub ((offset_continuous D P).comp hf)

def motionMap : X ≃ₜ X where
  toFun := track D P
  invFun := initial D P
  left_inv := initial_track D P
  right_inv := track_initial D P
  continuous_toFun := track_continuous D P
  continuous_invFun := initial_continuous D P

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.compress_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.recover_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.recover_left
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.recover_right
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.order_preserved
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.offset_eq
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.origin_track
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.initial_track
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.track_initial
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.label_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.track_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.initial_continuous
