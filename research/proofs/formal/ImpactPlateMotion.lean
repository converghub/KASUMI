import ImpactPlateFront

/-! A single motion in physical coordinates. The normal front is emitted
from depth D at time A. Shear starts at the earlier initial time; it is
present throughout both regions. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Filter Topology

def plateMotion (d : Setup) (a : Solid.Material) (v D A t : ℝ) (Y : Vec) : Vec :=
  ![D + Solid.position a v (t-A) (Y 0-D),Y 1,Y 2 + accumulated d t * Y 1]

def plateChart (b : Bool) (t : ℝ) (x : Vec) : X :=
  ![t,x 0,x 1 - (if b then 0 else -1),x 2]

theorem plate_chart_y (b : Bool) (t : ℝ) (x : Vec) : y b (plateChart b t x) = x 1 := by
  simp [y,plateChart]

theorem plate_chart_lip (b : Bool) (t : ℝ) (x : Vec) (h : x 1 = 0) :
    plateChart b t x = lip b ![t,x 0,0,x 2] := by
  cases b <;> simp [plateChart,lip,point,h]

theorem plate_motion_continuous (d : Setup) (a : Solid.Material) (v D A : ℝ) :
    Continuous (fun p : ℝ × Vec => plateMotion d a v D A p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.add ((Solid.continuous_position a v).comp
      (show Continuous (fun p : ℝ × Vec => (p.1-A,p.2 0-D)) by fun_prop))
  · change Continuous (fun p : ℝ × Vec => p.2 1)
    fun_prop
  · change Continuous (fun p : ℝ × Vec => p.2 2 + (p.1-d.start)*d.rate*p.2 1)
    fun_prop

theorem plate_ahead (d : Setup) (a : Solid.Material) (v D A t : ℝ) (Y : Vec)
    (h : D + a.c * (t-A) ≤ Y 0) :
    plateMotion d a v D A t Y = ![Y 0,Y 1,Y 2 + accumulated d t * Y 1] := by
  have h' : a.c * (t-A) ≤ Y 0 - D := by linarith only [h]
  have hx : Solid.position a v (t-A) (Y 0-D) = Y 0 - D :=
    congrFun (Solid.front_fixed a v (t-A) ![Y 0-D,Y 1,Y 2] h') 0
  rw [plateMotion,hx,add_sub_cancel]

theorem plate_initial (d : Setup) (a : Solid.Material) (v D A : ℝ) (hA : d.start ≤ A)
    (Y : Vec) (hY : D ≤ Y 0) : plateMotion d a v D A d.start Y = Y := by
  have hx := mul_nonpos_of_nonneg_of_nonpos a.speed.le (sub_nonpos.mpr hA)
  rw [plate_ahead d a v D A d.start Y ((add_le_of_nonpos_right hx).trans hY)]
  funext i
  fin_cases i <;> simp [accumulated]

theorem plate_motion_bijective (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (D A t : ℝ) : Function.Bijective (plateMotion d a v D A t) := by
  constructor
  · intro Y Z h
    have h₀ : D + Solid.position a v (t-A) (Y 0-D) =
        D + Solid.position a v (t-A) (Z 0-D) := congrFun h 0
    have h₁ : Y 1 = Z 1 := congrFun h 1
    have h₂ : Y 2 + accumulated d t * Y 1 = Z 2 + accumulated d t * Z 1 := congrFun h 2
    rw [h₁] at h₂
    funext i
    fin_cases i
    · exact sub_left_inj.mp ((Solid.position_strict a hv (t-A)).injective (add_left_cancel h₀))
    · exact h₁
    · exact add_right_cancel h₂
  · intro x
    obtain ⟨r,hr⟩ := Solid.position_surjective a hv (t-A) (x 0-D)
    refine ⟨![r+D,x 1,x 2-accumulated d t * x 1],?_⟩
    funext i
    fin_cases i <;> simp [plateMotion,hr]

theorem plate_motion_order (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (D A t : ℝ) (Y : Vec) :
    plateMotion d a v D A t Y 0 ≤ D + a.c*(t-A) ↔ Y 0 ≤ D + a.c*(t-A) := by
  change D + Solid.position a v (t-A) (Y 0-D) ≤ _ ↔ _
  rw [add_le_add_iff_left,← sub_le_iff_le_add']
  exact Solid.material_order a hv (t-A) ![Y 0-D,Y 1,Y 2]

theorem plate_motion_face (d : Setup) (a : Solid.Material) (v D A t : ℝ) (Y : Vec)
    (hY : Y 0 = D) :
    plateMotion d a v D A t Y 0 = D + v * max (t-A) 0 := by
  change D + Solid.position a v (t-A) (Y 0-D) = _
  rw [hY,sub_self]
  rcases le_or_gt 0 (t-A) with h | h
  · rw [Solid.moving_face a v h,max_eq_left h]
  · have hx := mul_neg_of_pos_of_neg a.speed h
    rw [Solid.position,if_neg (not_le.mpr hx),max_eq_right h.le,mul_zero]

theorem plate_motion_halfSpace (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (D A t : ℝ) :
    plateMotion d a v D A t '' {Y : Vec | D ≤ Y 0} = {x : Vec | D + v * max (t-A) 0 ≤ x 0} := by
  have iff (Y : Vec) : D + v * max (t-A) 0 ≤ plateMotion d a v D A t Y 0 ↔ D ≤ Y 0 := by
    rw [← plate_motion_face d a v D A t ![D,0,0] rfl]
    change D + Solid.position a v (t-A) (D-D) ≤ D + Solid.position a v (t-A) (Y 0-D) ↔ _
    rw [add_le_add_iff_left,(Solid.position_strict a hv (t-A)).le_iff_le,sub_le_sub_iff_right]
  ext x
  constructor
  · rintro ⟨Y,h,rfl⟩
    exact (iff Y).mpr h
  · intro h
    obtain ⟨Y,rfl⟩ := (plate_motion_bijective d a hv D A t).2 x
    exact ⟨Y,(iff Y).mp h,rfl⟩

def plateLinear (J h : ℝ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi ![J • Solid.projection 0,Solid.projection 1,
    Solid.projection 2 + h • Solid.projection 1]

theorem plate_linear_entries (J h : ℝ) (i j : Axis) :
    plateLinear J h (Pi.single j 1) i = distortion J h i j := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [plateLinear,Solid.projection,distortion,Pi.single_apply]

def plateBranch (d : Setup) (a : Solid.Material) (u D A t : ℝ) (Y : Vec) :=
  plateLinear (Solid.stretchRatio a u) (accumulated d t) Y +
    axial (D - Solid.stretchRatio a u * D + u * (t-A)) 0

theorem plate_branch_velocity (d : Setup) (a : Solid.Material) (u D A t : ℝ) (Y : Vec) :
    HasDerivAt (fun r => plateBranch d a u D A r Y) (axial u (d.rate * Y 1)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun r => Solid.stretchRatio a u * Y 0 +
      (D - Solid.stretchRatio a u * D + u * (r-A))) u t
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const A).const_mul u).const_add
      (D - Solid.stretchRatio a u * D)).const_add (Solid.stretchRatio a u * Y 0)
  · exact hasDerivAt_const t (Y 1 + 0)
  · change HasDerivAt (fun r => Y 2 + (r-d.start) * d.rate * Y 1 + 0) (d.rate * Y 1) t
    simpa only [one_mul,add_zero] using
      ((((hasDerivAt_id' t).sub_const d.start).mul_const d.rate).mul_const (Y 1)).const_add (Y 2)

theorem plate_local_motion (d : Setup) (a : Solid.Material) (v D A t : ℝ) (Y : Vec)
    (h : Y 0 ≠ D + a.c * (t-A)) :
    (fun p : ℝ × Vec => plateMotion d a v D A p.1 p.2) =ᶠ[𝓝 (t,Y)]
      (fun p => plateBranch d a (if Y 0 ≤ D + a.c * (t-A) then v else 0) D A p.1 p.2) := by
  have hx : ContinuousAt (fun p : ℝ × Vec => p.2 0) (t,Y) := by fun_prop
  have ht : ContinuousAt (fun p : ℝ × Vec => D + a.c*(p.1-A)) (t,Y) := by fun_prop
  rcases lt_or_gt_of_ne h with l | r
  · rw [if_pos l.le]
    filter_upwards [hx.eventually_lt ht l] with p hp
    have he : p.2 0 - D ≤ a.c * (p.1-A) := sub_le_iff_le_add'.mpr hp.le
    funext i
    fin_cases i <;> simp [plateMotion,Solid.position,he,plateBranch,plateLinear,Solid.projection,axial]
    ring
  · rw [if_neg (not_le.mpr r)]
    filter_upwards [ht.eventually_lt hx r] with p hp
    rw [plate_ahead d a v D A _ _ hp.le]
    funext i
    fin_cases i <;> simp [plateBranch,plateLinear,Solid.projection,axial,Solid.stretchRatio]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.plate_chart_y
#print axioms Kasumi.Impact.Film.plate_chart_lip
#print axioms Kasumi.Impact.Film.plate_motion_continuous
#print axioms Kasumi.Impact.Film.plate_ahead
#print axioms Kasumi.Impact.Film.plate_initial
#print axioms Kasumi.Impact.Film.plate_motion_bijective
#print axioms Kasumi.Impact.Film.plate_motion_order
#print axioms Kasumi.Impact.Film.plate_motion_face
#print axioms Kasumi.Impact.Film.plate_motion_halfSpace
#print axioms Kasumi.Impact.Film.plate_linear_entries
#print axioms Kasumi.Impact.Film.plate_branch_velocity
#print axioms Kasumi.Impact.Film.plate_local_motion
