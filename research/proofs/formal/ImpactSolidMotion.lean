import ImpactSolidRigidity

/-! The deformation on the two wave regions comes from a single
continuous motion of the material half-space. Its spatial and temporal
derivatives are taken only away from the moving front. -/
noncomputable section
namespace Kasumi.Impact.Solid
open Coupled Filter Topology

def position (a : Material) (v t r : ℝ) :=
  if r ≤ a.c*t then stretchRatio a v * r + v*t else r

def motion (a : Material) (v t : ℝ) (Y : Vec) : Vec :=
  ![position a v t (Y 0), Y 1, Y 2]

theorem front_match (a : Material) (v t : ℝ) :
    stretchRatio a v * (a.c*t) + v*t = a.c*t := by
  unfold stretchRatio
  field_simp [a.speed.ne']
  ring

theorem front_fixed (a : Material) (v t : ℝ) (Y : Vec) (h : a.c*t ≤ Y 0) :
    motion a v t Y = Y := by
  have e : position a v t (Y 0) = Y 0 := by
    rcases h.eq_or_lt with e | e
    · rw [position,←e,if_pos le_rfl,front_match]
    · rw [position,if_neg (not_le.mpr e)]
  funext i
  fin_cases i <;> simp [motion,e]

theorem initial (a : Material) (v : ℝ) (Y : Vec) (h : 0 ≤ Y 0) :
    motion a v 0 Y = Y := front_fixed a v 0 Y (by simpa using h)

theorem moving_face (a : Material) (v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    position a v t 0 = v*t := by
  simp [position,mul_nonneg a.speed.le ht]

theorem continuous_position (a : Material) (v : ℝ) :
    Continuous (fun p : ℝ × ℝ => position a v p.1 p.2) := by
  unfold position
  apply Continuous.if_le
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro p e
    rw [e,front_match]

theorem continuous_motion (a : Material) (v : ℝ) :
    Continuous (fun p : ℝ × Vec => motion a v p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_position a v).comp
      (show Continuous (fun p : ℝ × Vec => (p.1,p.2 0)) by fun_prop)
  · change Continuous (fun p : ℝ × Vec => p.2 1)
    fun_prop
  · change Continuous (fun p : ℝ × Vec => p.2 2)
    fun_prop

theorem position_strict (a : Material) {v : ℝ} (hv : v < a.c) (t : ℝ) :
    StrictMono (position a v t) := by
  intro r s hrs
  by_cases hs : s ≤ a.c*t
  · rw [position,position,if_pos (hrs.le.trans hs),if_pos hs]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hrs (ratio_pos a hv)) _
  by_cases hr : r ≤ a.c*t
  · rw [position,position,if_pos hr,if_neg hs]
    have h := add_le_add_right (mul_le_mul_of_nonneg_left hr (ratio_pos a hv).le) (v*t)
    rw [front_match] at h
    exact lt_of_le_of_lt h (not_le.mp hs)
  · rwa [position,position,if_neg hr,if_neg hs]

theorem position_surjective (a : Material) {v : ℝ} (hv : v < a.c) (t : ℝ) :
    Function.Surjective (position a v t) := by
  intro x
  by_cases h : x ≤ a.c*t
  · have hj := ratio_pos a hv
    have r : (x-v*t)/stretchRatio a v ≤ a.c*t := by
      rw [div_le_iff₀ hj,mul_comm (a.c*t)]
      linarith only [h,front_match a v t]
    exact ⟨(x-v*t)/stretchRatio a v,by rw [position,if_pos r,mul_div_cancel₀ _ hj.ne',sub_add_cancel]⟩
  · exact ⟨x,by rw [position,if_neg h]⟩

theorem bijective_motion (a : Material) {v : ℝ} (hv : v < a.c) (t : ℝ) :
    Function.Bijective (motion a v t) := by
  constructor
  · intro Y Z h
    have e : position a v t (Y 0) = position a v t (Z 0) := congrFun h 0
    funext i
    fin_cases i
    · exact (position_strict a hv t).injective e
    · exact congrFun h 1
    · exact congrFun h 2
  · intro y
    obtain ⟨r,hr⟩ := position_surjective a hv t (y 0)
    refine ⟨![r,y 1,y 2],?_⟩
    funext i
    fin_cases i <;> simp [motion,hr]

theorem deformed_halfSpace (a : Material) {v t : ℝ} (hv : v < a.c) (ht : 0 ≤ t) :
    motion a v t '' {Y : Vec | 0 ≤ Y 0} = {y : Vec | v*t ≤ y 0} := by
  have iff (Y : Vec) : v*t ≤ motion a v t Y 0 ↔ 0 ≤ Y 0 := by
    change v*t ≤ position a v t (Y 0) ↔ _
    rw [←moving_face a v ht,(position_strict a hv t).le_iff_le]
  ext y
  constructor
  · rintro ⟨Y,h,rfl⟩
    exact (iff Y).mpr h
  · intro h
    obtain ⟨Y,rfl⟩ := (bijective_motion a hv t).2 y
    exact ⟨Y,(iff Y).mp h,rfl⟩

theorem material_order (a : Material) {v : ℝ} (hv : v < a.c) (t : ℝ) (Y : Vec) :
    motion a v t Y 0 ≤ a.c*t ↔ Y 0 ≤ a.c*t := by
  have front : position a v t (a.c*t) = a.c*t := by rw [position,if_pos le_rfl,front_match]
  change position a v t (Y 0) ≤ _ ↔ _
  simpa only [front] using (position_strict a hv t).le_iff_le (a:=Y 0) (b:=a.c*t)

theorem deformed_slab (a : Material) {v t : ℝ} (hv : v < a.c) (ht : 0 ≤ t) :
    motion a v t '' {Y : Vec | Y 0 ∈ Set.Icc 0 (a.c*t)} =
      {y : Vec | y 0 ∈ Set.Icc (v*t) (a.c*t)} := by
  have iff (Y : Vec) : motion a v t Y 0 ∈ Set.Icc (v*t) (a.c*t) ↔ Y 0 ∈ Set.Icc 0 (a.c*t) := by
    change position a v t (Y 0) ∈ _ ↔ _
    rw [Set.mem_Icc,←moving_face a v ht,(position_strict a hv t).le_iff_le]
    exact and_congr_right fun _ => material_order a hv t Y
  ext y
  constructor
  · rintro ⟨Y,h,rfl⟩
    exact (iff Y).mpr h
  · intro h
    obtain ⟨Y,rfl⟩ := (bijective_motion a hv t).2 y
    exact ⟨Y,(iff Y).mp h,rfl⟩

def projection (i : Axis) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
def diagonalMap (J : ℝ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi ![J • projection 0,projection 1,projection 2]

theorem diagonal_entries (J : ℝ) (i j : Axis) :
    diagonalMap J (Pi.single j 1) i = uniaxial J i j := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [diagonalMap,projection,uniaxial,Pi.single_apply]

def deformation (a : Material) (u t : ℝ) (Y : Vec) :=
  diagonalMap (stretchRatio a u) Y + axial (u*t) 0

theorem deformation_rate (a : Material) (u t : ℝ) (Y : Vec) :
    HasDerivAt (fun r => deformation a u r Y) (axial u 0) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa only [deformation,Pi.add_apply,axial,Matrix.cons_val_zero,mul_one] using
      (((hasDerivAt_id' t).const_mul u).const_add (diagonalMap (stretchRatio a u) Y 0))
  · exact hasDerivAt_const t (diagonalMap (stretchRatio a u) Y 1 + 0)
  · exact hasDerivAt_const t (diagonalMap (stretchRatio a u) Y 2 + 0)

theorem local_motion (a : Material) (v t : ℝ) (Y : Vec) (h : Y 0 ≠ a.c*t) :
    (fun p : ℝ × Vec => motion a v p.1 p.2) =ᶠ[𝓝 (t,Y)]
      (fun p => deformation a (if Y 0 ≤ a.c*t then v else 0) p.1 p.2) := by
  have hx : ContinuousAt (fun p : ℝ × Vec => p.2 0) (t,Y) := by fun_prop
  have ht : ContinuousAt (fun p : ℝ × Vec => a.c*p.1) (t,Y) := by fun_prop
  rcases lt_or_gt_of_ne h with l | r
  · rw [if_pos l.le]
    filter_upwards [hx.eventually_lt ht l] with p hp
    funext i
    fin_cases i <;> simp [motion,position,hp.le,deformation,diagonalMap,projection,axial]
  · rw [if_neg (not_le.mpr r)]
    filter_upwards [ht.eventually_lt hx r] with p hp
    rw [front_fixed a v _ _ hp.le]
    funext i
    fin_cases i <;> simp [deformation,diagonalMap,projection,axial,stretchRatio]

/-- The actual material velocity and all nine entries of the deformation
gradient agree with the Eulerian states on both sides of the front. -/
theorem kinematics (a : Material) (v t : ℝ) (Y : Vec) (h : Y 0 ≠ a.c*t) (z : X) :
    let b := body a (if Y 0 ≤ a.c*t then v else 0)
    HasDerivAt (fun s => motion a v s Y) (b.v z) t ∧
    ∃ D : Vec →L[ℝ] Vec, HasFDerivAt (motion a v t) D Y ∧
      ∀ i j, D (Pi.single j 1) i = b.F z i j := by
  let u := if Y 0 ≤ a.c*t then v else 0
  have he := local_motion a v t Y h
  have ht : ContinuousAt (fun r : ℝ => (r,Y)) t := by fun_prop
  have hy : ContinuousAt (fun Z : Vec => (t,Z)) Y := by fun_prop
  refine ⟨(deformation_rate a u t Y).congr_of_eventuallyEq (he.comp_tendsto ht),
    diagonalMap (stretchRatio a u),?_,diagonal_entries _⟩
  have hd : HasFDerivAt (deformation a u t) (diagonalMap (stretchRatio a u)) Y :=
    (diagonalMap (stretchRatio a u)).hasFDerivAt.add_const (axial (u*t) 0)
  exact hd.congr_of_eventuallyEq (he.comp_tendsto hy)

/-- Select the state by the current spatial coordinate and evaluate it
at the actual space-time point reached by the particle. -/
theorem eulerian_motion (a : Material) {v : ℝ} (hv : v < a.c) (t : ℝ) (Y : Vec)
    (h : Y 0 ≠ a.c*t) :
    let y := motion a v t Y
    let z : X := ![t,y 0,y 1,y 2]
    let b := body a (if y 0 ≤ a.c*t then v else 0)
    AxialTrace a b z (jac (b.F z)) ∧ Equations b z 0 0 ∧
    HasDerivAt (fun s => motion a v s Y) (b.v z) t ∧
    ∃ D : Vec →L[ℝ] Vec, HasFDerivAt (motion a v t) D Y ∧
      ∀ i j, D (Pi.single j 1) i = b.F z i j := by
  intro y z
  have side : y 0 ≤ a.c*t ↔ Y 0 ≤ a.c*t := material_order a hv t Y
  have hl : (if Y 0 ≤ a.c*t then v else 0) < a.c := by
    split
    · exact hv
    · exact a.speed
  simp only [side]
  refine ⟨?_,equations a hl z,kinematics a v t Y h z⟩
  simpa only [body,uniaxial_jac] using axial_trace a hl z

end Kasumi.Impact.Solid
#print axioms Kasumi.Impact.Solid.front_match
#print axioms Kasumi.Impact.Solid.front_fixed
#print axioms Kasumi.Impact.Solid.initial
#print axioms Kasumi.Impact.Solid.moving_face
#print axioms Kasumi.Impact.Solid.continuous_position
#print axioms Kasumi.Impact.Solid.continuous_motion
#print axioms Kasumi.Impact.Solid.position_strict
#print axioms Kasumi.Impact.Solid.position_surjective
#print axioms Kasumi.Impact.Solid.bijective_motion
#print axioms Kasumi.Impact.Solid.deformed_halfSpace
#print axioms Kasumi.Impact.Solid.material_order
#print axioms Kasumi.Impact.Solid.deformed_slab
#print axioms Kasumi.Impact.Solid.diagonal_entries
#print axioms Kasumi.Impact.Solid.deformation_rate
#print axioms Kasumi.Impact.Solid.local_motion
#print axioms Kasumi.Impact.Solid.kinematics
#print axioms Kasumi.Impact.Solid.eulerian_motion
