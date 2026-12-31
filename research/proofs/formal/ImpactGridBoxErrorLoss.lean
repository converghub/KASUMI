import ImpactGridBoxErrorClock

/-!
Beyond 32 sweeps the correction can itself have positive width. A single coefficient
covers both powered losses and their unnormalised difference.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def trajectoryScale (d : Grid) : ℚ := (2*d.n:ℚ)^2 * (d.j+1)

theorem panels (d : Grid) : (1:ℚ) ≤ 2*d.n := by
  exact_mod_cast (show 1 ≤ 2*d.n by have := d.steps; omega)

theorem trajectory_nonneg (d : Grid) : 0 ≤ trajectoryScale d := by
  rw [trajectoryScale]
  positivity

theorem trajectory_dom (d : Grid) : (2*d.n:ℚ)*(d.j+1) ≤ trajectoryScale d := by
  rw [trajectoryScale,sq]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (panels d))
    (by positivity)

theorem correction_control (p j : ℕ) {h : ℚ} (hh : 0 < h) :
    width (correction p j h) ≤ (j:ℚ) * roundoff p := by
  obtain ⟨hl,hu⟩ := retained_range hh
  rw [correction]
  split
  · rw [point_width]
    exact mul_nonneg (by positivity) (roundoff_pos p).le
  have hq := ordered (powAt_holds p j hl.le hu.le)
  rw [point_mul_width _ _ hq,abs_of_pos hl]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hq) hu.le).trans ?_
  exact (powAt_width p j hl.le hu.le).trans
    (mul_le_mul_of_nonneg_left (unit_le_roundoff p) (by positivity))

theorem base_control (p j : ℕ) {h : ℚ} (hh : 0 < h) :
    width (stoppedBase p j h) + 4/scale p ≤ ((j:ℚ)+1) * roundoff p := by
  have he : width (stoppedBase p j h) = width (correction p j h) := by
    simp only [stoppedBase,add,point,width,add_sub_add_left_eq_sub]
  rw [he,add_mul,one_mul]
  exact add_le_add (correction_control p j hh) (unit_le_roundoff p)

theorem implicit_control (p : ℕ) (ht : 0 < T) (d : Grid) :
    width (implicitLoss p T d) ≤ trajectoryScale d * roundoff p := by
  have h : (2*d.n:ℚ) ≤ trajectoryScale d :=
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (trajectory_dom d)
  exact (implicitLoss_width p ht d).trans
    (mul_le_mul h (unit_le_roundoff p) (by positivity) (trajectory_nonneg d))

theorem stopped_control (p : ℕ) (ht : 0 < T) (d : Grid) :
    width (stoppedLoss p T d) ≤ trajectoryScale d * roundoff p := by
  obtain ⟨hl,hu⟩ := stopped_bounds p d.j (step_pos ht d)
  rw [stoppedLoss]
  split
  · rw [point_width]
    exact mul_nonneg (trajectory_nonneg d) (roundoff_pos p).le
  refine le_trans (narrow _ _ _) ?_
  rw [width_sub,point_width,zero_add,states,(power_components _ _ _ _).1]
  have ha := power_width p (2*d.n) (stopped_holds p d.j (step_pos ht d)) hl hu
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  refine ha.trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (trajectory_dom d) (roundoff_pos p).le))
  rw [mul_assoc (2*d.n:ℚ) _ (roundoff p)]
  exact mul_le_mul_of_nonneg_left (base_control p d.j (step_pos ht d)) (by positivity)

theorem slope_control (p : ℕ) (ht : 0 < T) (d : Grid) :
    width (secant p T d) ≤ (2*d.n:ℚ)*(2*d.n-1)*((d.j+1)*roundoff p) := by
  have he : 0 ≤ width (stoppedBase p d.j (step T d)) :=
    sub_nonneg.mpr (ordered (stopped_holds p d.j (step_pos ht d)))
  refine (secant_width p ht d).trans ?_
  rw [allowance,point_width,max_eq_left he]
  exact mul_le_mul_of_nonneg_left (base_control p d.j (step_pos ht d))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (panels d)))

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.panels
#print axioms Kasumi.Impact.Port.GridBox.trajectory_nonneg
#print axioms Kasumi.Impact.Port.GridBox.trajectory_dom
#print axioms Kasumi.Impact.Port.GridBox.correction_control
#print axioms Kasumi.Impact.Port.GridBox.base_control
#print axioms Kasumi.Impact.Port.GridBox.implicit_control
#print axioms Kasumi.Impact.Port.GridBox.stopped_control
#print axioms Kasumi.Impact.Port.GridBox.slope_control
