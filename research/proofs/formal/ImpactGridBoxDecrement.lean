import ImpactGridBoxAttenuation

/-!
A positive rational barrier on each velocity decrement stabilizes subsequent
divisions even for very short steps. The frozen trial loses exactly zero kinetic
energy.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def implicitLoss (p : ℕ) (T : ℚ) (d : Grid) :=
  restrict (retained (step T d)) 1 (sub (point 1) (states p T d).right)

def stoppedLoss (p : ℕ) (T : ℚ) (d : Grid) :=
  if d.j = 0 then point 0 else
    restrict (retained (step T d)*implicitBase (step T d)) 1
      (sub (point 1) (states p T d).left)

theorem implicitLoss_pos (p : ℕ) (ht : 0 < T) (d : Grid) : 0 < (implicitLoss p T d).lo :=
  lt_of_lt_of_le (retained_range (step_pos ht d)).1 (le_max_left _ _)

theorem stoppedLoss_pos (p : ℕ) (ht : 0 < T) (d : Grid) (hj : 0 < d.j) :
    0 < (stoppedLoss p T d).lo := by
  rw [stoppedLoss,if_neg hj.ne']
  exact lt_of_lt_of_le (mul_pos (retained_range (step_pos ht d)).1
    (implicit_range (step_pos ht d)).1) (le_max_left _ _)

theorem stoppedLoss_nonneg (p : ℕ) (ht : 0 < T) (d : Grid) :
    0 ≤ (stoppedLoss p T d).lo := by
  by_cases hj : d.j = 0
  · simp [stoppedLoss,hj,point]
  exact (stoppedLoss_pos p ht d (Nat.pos_of_ne_zero hj)).le

theorem implicitLoss_holds (p : ℕ) (ht : 0 < T) (d : Grid) :
    Holds (implicitLoss p T d) (1-Relax.be 1 (meshStep T d.n) d.n ^ 2) := by
  have hh := cast_pos ht d
  refine restrict_holds (sub_holds one_holds (implicit_holds p ht d)) ?_ ?_
  · rw [cast_retained,cast_step,Relax.fraction,be_square]
    have he : meshStep T d.n/(1+meshStep T d.n) + 1/(1+meshStep T d.n) = 1 := by
      rw [←add_div,add_comm (meshStep T d.n),div_self (by positivity)]
    have hp := pow_le_of_le_one
      (by positivity : 0 ≤ 1/(1+meshStep T d.n))
      ((div_le_one (by positivity)).mpr (by linarith)) (Nat.mul_pos (by decide : 0 < 2) d.steps).ne'
    linarith only [hp,he]
  rw [Rat.cast_one]
  exact sub_le_self _ (sq_nonneg _)

theorem loss_floor {h : ℝ} (hh : 0 < h) {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    Relax.fraction h*(1/(1+h)) ≤ 1-approx 1 h j n ^ 2 := by
  have hs := eps_bounds hh j
  have hx := Relax.factor_bound hh hs.1.le hs.2.1
  have hθ := pow_le_of_le_one hx.1.le hx.2 (Nat.mul_pos (by decide : 0 < 2) hn).ne'
  have hr := Relax.fraction_bounds hh
  have hp := mul_le_mul_of_nonneg_right (pow_le_of_le_one hr.1.le hr.2.1.le hj.ne') hr.1.le
  have hsum : 1/(1+h) + Relax.fraction h = 1 := by
    rw [Relax.fraction,←add_div,div_self (by positivity)]
  rw [stop_square]
  have e := fractional hh j
  rw [pow_succ] at e
  linarith only [hθ,hp,e,hsum,congrArg (fun z => z*Relax.fraction h) hsum]

theorem stoppedLoss_holds (p : ℕ) (ht : 0 < T) (d : Grid) :
    Holds (stoppedLoss p T d) (1-approx 1 (meshStep T d.n) d.j d.n ^ 2) := by
  have hh := cast_pos ht d
  rw [stoppedLoss]
  split
  · rename_i hj
    rw [hj,stop_square,eps,pow_zero,Relax.factor,one_mul,div_self (by positivity),one_pow,sub_self]
    simpa using point_holds 0
  · rename_i hj
    refine restrict_holds (sub_holds one_holds (stopped_power p ht d)) ?_ ?_
    · rw [Rat.cast_mul,cast_retained,cast_implicit,cast_step]
      exact loss_floor hh d.steps (Nat.pos_of_ne_zero hj)
    rw [Rat.cast_one]
    exact sub_le_self _ (sq_nonneg _)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.implicitLoss_pos
#print axioms Kasumi.Impact.Port.GridBox.stoppedLoss_pos
#print axioms Kasumi.Impact.Port.GridBox.stoppedLoss_nonneg
#print axioms Kasumi.Impact.Port.GridBox.implicitLoss_holds
#print axioms Kasumi.Impact.Port.GridBox.loss_floor
#print axioms Kasumi.Impact.Port.GridBox.stoppedLoss_holds
