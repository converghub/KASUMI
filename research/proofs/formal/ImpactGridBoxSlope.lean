import ImpactGridBoxCompare

/-!
For positive elapsed time the divided difference has an analytic lower bound of 2n
exp(−2T). Applying it does not widen the interval. This protects the iteration sign
when the two powers round together.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def secant (p : ℕ) (T : ℚ) (d : Grid) : Box :=
  let s := (states p T d).slope
  ⟨max ((2*d.n:ℚ)*(expAt p (-2*T)).lo) s.lo,s.hi⟩

theorem divided_floor {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (hu : y ≤ 1) (n : ℕ) :
    n*y^n ≤ divided x y n := by
  induction n with
  | zero => simp [divided]
  | succ n ih =>
    rw [divided,Nat.cast_succ,pow_succ,add_mul,one_mul,←mul_assoc]
    exact add_le_add (mul_le_mul ih hx hy
      (le_trans (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)) ih))
      (mul_le_of_le_one_right (pow_nonneg hy _) hu)

theorem secant_positive (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    0 < (secant p T d).lo := by
  have he : |-2*T| ≤ 200 := by rw [neg_mul,abs_neg]; exact exp_arg ht hu
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr d.steps))
    (expAt_pos p he)) (le_max_left _ _)

theorem secant_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    let h := meshStep T d.n
    Holds (secant p T d) (divided (Relax.factor h (eps h d.j)) (1/(1+h)) (2*d.n)) := by
  intro h
  have hl := (states_bound p ht d).slope
  have hh : 0 < h := cast_pos ht d
  have hβ : 1/(1+h) ≤ Relax.factor h (eps h d.j) := by
    rw [fractional hh]
    exact le_add_of_nonneg_right (pow_nonneg (Relax.fraction_bounds hh).1.le _)
  have hd := divided_floor (by positivity : 0 ≤ 1/(1+h)) hβ
    ((div_le_one (by positivity)).mpr (by linarith)) (2*d.n)
  refine ⟨?_,hl.2⟩
  simp only [secant,Rat.cast_max,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  refine max_le (le_trans ?_ hd) hl.1
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((decay_holds p ht hu).1.trans (exp_floor ht d))
    (by positivity)

theorem secant_width (p : ℕ) (ht : 0 < T) (d : Grid) :
    width (secant p T d) ≤ (2*d.n:ℚ)*(2*d.n-1)*
      allowance p (stoppedBase p d.j (step T d)) (point (implicitBase (step T d))) := by
  have h := (states_bound p ht d).error
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  exact (sub_le_sub le_rfl (le_max_right _ _)).trans h

theorem secant_precise (p : ℕ) (ht : 0 < T) (d : Grid) (hj : d.j ≤ 32) :
    width (secant p T d) ≤ (2*d.n:ℚ)*(2*d.n-1)*(4/scale p) := by
  simpa only [allowance,stoppedBase,correction,if_pos hj,width,add,point,
    sub_self,max_self,zero_add] using secant_width p ht d

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.divided_floor
#print axioms Kasumi.Impact.Port.GridBox.secant_positive
#print axioms Kasumi.Impact.Port.GridBox.secant_holds
#print axioms Kasumi.Impact.Port.GridBox.secant_width
#print axioms Kasumi.Impact.Port.GridBox.secant_precise
