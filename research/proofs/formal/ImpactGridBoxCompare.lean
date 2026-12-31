import ImpactGridBoxStep
import ImpactDesignAccess

/-!
A rational time step is identified with the real mesh. The squared decrement of the
stopped path and the implicit comparator are enclosed independently of the
disturbance data.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def step (T : ℚ) (d : Grid) := T/d.n

def states (p : ℕ) (T : ℚ) (d : Grid) : Powers :=
  powers p (2*d.n) (stoppedBase p d.j (step T d)) (point (implicitBase (step T d)))

theorem cast_step (T : ℚ) (d : Grid) : (step T d : ℝ) = meshStep T d.n := by
  simp [step,meshStep]

theorem step_pos (ht : 0 < T) (d : Grid) : 0 < step T d :=
  div_pos ht (Nat.cast_pos.mpr d.steps)

theorem step_max (ht : 0 < T) (hu : T ≤ 100) (d : Grid) : step T d ≤ 100 :=
  (div_le_self ht.le (by exact_mod_cast (show 1 ≤ d.n from d.steps))).trans hu

theorem cast_pos (ht : 0 < T) (d : Grid) : 0 < meshStep (T:ℝ) d.n := by
  rw [←cast_step]
  exact Rat.cast_pos.mpr (step_pos ht d)

theorem states_bound (p : ℕ) (ht : 0 < T) (d : Grid) :
    let h := meshStep (T:ℝ) d.n
    PowerBounds (2*d.n) (states p T d) (Relax.factor h (eps h d.j)) (1/(1+h))
      (allowance p (stoppedBase p d.j (step T d)) (point (implicitBase (step T d)))) := by
  have hh := step_pos ht d
  have he := stopped_bounds p d.j hh
  have hb := implicit_range hh
  dsimp only
  rw [←cast_step,←cast_implicit]
  exact powers_valid p (2*d.n) (stopped_holds p d.j hh) (point_holds _)
    he.1 he.2 hb.1.le hb.2.le

theorem be_square (h : ℝ) (n : ℕ) :
    Relax.be 1 h n ^ 2 = (1/(1+h))^(2*n) := by
  rw [Relax.be,div_pow,one_pow,←pow_mul,Nat.mul_comm,div_pow,one_pow]

theorem stop_square (h : ℝ) (n j : ℕ) :
    approx 1 h j n ^ 2 = Relax.factor h (eps h j) ^ (2*n) := by
  rw [sample_update,Q,←pow_mul]

theorem exp_floor (ht : 0 < T) (d : Grid) :
    Real.exp (-2*(T:ℝ)) ≤ (1/(1+meshStep (T:ℝ) d.n))^(2*d.n) := by
  have h := Relax.temporal_lag 0 zero_lt_one (cast_pos ht d) d.steps
  rw [last_step d.steps] at h
  have he := pow_le_pow_left₀ (Relax.decay_pos zero_lt_one 0 _).le h.le 2
  rw [square_decay,one_pow,one_mul,be_square] at he
  exact he

theorem implicit_holds (p : ℕ) (ht : 0 < T) (d : Grid) :
    Holds (states p T d).right (Relax.be 1 (meshStep T d.n) d.n ^ 2) := by
  rw [be_square]
  exact (states_bound p ht d).right

theorem stopped_power (p : ℕ) (ht : 0 < T) (d : Grid) :
    Holds (states p T d).left (approx 1 (meshStep T d.n) d.j d.n ^ 2) := by
  rw [stop_square]
  exact (states_bound p ht d).left

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.cast_step
#print axioms Kasumi.Impact.Port.GridBox.step_pos
#print axioms Kasumi.Impact.Port.GridBox.step_max
#print axioms Kasumi.Impact.Port.GridBox.cast_pos
#print axioms Kasumi.Impact.Port.GridBox.states_bound
#print axioms Kasumi.Impact.Port.GridBox.be_square
#print axioms Kasumi.Impact.Port.GridBox.stop_square
#print axioms Kasumi.Impact.Port.GridBox.exp_floor
#print axioms Kasumi.Impact.Port.GridBox.implicit_holds
#print axioms Kasumi.Impact.Port.GridBox.stopped_power
