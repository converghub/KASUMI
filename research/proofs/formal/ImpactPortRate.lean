import ImpactPortQuadrature

/-! On precisely matched discharge, delayed momentum decay competes with the right-endpoint loss. The remaining temporal term is strictly positive, uniformly bounded by step times physical drag. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def resolved (u h : ℝ) (n : ℕ) := u^2 - (be u h n)^2
def speed (h : ℝ) (n : ℕ) := resolved 1 h n / release 1 (grid 0 h n) - cut h

theorem elapsed (hh : 0 < h) (hn : 0 < n) : 0 < grid 0 h n := by
  rw [Relax.grid,zero_add]
  positivity

theorem release_pos (hu : 0 < u) (ht : 0 < T) : 0 < release u T := by
  rw [release,square_decay]
  exact sub_pos.mpr (mul_lt_of_lt_one_right (by positivity)
    (Real.exp_lt_one_iff.mpr (by linarith)))

theorem lag_strict (hu : 0 < u) (hh : 0 < h) (hn : 0 < n) :
    resolved u h n < release u (grid 0 h n) := by
  unfold resolved release
  exact sub_lt_sub_left (pow_lt_pow_left₀ (Relax.temporal_lag 0 hu hh hn)
    (Relax.decay_pos hu _ _).le (by decide)) _

theorem step_resolved (u : ℝ) (hh : 0 < h) (n : ℕ) :
    resolved u h (n+1) = resolved u h n + (1+h/2)*h*(2*(be u h (n+1))^2) := by
  have hh' := Relax.be_resolves u hh n
  rw [Relax.residual,sub_eq_zero] at hh'
  rw [resolved,resolved,←hh']
  ring

theorem gain_lower (hu : 0 < u) (hh : 0 < h) (n : ℕ) :
    (1+h/2) * cut h * release u (grid 0 h n) ≤ resolved u h n := by
  induction n with
  | zero => simp [release,resolved,Relax.start_grid,Relax.initial_be,Relax.initial_decay]
  | succ n ih =>
    have hq := pow_le_pow_left₀ (Relax.decay_pos hu 0 _).le
      (Relax.temporal_lag 0 hu hh (Nat.succ_pos n)).le 2
    have p := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (1+h/2)*h*2)
    have d := congrArg (fun s => (1+h/2)*s) (exact_drag u hh n)
    dsimp only at d
    rw [step_resolved u hh]
    unfold release at *
    linarith only [d,ih,p]

theorem speed_bounds (hh : 0 < h) (hn : 0 < n) :
    h/2*cut h ≤ speed h n ∧ speed h n < min h 1 := by
  have hD := release_pos (u:=1) zero_lt_one (elapsed hh hn)
  constructor
  · rw [speed,le_sub_iff_add_le,le_div_iff₀ hD]
    linarith only [gain_lower zero_lt_one hh n]
  have he := (div_lt_one hD).mpr (lag_strict zero_lt_one hh hn)
  unfold speed
  exact lt_min (by linarith only [he,rectangle hh]) (by linarith only [he,(cut_interval hh).1])

theorem unit_release (u t : ℝ) : release u t = u^2 * release 1 t := by
  simp only [release,square_decay]
  ring

theorem unit_resolved (u h : ℝ) (n : ℕ) : resolved u h n = u^2 * resolved 1 h n := by
  unfold resolved Relax.be
  ring

theorem speed_eq (u : ℝ) (hh : 0 < h) (hn : 0 < n) :
    speed h n * release u (grid 0 h n) =
    resolved u h n - cut h * release u (grid 0 h n) := by
  have hd := release_pos (u:=1) zero_lt_one (elapsed hh hn)
  rw [unit_release u,unit_resolved u,speed]
  field_simp
  ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.elapsed
#print axioms Kasumi.Impact.Port.release_pos
#print axioms Kasumi.Impact.Port.lag_strict
#print axioms Kasumi.Impact.Port.step_resolved
#print axioms Kasumi.Impact.Port.gain_lower
#print axioms Kasumi.Impact.Port.speed_bounds
#print axioms Kasumi.Impact.Port.unit_release
#print axioms Kasumi.Impact.Port.unit_resolved
#print axioms Kasumi.Impact.Port.speed_eq
