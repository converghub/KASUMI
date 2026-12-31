import ImpactBoundaryScalar
import ImpactHybridBounds

/-! The two differences of exponential rates used by the scalar
evaluator come from the actual backward Euler and stopped paths.
All logarithms in these real expressions have positive arguments. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Film Relax

def beta (h : ℝ) := (1 + h^2 / (1+h)) / (1+h)

theorem beta_factor (h : ℝ) : Relax.factor h (fraction h) = beta h := by
  rw [Relax.factor,fraction,beta,div_mul_eq_mul_div,sq]

theorem beta_bounds {h : ℝ} (hh : 0 < h) : (1+h)⁻¹ < beta h ∧ beta h < 1 := by
  rw [←beta_factor,Relax.factor,←one_div]
  have hp := fraction_bounds hh
  exact ⟨div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos hp.1 hh)) (by positivity),
    (div_lt_one (by positivity : 0 < 1+h)).mpr (add_lt_add_left
      (mul_lt_of_lt_one_left hh hp.2.1) _)⟩

theorem power_log (N : ℕ) {z : ℝ} (hz : 0 < z) :
    (z ^ N) ^ 2 = Real.exp (2 * N * Real.log z) := by
  rw [show 2 * N * Real.log z = N * Real.log z + N * Real.log z by ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log hz,sq]

theorem energy_gap (M p q : ℝ) :
    M * Real.exp (-p) - M * Real.exp (-q) =
      -(M * Real.exp (-q)) * (1 - Real.exp (-(p-q))) := by
  have he : Real.exp (-p) = Real.exp (-q) * Real.exp (-(p-q)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

variable (d : Setup) {S : Stack} (w : Window S) {N : ℕ}

def exactRate := 2 * elapsed w
def beRate (N : ℕ) := 2 * N * Real.log (1 + step w N)
def stoppedRate (N : ℕ) := -2 * N * Real.log (beta (step w N))
def beEnergy (u : ℝ) (N : ℕ) := kinetic S u * Real.exp (-beRate w N)
def stoppedEnergy (u : ℝ) (N : ℕ) := kinetic S u * Real.exp (-stoppedRate w N)
def timeError (u : ℝ) (N : ℕ) :=
  -beEnergy w u N * (1 - Real.exp (-(exactRate w - beRate w N)))
def stopError (u : ℝ) (N : ℕ) :=
  -stoppedEnergy w u N * (1 - Real.exp (-(beRate w N - stoppedRate w N)))

theorem rate_order (hn : 0 < N) :
    0 < stoppedRate w N ∧ stoppedRate w N < beRate w N ∧ beRate w N < exactRate w := by
  have hh := step_pos w hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have ht : 0 < 1 + step w N := by positivity
  obtain ⟨ha,hb⟩ := beta_bounds hh
  have hl := Real.log_lt_log (inv_pos.mpr ht) ha
  rw [Real.log_inv] at hl
  have he := Real.log_lt_log ht (show 1 + step w N < Real.exp (step w N) by
    rw [add_comm]; exact Real.add_one_lt_exp hh.ne')
  rw [Real.log_exp] at he
  have hs : (N:ℝ) * step w N = elapsed w := mul_div_cancel₀ _ hp.ne'
  rw [stoppedRate,beRate,exactRate,neg_mul,neg_mul]
  refine ⟨neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity)
    (Real.log_neg ((inv_pos.mpr ht).trans ha) hb)),?_,?_⟩
  · rw [←mul_neg]
    exact mul_lt_mul_of_pos_left (neg_lt.mp hl) (by positivity)
  rw [←hs,mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he hp) (by norm_num)

theorem decay_energy :
    (decay (initial d w) w.start w.finish)^2 =
      kinetic S (drift d w.start) * Real.exp (-exactRate w) := by
  rw [decay,mul_pow,kinetic_eq,sq,←Real.exp_add,exactRate,elapsed]
  congr 2
  ring

theorem be_energy (hn : 0 < N) :
    (be (initial d w) (step w N) N)^2 = beEnergy w (drift d w.start) N := by
  have hh := step_pos w hn
  rw [be,div_pow,kinetic_eq,power_log N (by positivity : 0 < 1 + step w N),div_eq_mul_inv,
    beEnergy,beRate,Real.exp_neg]

theorem stopped_energy (hn : 0 < N) :
    (run d w N N)^2 = stoppedEnergy w (drift d w.start) N := by
  have hh := step_pos w hn
  have hp : 0 < beta (step w N) :=
    (inv_pos.mpr (by positivity : 0 < 1 + step w N)).trans (beta_bounds hh).1
  rw [run,stopped,beta_factor,mul_pow,kinetic_eq,power_log N hp,stoppedEnergy,stoppedRate,
    neg_mul,neg_mul,neg_neg]

theorem time_error (hn : 0 < N) :
    Hybrid.temporal d w N = timeError w (drift d w.start) N := by
  rw [Hybrid.temporal,decay_energy,be_energy d w hn,timeError,beEnergy,energy_gap]

theorem stop_error (hn : 0 < N) :
    Hybrid.iteration d w N = stopError w (drift d w.start) N := by
  rw [Hybrid.iteration,be_energy d w hn,stopped_energy d w hn,stopError,beEnergy,
    stoppedEnergy,energy_gap]

theorem stopped_increment (hn : 0 < N) :
    CompareFV.increment (track (initial d w) (run d w N)) N =
      kinetic S (drift d w.start) - stoppedEnergy w (drift d w.start) N := by
  rw [increment_eq (run_path d w hn),kinetic_eq,stopped_energy d w hn]

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.beta_factor
#print axioms Kasumi.Impact.Boundary.beta_bounds
#print axioms Kasumi.Impact.Boundary.power_log
#print axioms Kasumi.Impact.Boundary.energy_gap
#print axioms Kasumi.Impact.Boundary.rate_order
#print axioms Kasumi.Impact.Boundary.decay_energy
#print axioms Kasumi.Impact.Boundary.be_energy
#print axioms Kasumi.Impact.Boundary.stopped_energy
#print axioms Kasumi.Impact.Boundary.time_error
#print axioms Kasumi.Impact.Boundary.stop_error
#print axioms Kasumi.Impact.Boundary.stopped_increment
