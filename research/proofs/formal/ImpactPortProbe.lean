import ImpactPortOutput

/-! Three scalar outputs, all from stopped paths. At the requested mesh record the current run and a zero-sweep run. Halve the time step and replay the zero-sweep run. No heat, equilibrium, or velocity data are used. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def gain (h : ℝ) (n j : ℕ) := ratio (P h) (Q h j) n
def bridge (h : ℝ) := 2*cut (h/2)-cut h
def exactGain (h : ℝ) (n : ℕ) := speed h n + cut h

def samples (h : ℝ) (m n j : ℕ) (x : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![sumError (lift h m n j x),sumError (lift h m n 0 x),sumError (lift (h/2) m (2*n) 0 x)]

def triple (x : Fin 8 → ℝ) : Fin 3 → ℝ := ![x 5,x 6,x 7]

def excess (h : ℝ) (n j : ℕ) (y : Fin 3 → ℝ) := (y 0 - y 1) / gain h n j

def infer (h : ℝ) (n j : ℕ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let D := excess h n j y
  ![2*y 2-y 1 + bridge h*D, 2*(y 1-y 2)+(exactGain h n-bridge h)*D, damping h n j*D]

theorem zero_sweep (hh : 0 < h) (n : ℕ) : net h n 0 = -cut h := by
  rw [net_eq]
  have e : Q h 0 = 1 := by
    rw [Q,Relax.factor,eps,pow_zero,one_mul,div_self (by positivity),one_pow]
  simp [ratio,e]

theorem gain_pos (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) : 0 < gain h n j := by
  have ha := pressure hh
  have hb := ha.1.trans (momentum_order hh j)
  exact div_pos (sub_pos.mpr (pow_lt_one₀ hb.le (retained_lag hh hj) hn.ne'))
    (sub_pos.mpr (pow_lt_one₀ ha.1.le ha.2 hn.ne'))

theorem gain_split (h : ℝ) (n j : ℕ) :
    gain h n j = exactGain h n + damping h n j := by
  have z := net_eq h n j
  unfold net at z
  unfold gain exactGain
  linarith only [z]

theorem drag_observed (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (m : ℕ)
    (x : Fin 5 → ℝ) : excess h n j (samples h m n j x) = x 1 := by
  apply (div_eq_iff (gain_pos hh hn hj).ne').mpr
  change sumError (lift h m n j x) - sumError (lift h m n 0 x) = _
  rw [total,total,zero_sweep hh,net_eq,gain]
  ring

theorem weight_double (m n : ℕ) : weight m (2*n) = weight m n/2 := by
  rw [weight,weight]
  push_cast
  ring

theorem outputs (h : ℝ) (n j : ℕ) (m : ℕ) (x : Fin 5 → ℝ) (hh : 0 < h) :
    let y := samples h m n j x
    y 1 = -cut h*x 1 + space m (x 2) (x 3) + weight m n*(x 2/4-x 3/28) ∧
    y 2 = -cut (h/2)*x 1 + space m (x 2) (x 3) + weight m n/2*(x 2/4-x 3/28) := by
  intro y
  change sumError (lift h m n 0 x) = _ ∧ sumError (lift (h/2) m (2*n) 0 x) = _
  rw [total,total,zero_sweep hh,zero_sweep (half_pos hh),threshold,threshold,weight_double,space]
  constructor <;> ring

theorem three (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (m : ℕ) (x : Fin 5 → ℝ) :
    infer h n j (samples h m n j x) = triple (lift h m n j x) := by
  obtain ⟨hy,hz⟩ := outputs h n j m x hh
  simp only [infer,drag_observed hh hn hj,hy,hz]
  funext i
  fin_cases i
  · change _ = space m (x 2) (x 3)
    simp [bridge]
    ring
  · change _ = time h m n (x 1) (x 2) (x 3)
    simp [time,exactGain,bridge]
    ring
  rfl

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.zero_sweep
#print axioms Kasumi.Impact.Port.gain_pos
#print axioms Kasumi.Impact.Port.gain_split
#print axioms Kasumi.Impact.Port.drag_observed
#print axioms Kasumi.Impact.Port.weight_double
#print axioms Kasumi.Impact.Port.outputs
#print axioms Kasumi.Impact.Port.three
