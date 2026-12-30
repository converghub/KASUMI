import ImpactPortDrain
import ImpactRelaxTime

/-! Right-endpoint quadrature of both channels. All sums telescope, so evaluating the resulting expressions needs powers and exponentials independently of the number of panels. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def cut (h : ℝ) := (2*h)/(Real.exp (2*h)-1)
def release (u t : ℝ) := u^2 - (decay u 0 t)^2
def lag (κ k T h : ℝ) := κ*k*T*h/2

theorem clock (h : ℝ) (i : ℕ) : grid 0 h (i+1) = grid 0 h i + h := by
  simp only [Relax.grid,Nat.cast_add,Nat.cast_one]
  ring

theorem exact_drag (u : ℝ) (hh : 0 < h) (i : ℕ) :
    cut h * ((decay u 0 (grid 0 h i))^2 - (decay u 0 (grid 0 h (i+1)))^2) =
    h * (2*(decay u 0 (grid 0 h (i+1)))^2) := by
  have hn : 0 < Real.exp (2*h) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have e : (decay u 0 (grid 0 h i))^2 =
      (decay u 0 (grid 0 h (i+1)))^2 * Real.exp (2*h) := by
    rw [square_decay,square_decay,mul_assoc,←Real.exp_add,clock]
    ring_nf
  rw [e,cut]
  field_simp
  ring

theorem total_port (u κ ν k : ℝ) (hh : 0 < h) (n : ℕ) :
    accumulated (drain u κ ν k) h n =
    cut h * release u (grid 0 h n) + bias κ ν k (grid 0 h n) - lag κ k (grid 0 h n) h := by
  induction n with
  | zero => simp [accumulated,Relax.start_grid,release,bias,lag,Relax.initial_decay]
  | succ i ih =>
    rw [paid,ih,drain,mul_add,←exact_drag u hh,clock]
    unfold bias lag release
    ring

theorem cut_interval (hh : 0 < h) : 0 < cut h ∧ cut h < 1 := by
  have x : 2*h < Real.exp (2*h) - 1 := lt_sub_iff_add_lt.mpr
    (Real.add_one_lt_exp (by positivity))
  exact ⟨div_pos (by positivity) (by linarith), (div_lt_one (by linarith :
    0 < Real.exp (2*h) - 1)).mpr x⟩

theorem rectangle (hh : 0 < h) : 1-h ≤ cut h := by
  let F := fun x : ℝ => (x-1)*Real.exp (2*x)+x+1
  have d (x : ℝ) : HasDerivAt F ((2*x-1)*Real.exp (2*x)+1) x := by
    have z := hasDerivAt_id' x
    convert ((((z.sub_const 1).mul (z.const_mul 2).exp).add z).add_const 1) using 1
    ring
  have hm : Monotone F := by
    apply monotone_of_hasDerivAt_nonneg d
    intro x
    have e := Real.add_one_le_exp (-(2*x))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at e
    change 0 ≤ (2*x-1)*Real.exp (2*x)+1
    linarith only [e]
  have q := hm hh.le
  simp only [F,mul_zero,Real.exp_zero] at q
  apply (le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (by positivity : 0 < 2*h)))).mpr
  linarith only [q]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.clock
#print axioms Kasumi.Impact.Port.exact_drag
#print axioms Kasumi.Impact.Port.total_port
#print axioms Kasumi.Impact.Port.cut_interval
#print axioms Kasumi.Impact.Port.rectangle
