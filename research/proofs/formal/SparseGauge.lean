import SparseMaximum

/-! A single gas pressure integral realizes an arbitrary sum over the hidden pressure ratios. The transducer includes the known geometric factor. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {r : Coords N}

variable {C : ℕ → Set ℝ}

open SlipShock (j)
variable (D₀ : ℝ) (u : ℝ → ℝ) (y α : ℝ)

def channel (f : ℝ → ℝ) := gauge (fun p => (p-1)/(p+3)*f p)

theorem read_cell (f : ℝ → ℝ) (s : ℝ) (hp : Admits a x) :
    cell hp D₀ u y α s (channel f) = 2*lag a s*f x := by
  rw [channel,gauge,pressure_read]
  norm_num [j]
  have hx : 0<x+3 := by linarith only [Buried.positive hp]
  have hh := (inside hp s).2
  field_simp
  linear_combination 2*f x*hh

theorem moment_read (f : ℝ → ℝ) (s : ℝ) (S : Train a) :
    read D₀ u y α S s (channel f) = 2*lag a s*testSum S.points f := by
  rw [read,transform _ _ _ (fun p h => read_cell D₀ u y α f s h),test_scale]

def sensor (o : ℝ) (S : Train a) (s : ℝ) (i : ℕ) :=
  read D₀ u y α S s (channel (fun p => (p-o)^(i+1)))/(2*lag a s)

theorem calibrated (S : Train a) (s : ℝ) (hs : 0≤s) (i : ℕ) :
    sensor D₀ u y α o S s i=powersAt o S (i+1) := by
  rw [sensor,moment_read,mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (lag_pos a hs).ne')]
  rfl

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.read_cell
#print axioms Kasumi.Buried.Moment.Sparse.moment_read
#print axioms Kasumi.Buried.Moment.Sparse.calibrated
