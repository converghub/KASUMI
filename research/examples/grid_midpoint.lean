import grid_midpoint_field

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! End-to-end certificate for the grid equations at the selected
resolution. The measured midpoint power is compared with the unique
exact midpoint solve on the very same mesh, step and applied load.
Shock heat supplied independently of the iteration is unchanged. -/

variable {h : ℝ}

theorem absolute_heat_error (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) (k : Fin 4) :
    let y := solve g h f (x 0)
    let D := budget g h f x N
    |H g h y N k - H g h x N k| ≤ Real.sqrt (2 * H g h x N k) * D + D^2/2 :=
  heat_bar (H_nonneg g hh x N k) (H_nonneg g hh _ N k) (heat_error g hh f x N hx k)

structure Certificate (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ) : Prop where
  initial : solve g h f (x 0) 0 = x 0
  equations : ∀ n, g.Step h (f n) (solve g h f (x 0) n) (solve g h f (x 0) (n+1))
  unique : ∀ y : ℕ → State I, y 0 = x 0 →
    (∀ n < N, g.Step h (f n) (y n) (y (n+1))) →
    ∀ n ≤ N, y n = solve g h f (x 0) n
  reported : ∀ n ≤ N, g.square (x n) - g.square (x 0) + 2 * (∑ k, H g h x n k) =
    2 * work h f x n + 2 * residualWork g h f x n
  physical : ∀ n ≤ N, let y := solve g h f (x 0)
    g.square (y n) - g.square (x 0) + 2 * (∑ k, H g h y n k) = 2 * work h f y n
  state : ∀ n ≤ N, let y := solve g h f (x 0)
    g.square (x n - y n) + 2 * loss g h x y n ≤ (budget g h f x n)^2
  joint : ∀ n ≤ N, let y := solve g h f (x 0)
    g.square (x n-y n) +
      2*(∑ k, (Real.sqrt (H g h x n k) - Real.sqrt (H g h y n k))^2) ≤
      (budget g h f x n)^2
  velocity : ∀ n ≤ N, ∀ i, |(x n).2 i - (solve g h f (x 0) n).2 i| ≤
    budget g h f x n / Real.sqrt (g.mass i)
  displacement : ∀ n ≤ N, ∀ i, |(x n).1 i - (solve g h f (x 0) n).1 i| ≤
    n * h * (budget g h f x n / Real.sqrt (g.mass i))
  restoring : ∀ n ≤ N, ∀ r,
    |g.spring r * (g.row (x n).1 r - g.row (solve g h f (x 0) n).1 r)| ≤
      Real.sqrt (g.spring r) * budget g h f x n
  roots : ∀ n ≤ N, ∀ k, let y := solve g h f (x 0)
    |Real.sqrt (H g h x n k) - Real.sqrt (H g h y n k)| ≤
      budget g h f x n / Real.sqrt 2
  bars : ∀ n ≤ N, ∀ k, let y := solve g h f (x 0)
    let D := budget g h f x n
    |H g h y n k - H g h x n k| ≤ Real.sqrt (2 * H g h x n k) * D + D^2/2

theorem certify (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) :
    Certificate g h f x N := by
  have shorten (n : ℕ) (hn : n ≤ N) : ∀ j < n, Kinematic h (x j) (x (j+1)) :=
    fun j hj => hx j (hj.trans_le hn)
  exact {
    initial := solve_init g h f _
    equations := solve_step g hh f _
    unique := fun y hy p => unique_prefix g hh f _ y hy p
    reported := fun n hn => total_balance g h f x n (shorten n hn)
    physical := fun n _ => exact_balance g hh f _ n
    state := fun n hn => prefix_error g hh f x n (shorten n hn)
    joint := fun n hn => field_and_heat g hh f x n (shorten n hn)
    velocity := fun n hn => velocity_error g hh f x n (shorten n hn)
    displacement := fun n hn => displacement_error g hh f x n (shorten n hn)
    restoring := fun n hn => spring_error g hh f x n (shorten n hn)
    roots := fun n hn => heat_error g hh f x n (shorten n hn)
    bars := fun n hn => absolute_heat_error g hh f x n (shorten n hn) }

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.absolute_heat_error
#print axioms Kasumi.Grid.Mesh.Midpoint.certify
