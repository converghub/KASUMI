import grid_midpoint_dual

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! Work and error on arbitrary prefixes. Velocities are evaluated at
the midpoint of each stored pair of endpoints. -/

def mid (x : ℕ → State I) (n : ℕ) := midpoint (x n).2 (x (n+1)).2

def H (h : ℝ) (x : ℕ → State I) (N : ℕ) (k : Fin 4) :=
  ∑ n ∈ range N, h * g.heat k (mid x n)

def work (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ) :=
  ∑ n ∈ range N, h * pairing (f n) (mid x n)

def residualWork (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ) :=
  ∑ n ∈ range N, pairing (g.residual h (f n) (x n) (x (n+1))) (mid x n)

def budget (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ) :=
  ∑ n ∈ range N, g.dual (g.residual h (f n) (x n) (x (n+1)))

def loss (h : ℝ) (x y : ℕ → State I) (N : ℕ) :=
  ∑ n ∈ range N, h * g.power (mid x n - mid y n)

variable {h : ℝ}

theorem H_nonneg (hh : 0 ≤ h) (x : ℕ → State I) (N : ℕ) (k : Fin 4) :
    0 ≤ H g h x N k :=
  sum_nonneg fun _ _ => mul_nonneg hh (g.heat_nonneg _ _)

theorem loss_nonneg (hh : 0 ≤ h) (x y : ℕ → State I) (N : ℕ) :
    0 ≤ loss g h x y N :=
  sum_nonneg fun _ _ => mul_nonneg hh (g.power_nonneg _)

theorem budget_nonneg (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ) :
    0 ≤ budget g h f x N :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem budget_mono (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) :
    Monotone (budget g h f x) := by
  intro k l hkl
  exact sum_le_sum_of_subset_of_nonneg (range_mono hkl)
    (fun _ _ _ => Real.sqrt_nonneg _)

theorem total_heat (h : ℝ) (x : ℕ → State I) (N : ℕ) :
    (∑ k, H g h x N k) = ∑ n ∈ range N, h * g.power (mid x n) := by
  unfold H
  rw [sum_comm]
  simp only [← mul_sum,power_split]

theorem total_balance (h : ℝ) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) :
    g.square (x N) - g.square (x 0) + 2*(∑ k, H g h x N k) =
      2*work h f x N + 2*residualWork g h f x N := by
  rw [total_heat]
  induction N with
  | zero => simp [work,residualWork]
  | succ n ih =>
    specialize ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    have a := balance g (f n) (hx n (Nat.lt_succ_self n))
    dsimp only at a
    unfold work residualWork at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    unfold mid at ih ⊢
    linarith only [a,ih]

theorem exact_balance (hh : 0 ≤ h) (f : ℕ → Field I) (s : State I) (N : ℕ) :
    let y := solve g h f s
    g.square (y N) - g.square s + 2*(∑ k, H g h y N k) = 2*work h f y N := by
  have a := total_balance g h f (solve g h f s) N (fun n _ => (solve_step g hh f s n).1)
  have z : residualWork g h f (solve g h f s) N = 0 := by
    apply sum_eq_zero
    intro n _
    rw [(solve_step g hh f s n).2,pairing_zero]
  rw [z,mul_zero,add_zero,solve_init] at a
  exact a

theorem comparison (hh : 0 ≤ h) (f : ℕ → Field I) (x y : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1)))
    (hy : ∀ n < N, g.Step h (f n) (y n) (y (n+1))) :
    Real.sqrt (g.square (x N-y N) + 2*loss g h x y N) ≤
      g.energyNorm (x 0-y 0) + budget g h f x N := by
  induction N with
  | zero => simp [energyNorm,loss,budget]
  | succ n ih =>
    specialize ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
      (fun j hj => hy j (Nat.lt_succ_of_lt hj))
    have a := funded_step g hh (hx n (Nat.lt_succ_self n)) (hy n (Nat.lt_succ_self n))
      (mul_nonneg zero_le_two (loss_nonneg g hh x y n))
    have l : 2*loss g h x y (n+1) =
        2*loss g h x y n + 2*h*g.power (mid x n - mid y n) := by
      unfold loss
      rw [sum_range_succ,mul_add,← mul_assoc]
    rw [l,budget,sum_range_succ,← add_assoc (g.energyNorm _)]
    exact a.trans (add_le_add_right ih _)

theorem prefix_error (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) :
    let y := solve g h f (x 0)
    g.square (x N-y N) + 2*loss g h x y N ≤ (budget g h f x N)^2 := by
  have a := comparison g hh f x (solve g h f (x 0)) N hx
    (fun n _ => solve_step g hh f _ n)
  rw [solve_init,sub_self,energyNorm,square_zero,Real.sqrt_zero,zero_add] at a
  exact (Real.sqrt_le_iff.mp a).2

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.H_nonneg
#print axioms Kasumi.Grid.Mesh.Midpoint.loss_nonneg
#print axioms Kasumi.Grid.Mesh.Midpoint.budget_nonneg
#print axioms Kasumi.Grid.Mesh.Midpoint.budget_mono
#print axioms Kasumi.Grid.Mesh.Midpoint.total_heat
#print axioms Kasumi.Grid.Mesh.Midpoint.total_balance
#print axioms Kasumi.Grid.Mesh.Midpoint.exact_balance
#print axioms Kasumi.Grid.Mesh.Midpoint.comparison
#print axioms Kasumi.Grid.Mesh.Midpoint.prefix_error
