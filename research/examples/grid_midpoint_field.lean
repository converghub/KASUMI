import grid_midpoint_thermal

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! Pointwise controls. A velocity estimate and the kinematic update
bound displacement even in the null space of the stiffness matrix. -/

variable {h D : ℝ}

theorem velocity_component (x : State I) (hd : 0 ≤ D)
    (a : g.square x ≤ D^2) (i : I) :
    |x.2 i| ≤ D / Real.sqrt (g.mass i) := by
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos (g.positive i))]
  apply le_of_sq_le_sq _ hd
  rw [mul_pow,sq_abs,Real.sq_sqrt (g.positive i).le,mul_comm]
  exact (single_le_sum (f := fun j => g.mass j * (x.2 j)^2)
    (fun j _ => mul_nonneg (g.positive j).le (sq_nonneg _)) (mem_univ i)).trans
    ((mass_le g x).trans a)

theorem spring_component (x : State I) (hd : 0 ≤ D)
    (a : g.square x ≤ D^2) (r : R) :
    |g.spring r * g.row x.1 r| ≤ Real.sqrt (g.spring r) * D := by
  have l : g.spring r * (g.row x.1 r)^2 ≤ D^2 := by
    apply le_trans _ a
    have hm : 0 ≤ ∑ j, g.mass j * (x.2 j)^2 :=
      sum_nonneg fun i _ => mul_nonneg (g.positive i).le (sq_nonneg _)
    unfold square
    refine le_trans ?_ (le_add_of_nonneg_left hm)
    exact single_le_sum (f := fun j => g.spring j * (g.row x.1 j)^2)
      (fun j _ => mul_nonneg (g.elastic j) (sq_nonneg _)) (mem_univ r)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hd)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (g.elastic r),sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left l (g.elastic r)

theorem state_cap (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) :
    g.square (x N - solve g h f (x 0) N) ≤ (budget g h f x N)^2 :=
  (le_add_of_nonneg_right (mul_nonneg zero_le_two
    (loss_nonneg g hh x (solve g h f (x 0)) N))).trans (prefix_error g hh f x N hx)

theorem velocity_error (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) (i : I) :
    |(x N).2 i - (solve g h f (x 0) N).2 i| ≤
      budget g h f x N / Real.sqrt (g.mass i) :=
  velocity_component g _ (budget_nonneg g h f x N) (state_cap g hh f x N hx) i

theorem spring_error (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) (r : R) :
    |g.spring r * (g.row (x N).1 r - g.row (solve g h f (x 0) N).1 r)| ≤
      Real.sqrt (g.spring r) * budget g h f x N := by
  have e := spring_component g _ (budget_nonneg g h f x N) (state_cap g hh f x N hx) r
  rwa [Prod.fst_sub,row_sub,Pi.sub_apply] at e

theorem displacement_error (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) (i : I) :
    |(x N).1 i - (solve g h f (x 0) N).1 i| ≤
      N * h * (budget g h f x N / Real.sqrt (g.mass i)) := by
  let y := solve g h f (x 0)
  let c := budget g h f x N / Real.sqrt (g.mass i)
  have v (n : ℕ) (l : n ≤ N) : |(x n).2 i - (y n).2 i| ≤ c :=
    (velocity_error g hh f x n (fun j hj => hx j (hj.trans_le l)) i).trans
      (div_le_div_of_nonneg_right ((budget_mono g h f x) l) (Real.sqrt_nonneg _))
  suffices a : ∀ n ≤ N, |(x n).1 i - (y n).1 i| ≤ n * h * c from a N le_rfl
  intro n hn
  induction n with
  | zero => simp [y,solve_init]
  | succ n ih =>
    have k := kin_sub (hx n hn) (solve_step g hh f (x 0) n).1 i
    change ((x (n+1)).1 i - (y (n+1)).1 i) - ((x n).1 i - (y n).1 i) =
      h * (((x n).2 i - (y n).2 i + ((x (n+1)).2 i - (y (n+1)).2 i))/2) at k
    have b := Nat.le_of_succ_le hn
    have d := abs_le.mp (v n b)
    have e := abs_le.mp (v (n+1) hn)
    have t := abs_le.mp (ih b)
    rw [abs_le]
    push_cast
    constructor <;> linarith only [t.1,t.2,k,
      mul_le_mul_of_nonneg_left d.1 hh,mul_le_mul_of_nonneg_left d.2 hh,
      mul_le_mul_of_nonneg_left e.1 hh,mul_le_mul_of_nonneg_left e.2 hh]

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.velocity_component
#print axioms Kasumi.Grid.Mesh.Midpoint.spring_component
#print axioms Kasumi.Grid.Mesh.Midpoint.state_cap
#print axioms Kasumi.Grid.Mesh.Midpoint.velocity_error
#print axioms Kasumi.Grid.Mesh.Midpoint.spring_error
#print axioms Kasumi.Grid.Mesh.Midpoint.displacement_error
