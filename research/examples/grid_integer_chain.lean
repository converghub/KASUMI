import grid_integer_report

namespace Kasumi.Grid.Integer.Sparse.Model

/-! Connect every prefix of a stored trajectory to the exact midpoint
solve on the same mesh. No continuation past the requested step is used.
Only the two state arrays of the terminal record are inspected. -/

noncomputable section

open Finset Mesh.Midpoint

variable (m : Model) (hc : m.check = true) (a : ℕ → Input) (N : ℕ)

structure Chain : Prop where
  sizes : ∀ n < N, m.accept (a n) = true
  displacement : ∀ n < N, (a (n+1)).D = (m.run (a n)).D
  velocity : ∀ n < N, (a (n+1)).V = (m.run (a n)).V

def nodes (n : ℕ) := (m.dense hc).old (m.data (a n))

def forcing (n : ℕ) := (m.dense hc).meanForce (m.data (a n))

def costAt (n : ℕ) : ℚ :=
  (m.dense hc).cost (vector m.m2.size (m.run (a n)).R0)

def radius (n : ℕ) := ∑ j ∈ range n, Real.sqrt (m.costAt hc a j:ℝ)

def amount (n : ℕ) (c : Fin 4) :=
  ((∑ j ∈ range n, get (m.run (a j)).heat c : ℤ):ℝ) / (m.dense hc).heatScale

def signedWork (n : ℕ) :=
  ((∑ j ∈ range n, (m.run (a j)).work : ℤ):ℝ) / (m.dense hc).heatScale

def supplied (n : ℕ) :=
  ((∑ j ∈ range n, (m.dense hc).applied (m.data (a j)) : ℤ):ℝ) / (m.dense hc).heatScale

variable {N} (p : m.Chain a N)
include p

theorem next_eq (n : ℕ) (hn : n < N) :
    m.nodes hc a (n+1) = (m.dense hc).next (m.data (a n)) := by
  change (m.dense hc).state (vector m.m2.size (a (n+1)).D)
    (vector m.m2.size (a (n+1)).V) = _
  rw [p.displacement n hn,p.velocity n hn]
  exact (m.run_measures hc (a n)).state_eq

theorem kinematic (n : ℕ) (hn : n < N) :
    Kinematic (m.dense hc).h (m.nodes hc a n) (m.nodes hc a (n+1)) := by
  rw [m.next_eq hc a p n hn]
  exact (m.dense hc).kinematic (m.data (a n))

theorem mid_eq (n : ℕ) (hn : n < N) :
    mid (m.nodes hc a) n = (m.dense hc).midV (m.data (a n)) := by
  rw [mid,m.next_eq hc a p n hn]
  exact (m.dense hc).midpoint_v (m.data (a n))

theorem budget_eq (n : ℕ) (hn : n ≤ N) :
    budget (m.dense hc).mesh (m.dense hc).h (m.forcing hc a) (m.nodes hc a) n =
    m.radius hc a n := by
  apply sum_congr rfl
  intro j hj
  rw [m.next_eq hc a p j ((mem_range.mp hj).trans_le hn),nodes,forcing,
    Integer.Model.residual_zero,Integer.Model.dual_scaled,costAt,m.R0_eq hc]

theorem heat_eq_sum (n : ℕ) (hn : n ≤ N) (c : Fin 4) :
    H (m.dense hc).mesh (m.dense hc).h (m.nodes hc a) n c = m.amount hc a n c := by
  rw [H,amount]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  rw [m.mid_eq hc a p j ((mem_range.mp hj).trans_le hn)]
  exact (m.run_measures hc (a j)).heat c

theorem signedWork_eq (n : ℕ) (hn : n ≤ N) :
    residualWork (m.dense hc).mesh (m.dense hc).h (m.forcing hc a) (m.nodes hc a) n =
    m.signedWork hc a n := by
  rw [residualWork,signedWork]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  have h := (mem_range.mp hj).trans_le hn
  rw [m.mid_eq hc a p j h,m.next_eq hc a p j h,nodes,forcing,m.work_eq hc]
  exact (m.dense hc).residual_work _

theorem supplied_eq (n : ℕ) (hn : n ≤ N) :
    work (m.dense hc).h (m.forcing hc a) (m.nodes hc a) n = m.supplied hc a n := by
  rw [work,supplied]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  rw [m.mid_eq hc a p j ((mem_range.mp hj).trans_le hn)]
  exact (m.dense hc).applied_unit _

end
end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.next_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.kinematic
#print axioms Kasumi.Grid.Integer.Sparse.Model.mid_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.budget_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.heat_eq_sum
#print axioms Kasumi.Grid.Integer.Sparse.Model.signedWork_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.supplied_eq
