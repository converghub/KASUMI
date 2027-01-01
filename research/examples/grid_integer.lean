import grid_integer_upper

namespace Kasumi.Grid.Integer.Sparse.Model

/-! Integer records on a validated sparse grid. For each prefix the
observed heat, signed work and dual radius are the inputs of the
midpoint theorem. An executable rational bound controls the joint error.
The comparison trajectory solves the selected mesh equations. -/

noncomputable section
open Finset Mesh.Midpoint

variable (m : Model) (hc : m.check = true) (a : ℕ → Input)

def comparison (n : ℕ) :=
  solve (m.dense hc).mesh (m.dense hc).h (m.forcing hc a) (m.nodes hc a 0) n

def exactHeat (n : ℕ) (c : Fin 4) :=
  H (m.dense hc).mesh (m.dense hc).h (m.comparison hc a) n c

def cap (n bits : ℕ) : ℚ :=
  ∑ j ∈ range n, m.normUpper (m.run (a j)).R0 bits

structure Verified (N : ℕ) : Prop where
  sizes : ∀ n < N, m.accept (a n) = true ∧ m.Shape (m.run (a n))
  measures : ∀ n < N, m.Measures hc (a n) (m.run (a n))
  midpoint : Mesh.Midpoint.Certificate (m.dense hc).mesh (m.dense hc).h
    (m.forcing hc a) (m.nodes hc a) N
  radius : ∀ n ≤ N, budget (m.dense hc).mesh (m.dense hc).h
    (m.forcing hc a) (m.nodes hc a) n = m.radius hc a n
  heat : ∀ n ≤ N, ∀ c, H (m.dense hc).mesh (m.dense hc).h
    (m.nodes hc a) n c = m.amount hc a n c
  work : ∀ n ≤ N, residualWork (m.dense hc).mesh (m.dense hc).h
    (m.forcing hc a) (m.nodes hc a) n = m.signedWork hc a n
  balance : ∀ n ≤ N,
    (m.dense hc).mesh.square (m.nodes hc a n) - (m.dense hc).mesh.square (m.nodes hc a 0) +
      2 * (∑ c, m.amount hc a n c) = 2 * m.supplied hc a n + 2 * m.signedWork hc a n
  joint : ∀ n ≤ N, ∀ bits,
    (m.dense hc).mesh.square (m.nodes hc a n - m.comparison hc a n) +
      2 * (∑ c, (Real.sqrt (m.amount hc a n c) - Real.sqrt (m.exactHeat hc a n c))^2) ≤
    (m.cap a n bits:ℝ)^2
  velocity : ∀ n ≤ N, ∀ bits i,
    |(m.nodes hc a n).2 i - (m.comparison hc a n).2 i| ≤
      (m.cap a n bits:ℝ) / Real.sqrt ((m.dense hc).mesh.mass i)
  displacement : ∀ n ≤ N, ∀ bits i,
    |(m.nodes hc a n).1 i - (m.comparison hc a n).1 i| ≤
      n * (m.dense hc).h * ((m.cap a n bits:ℝ) / Real.sqrt ((m.dense hc).mesh.mass i))
  bars : ∀ n ≤ N, ∀ bits c, |m.exactHeat hc a n c - m.amount hc a n c| ≤
    Real.sqrt (2 * m.amount hc a n c) * (m.cap a n bits:ℝ) + (m.cap a n bits:ℝ)^2/2

theorem certify {N : ℕ} (p : m.Chain a N) : m.Verified hc a N := by
  have t := Mesh.Midpoint.certify (m.dense hc).mesh (m.dense hc).step_pos.le
    (m.forcing hc a) (m.nodes hc a) N (m.kinematic hc a p)
  have hr (n : ℕ) (hn : n ≤ N) (bits : ℕ) :
      budget (m.dense hc).mesh (m.dense hc).h (m.forcing hc a) (m.nodes hc a) n ≤
        (m.cap a n bits:ℝ) := by
    rw [m.budget_eq hc a p n hn]
    exact m.radius_upper hc a n bits
  have hs (n : ℕ) (hn : n ≤ N) (bits : ℕ) :=
    pow_le_pow_left₀ (budget_nonneg _ _ _ _ _) (hr n hn bits) 2
  refine ⟨fun n h => ⟨p.sizes n h,m.output_shape _⟩,fun _ _ => m.run_measures hc _,t,
    m.budget_eq hc a p,m.heat_eq_sum hc a p,m.signedWork_eq hc a p,?_,?_,?_,?_,?_⟩
  · intro n hn
    simpa only [m.heat_eq_sum hc a p n hn,m.supplied_eq hc a p n hn,
      m.signedWork_eq hc a p n hn] using t.reported n hn
  · intro n hn bits
    apply le_trans _ (hs n hn bits)
    simpa only [m.heat_eq_sum hc a p n hn] using t.joint n hn
  · intro n hn bits i
    exact (t.velocity n hn i).trans (div_le_div_of_nonneg_right (hr n hn bits) (Real.sqrt_nonneg _))
  · intro n hn bits i
    exact (t.displacement n hn i).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hr n hn bits) (Real.sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (m.dense hc).step_pos.le))
  · intro n hn bits c
    have b := t.bars n hn c
    dsimp only at b
    rw [m.heat_eq_sum hc a p n hn] at b
    exact b.trans (add_le_add (mul_le_mul_of_nonneg_left (hr n hn bits) (Real.sqrt_nonneg _))
      (div_le_div_of_nonneg_right (hs n hn bits) zero_le_two))

end
end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.certify
