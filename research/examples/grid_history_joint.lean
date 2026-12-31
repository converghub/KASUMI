import grid_history_prefix

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}


variable {N n : ℕ} {F : ℕ → ℝ → Field I} {X Y Z : Path I}
  {d : ℕ → ℝ} {p : State I}

variable {D : ℝ}

/-- A single residual budget pays simultaneously for all channels
and for the terminal mechanical error. -/
theorem joint_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d) (hn : n ≤ N) :
    g.square (Y n 0 - X n 0) +
      2 * (∑ k, (Real.sqrt (amount g n h k Y) - Real.sqrt (amount g n h k X))^2) ≤
      (budget n D d)^2 := by
  have cy (i : ℕ) (u : i < n) := trial_continuous (hy.trial i (u.trans_le hn))
  have cx (i : ℕ) (u : i < n) := trace_continuous (hx.trace i (u.trans_le hn))
  have cp : ∀ i < n, ContinuousOn ((Y-X) i) (Icc 0 h) :=
    fun i u => (cy i u).sub (cx i u)
  refine le_trans ?_ (prefix_square hh hx hy hi hc hn)
  rw [← sum_amount g hh cp]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine Finset.sum_le_sum fun k _ => ?_
  have q : Triple (amount g n h k Y) (amount g n h k X) (amount g n h k (Y-X)) :=
    sum_triple fun i u => dose_triple g hh (cx i u) (cy i u) k
  have a := pow_le_pow_left₀ (abs_nonneg _) (root_distance q) 2
  rwa [sq_abs,Real.sq_sqrt q.third] at a

theorem all_channels_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d) (hn : n ≤ N) :
    |Real.sqrt (accumulated g n h Y) - Real.sqrt (accumulated g n h X)| ≤
      budget n D d / Real.sqrt 2 := by
  have cy (i : ℕ) (u : i < n) := trial_continuous (hy.trial i (u.trans_le hn))
  have cx (i : ℕ) (u : i < n) := trace_continuous (hx.trace i (u.trans_le hn))
  have q (k : Fin 4) : Triple (amount g n h k Y) (amount g n h k X) (amount g n h k (Y-X)) :=
    sum_triple fun i u => dose_triple g hh (cx i u) (cy i u) k
  have p : Triple (accumulated g n h Y) (accumulated g n h X) (accumulated g n h (Y-X)) := by
    have cp : ∀ i < n, ContinuousOn ((Y-X) i) (Icc 0 h) :=
      fun i u => (cy i u).sub (cx i u)
    rw [← sum_amount g hh cy,← sum_amount g hh cx,← sum_amount g hh cp]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact triple_add (q _) (triple_add (q _) (triple_add (q _) (q _)))
  exact heat_error_of p le_rfl
    ((le_add_of_nonneg_left (g.square_nonneg _)).trans (prefix_square hh hx hy hi hc hn))
    (budget_nonneg hh hc hn ((Real.sqrt_nonneg _).trans hi))

theorem amount_bounds {A B e : ℝ} (hb : 0 ≤ B)
    (he : |Real.sqrt A - Real.sqrt B| ≤ e) :
    (max 0 (Real.sqrt A - e))^2 ≤ B ∧ B ≤ (Real.sqrt A + e)^2 := by
  have p := abs_le.mp he
  have l : max 0 (Real.sqrt A-e) ≤ Real.sqrt B :=
    max_le (Real.sqrt_nonneg _) (by linarith only [p.2])
  have u : Real.sqrt B ≤ Real.sqrt A + e := by linarith only [p.1]
  have a := pow_le_pow_left₀ (le_max_left _ _) l 2
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  rw [Real.sq_sqrt hb] at a b
  exact ⟨a,b⟩

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.joint_error
#print axioms Kasumi.Grid.Mesh.History.all_channels_error
#print axioms Kasumi.Grid.Mesh.History.amount_bounds
