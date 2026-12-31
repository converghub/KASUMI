import grid_history_work

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- Local time starts at zero at the left end of every step.
Only the trace at time zero of the extra entry N is used. -/
abbrev Path (I : Type) := ℕ → ℝ → State I

structure March (g : Mesh I R) (N : ℕ) (h : ℝ) (F : ℕ → ℝ → Field I) (X : Path I) :
    Prop where
  trace : ∀ n < N, Trace g h (F n) (X n)
  link : ∀ n < N, X (n+1) 0 = X n h

structure Reconstruction (g : Mesh I R) (N : ℕ) (h : ℝ)
    (F : ℕ → ℝ → Field I) (Y Z : Path I) : Prop where
  trial : ∀ n < N, Trial g h (F n) (Y n) (Z n)
  link : ∀ n < N, Y (n+1) 0 = Y n h

def accumulated (g : Mesh I R) (N : ℕ) (h : ℝ) (X : Path I) :=
  ∑ n ∈ Finset.range N, loss g h (X n)

def amount (g : Mesh I R) (N : ℕ) (h : ℝ) (k : Fin 4) (X : Path I) :=
  ∑ n ∈ Finset.range N, dose g h k (X n)

def supplied (N : ℕ) (h : ℝ) (F : ℕ → ℝ → Field I) (X : Path I) :=
  ∑ n ∈ Finset.range N, workDone h (F n) (X n)

variable {N n : ℕ} {F : ℕ → ℝ → Field I} {X Y Z : Path I}
  {d : ℕ → ℝ} {p : State I}

theorem exists_march (g : Mesh I R) (hh : 0 ≤ h)
    (hf : ∀ n < N, ContinuousOn (F n) (Icc 0 h)) (p : State I) :
    ∃ X, X 0 0 = p ∧ March g N h F X := by
  have aux : ∀ n (u : State I), ∃ x, x 0 = u ∧ (n < N → Trace g h (F n) x) := by
    intro n u
    by_cases hn : n < N
    · obtain ⟨v,hi,ht⟩ := exists_trace g hh (hf n hn) u
      exact ⟨v,hi,fun _ => ht⟩
    exact ⟨fun _ => u,rfl,fun k => False.elim (hn k)⟩
  choose ψ hψ using aux
  let v : ℕ → State I := Nat.rec p fun n u => ψ n u h
  exact ⟨fun n => ψ n (v n), (hψ 0 p).1,fun n hn => (hψ n (v n)).2 hn,
    fun n _ => (hψ (n+1) (v (n+1))).1⟩

theorem unique_nodes (hh : 0 ≤ h) (hx : March g N h F X) (hy : March g N h F Y)
    (hi : X 0 0 = Y 0 0) (hn : n ≤ N) : X n 0 = Y n 0 := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [hx.link n hn,hy.link n hn]
    exact trace_unique (hx.trace n hn) (hy.trace n hn)
      (ih (Nat.le_of_succ_le hn)) (right_mem_Icc.mpr hh)

theorem unique_paths (hh : 0 ≤ h) (hx : March g N h F X) (hy : March g N h F Y)
    (hi : X 0 0 = Y 0 0) (hn : n < N) : EqOn (X n) (Y n) (Icc 0 h) :=
  trace_unique (hx.trace _ hn) (hy.trace _ hn) (unique_nodes hh hx hy hi hn.le)

theorem accumulated_nonneg (g : Mesh I R) (N : ℕ) (hh : 0 ≤ h) (X : Path I) :
    0 ≤ accumulated g N h X := Finset.sum_nonneg fun _ _ => loss_nonneg g hh _

theorem amount_nonneg (g : Mesh I R) (N : ℕ) (hh : 0 ≤ h) (k : Fin 4) (X : Path I) :
    0 ≤ amount g N h k X := Finset.sum_nonneg fun _ _ => dose_nonneg g hh _ _

theorem sum_amount (g : Mesh I R) (hh : 0 ≤ h)
    (hc : ∀ n < N, ContinuousOn (X n) (Icc 0 h)) :
    ∑ k, amount g N h k X = accumulated g N h X := by
  unfold amount accumulated
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n hn => total_loss g hh (hc n (Finset.mem_range.mp hn))

theorem amount_le (g : Mesh I R) (hh : 0 ≤ h)
    (hc : ∀ n < N, ContinuousOn (X n) (Icc 0 h)) (k : Fin 4) :
    amount g N h k X ≤ accumulated g N h X := by
  rw [← sum_amount g hh hc]
  exact Finset.single_le_sum (fun j _ => amount_nonneg g _ hh j X) (Finset.mem_univ k)

theorem cumulative_work (hh : 0 ≤ h) (hf : ∀ n < N, ContinuousOn (F n) (Icc 0 h))
    (hx : March g N h F X) (hn : n ≤ N) :
    g.square (X n 0) - g.square (X 0 0) + 2*accumulated g n h X = 2*supplied n h F X := by
  induction n with
  | zero => simp [accumulated,supplied]
  | succ n ih =>
    have j := integral_balance hh (hf n hn) (hx.trace n hn)
    specialize ih (Nat.le_of_succ_le hn)
    rw [hx.link n hn,accumulated,supplied,Finset.sum_range_succ,Finset.sum_range_succ]
    unfold accumulated supplied at ih
    linarith only [j,ih]

theorem sum_balance (hh : 0 ≤ h) (hf : ∀ n < N, ContinuousOn (F n) (Icc 0 h))
    (hx : March g N h F X) :
    g.square (X N 0)/2 + (∑ k, amount g N h k X) =
      g.square (X 0 0)/2 + supplied N h F X := by
  rw [sum_amount g hh fun n hn => trace_continuous (hx.trace n hn)]
  linarith only [cumulative_work hh hf hx le_rfl]

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.exists_march
#print axioms Kasumi.Grid.Mesh.History.unique_nodes
#print axioms Kasumi.Grid.Mesh.History.unique_paths
#print axioms Kasumi.Grid.Mesh.History.accumulated_nonneg
#print axioms Kasumi.Grid.Mesh.History.amount_nonneg
#print axioms Kasumi.Grid.Mesh.History.sum_amount
#print axioms Kasumi.Grid.Mesh.History.amount_le
#print axioms Kasumi.Grid.Mesh.History.cumulative_work
#print axioms Kasumi.Grid.Mesh.History.sum_balance
