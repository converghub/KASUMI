import grid_history_march

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}


variable {N n : ℕ} {F : ℕ → ℝ → Field I} {X Y Z : Path I}
  {d : ℕ → ℝ} {p : State I}

/-- The only step budgets in this theorem are integrals of the defect
of the reconstruction. Bounds may differ from step to step. -/
def Covers (g : Mesh I R) (N : ℕ) (h : ℝ) (Z : Path I) (d : ℕ → ℝ) :=
  ∀ n < N, spend g h (Z n) ≤ d n

def budget (n : ℕ) (D : ℝ) (d : ℕ → ℝ) :=
  D + ∑ i ∈ Finset.range n, d i

theorem budget_succ (n : ℕ) (D : ℝ) (d : ℕ → ℝ) :
    budget (n+1) D d = budget n D d + d n := by
  simp only [budget,Finset.sum_range_succ,add_assoc]

variable {D : ℝ}

theorem budget_mono (hh : 0 ≤ h) (hc : Covers g N h Z d) (hn : n ≤ N) :
    budget n D d ≤ budget N D d := by
  unfold budget
  apply add_le_add_left
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) ?_
  intro j hj _
  exact (spend_nonneg g hh _).trans (hc _ (Finset.mem_range.mp hj))

theorem budget_nonneg (hh : 0 ≤ h) (hc : Covers g N h Z d) (hn : n ≤ N) (hd : 0 ≤ D) :
    0 ≤ budget n D d := by
  exact add_nonneg hd (Finset.sum_nonneg fun i hi =>
    (spend_nonneg g hh _).trans (hc _ ((Finset.mem_range.mp hi).trans_le hn)))

theorem prefix_bound (hh : 0 ≤ h) (hx : March g N h F X) (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d) (hn : n ≤ N) :
    Real.sqrt (g.square (Y n 0 - X n 0) + 2*accumulated g n h (Y-X)) ≤ budget n D d := by
  induction n with
  | zero => simpa [accumulated,budget,energyNorm] using hi
  | succ n ih =>
    have hp := shared_bound (hx.trace n hn) (hy.trial n hn)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (accumulated_nonneg g n hh (Y-X)))
      (right_mem_Icc.mpr hh)
    specialize ih (Nat.le_of_succ_le hn)
    rw [add_comm (2*_) (g.square (Y n 0 - X n 0))] at hp
    rw [hx.link n hn,hy.link n hn, budget_succ]
    have k :
        g.square (Y n h - X n h) + 2*accumulated g (n+1) h (Y-X) =
        2*accumulated g n h (Y-X) + g.square (Y n h - X n h) +
          2*loss g h (Y n-X n) := by
      rw [accumulated, Finset.sum_range_succ, accumulated, Pi.sub_apply]
      ring
    rw [k]
    exact hp.trans (add_le_add ih (hc n hn))

theorem prefix_square (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d) (hn : n ≤ N) :
    g.square (Y n 0 - X n 0) + 2*accumulated g n h (Y-X) ≤ (budget n D d)^2 := by
  have s := pow_le_pow_left₀ (Real.sqrt_nonneg _) (prefix_bound hh hx hy hi hc hn) 2
  rw [Real.sq_sqrt (add_nonneg (g.square_nonneg _)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (accumulated_nonneg g n hh _)))] at s
  exact s

theorem node_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d) (hn : n ≤ N) :
    g.energyNorm (Y n 0 - X n 0) ≤ budget n D d :=
  (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (accumulated_nonneg g n hh _)))).trans (prefix_bound hh hx hy hi hc hn)

theorem point_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d)
    (hn : n < N) (ht : t ∈ Icc 0 h) :
    g.energyNorm (Y n t - X n t) ≤ budget (n+1) D d := by
  have j := hy.trial n hn
  have a := shared_bound (hx.trace n hn) j (C:=0) le_rfl ht
  rw [zero_add,zero_add] at a
  rw [budget_succ]
  exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (loss_nonneg g ht.1 _)))).trans (a.trans (add_le_add (node_error hh hx hy hi hc hn.le)
      ((spend_mono g j.1 ht).trans (hc n hn))))

theorem total_heat_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d)
    (hn : n ≤ N) (k : Fin 4) :
    |Real.sqrt (amount g n h k Y) - Real.sqrt (amount g n h k X)| ≤
      budget n D d / Real.sqrt 2 := by
  have cy (i : ℕ) (h : i < n) := trial_continuous (hy.trial i (h.trans_le hn))
  have cx (i : ℕ) (h : i < n) := trace_continuous (hx.trace i (h.trans_le hn))
  have quad : Triple (amount g n h k Y) (amount g n h k X) (amount g n h k (Y-X)) :=
    sum_triple fun i ih => dose_triple g hh (cx i ih) (cy i ih) k
  refine heat_error_of quad (amount_le g hh ?_ k) ?_
    (budget_nonneg hh hc hn ((Real.sqrt_nonneg _).trans hi))
  · exact fun i ih => (cy i ih).sub (cx i ih)
  exact (le_add_of_nonneg_left (g.square_nonneg _)).trans (prefix_square hh hx hy hi hc hn)

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.budget_succ
#print axioms Kasumi.Grid.Mesh.History.budget_mono
#print axioms Kasumi.Grid.Mesh.History.budget_nonneg
#print axioms Kasumi.Grid.Mesh.History.prefix_bound
#print axioms Kasumi.Grid.Mesh.History.prefix_square
#print axioms Kasumi.Grid.Mesh.History.node_error
#print axioms Kasumi.Grid.Mesh.History.point_error
#print axioms Kasumi.Grid.Mesh.History.total_heat_error
