import grid_history_motion

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}


variable {N n : ℕ} {F : ℕ → ℝ → Field I} {X Y Z : Path I}
  {d : ℕ → ℝ} {p : State I}

variable {D : ℝ}

/-- All meshes may have rigid modes. A bound on the position defect
also covers those modes. The integral vanishes for an exactly
kinematic interpolation. -/
def travel (g : Mesh I R) (n : ℕ) (h D : ℝ) (d : ℕ → ℝ) (Z : Path I) :=
  ∑ i ∈ Finset.range n, (h * budget (i+1) D d + drift g h (Z i))

theorem travel_succ (g : Mesh I R) (n : ℕ) (h D : ℝ) (d : ℕ → ℝ) (Z : Path I) :
    travel g (n+1) h D d Z =
      travel g n h D d Z + (h * budget (n+1) D d + drift g h (Z n)) := by
  rw [travel,travel,Finset.sum_range_succ]

theorem velocity_control (g : Mesh I R) (u : State I) (i : I) :
    |u.2 i| ≤ g.energyNorm u / Real.sqrt (g.mass i) := by
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos (g.positive i))]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,sq_abs,Real.sq_sqrt (g.positive i).le,mul_comm,Real.sq_sqrt (g.square_nonneg u)]
  unfold square
  exact (Finset.single_le_sum (f := fun j => g.mass j * (u.2 j)^2)
    (fun j _ => mul_nonneg (g.positive j).le (sq_nonneg _)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (g.elastic j) (sq_nonneg _)))

theorem velocity_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d)
    (hn : n < N) (ht : t ∈ Icc 0 h) (i : I) :
    |(Y n t).2 i - (X n t).2 i| ≤ budget (n+1) D d / Real.sqrt (g.mass i) :=
  (velocity_control g (Y n t - X n t) i).trans
    (div_le_div_of_nonneg_right (point_error hh hx hy hi hc hn ht) (Real.sqrt_nonneg _))

theorem restoring_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d)
    (hn : n < N) (ht : t ∈ Icc 0 h) (r : R) :
    |g.spring r * (g.row (Y n t).1 r - g.row (X n t).1 r)| ≤
      Real.sqrt (g.spring r) * budget (n+1) D d := by
  let u := Y n t - X n t
  have q : g.spring r * (g.row u.1 r)^2 ≤ g.square u :=
    (Finset.single_le_sum (f := fun j => g.spring j * (g.row u.1 j)^2)
      (fun j _ => mul_nonneg (g.elastic j) (sq_nonneg _)) (Finset.mem_univ r)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
        mul_nonneg (g.positive j).le (sq_nonneg _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (point_error hh hx hy hi hc hn ht)
    (Real.sqrt_nonneg _))
  rw [← row_sub, abs_mul, abs_of_nonneg (g.elastic r)]
  have key := Real.sqrt_le_sqrt q
  rw [Real.sqrt_mul (g.elastic r),Real.sqrt_sq_eq_abs] at key
  have b := mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg (g.spring r))
  rw [← mul_assoc,Real.mul_self_sqrt (g.elastic r)] at b
  exact b

theorem segment_motion (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d)
    (hn : n < N) (ht : t ∈ Icc 0 h) :
    position g (Y n t - X n t) ≤ position g (Y n 0 - X n 0) +
      (h * budget (n+1) D d + drift g h (Z n)) := by
  have hp := position_bound (difference (hx.trace n hn) (hy.trial n hn))
    (fun _ hs => point_error hh hx hy hi hc hn hs) ht
  have ha := budget_nonneg hh hc hn ((Real.sqrt_nonneg _).trans hi)
  rw [add_assoc] at hp
  exact hp.trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right ht.2 ha)
    (drift_mono g (hy.trial n hn).1 ht)) _)

theorem node_motion (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d) (hn : n ≤ N) :
    position g (Y n 0 - X n 0) ≤ position g (Y 0 0 - X 0 0) + travel g n h D d Z := by
  induction n with
  | zero => simp [travel]
  | succ n ih =>
    rw [hy.link n hn, hx.link n hn, travel_succ, ← add_assoc]
    exact (segment_motion hh hx hy hi hc hn (right_mem_Icc.mpr hh)).trans
      (add_le_add_right (ih (Nat.le_of_succ_le hn)) _)

theorem displacement_error (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z)
    (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D) (hc : Covers g N h Z d)
    (hn : n < N) (ht : t ∈ Icc 0 h) (i : I) :
    |(Y n t).1 i - (X n t).1 i| ≤
      (position g (Y 0 0 - X 0 0) + travel g (n+1) h D d Z) / Real.sqrt (g.mass i) := by
  refine (position_component g (Y n t-X n t) i).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [travel_succ,← add_assoc]
  exact (segment_motion hh hx hy hi hc hn ht).trans
    (add_le_add_right (node_motion hh hx hy hi hc hn.le) _)

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.travel_succ
#print axioms Kasumi.Grid.Mesh.History.velocity_control
#print axioms Kasumi.Grid.Mesh.History.velocity_error
#print axioms Kasumi.Grid.Mesh.History.restoring_error
#print axioms Kasumi.Grid.Mesh.History.segment_motion
#print axioms Kasumi.Grid.Mesh.History.node_motion
#print axioms Kasumi.Grid.Mesh.History.displacement_error
