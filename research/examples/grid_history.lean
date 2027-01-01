import grid_history_geometry

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}


variable {N n : ℕ} {F : ℕ → ℝ → Field I} {X Y Z : Path I}
  {d : ℕ → ℝ} {p : State I}

variable {D : ℝ}

/-- The integral of the position defect vanishes for a reconstruction
whose velocity is the derivative of the displacement. -/
theorem drift_zero (g : Mesh I R) (hh : 0 ≤ h)
    (hk : ∀ t ∈ Icc 0 h, (z t).1 = 0) : drift g h z = 0 := by
  unfold drift
  have h0 : EqOn (fun t => position g (z t)) (fun _ => (0 : ℝ)) (uIcc 0 h) := by
    rw [uIcc_of_le hh]
    intro t ht
    simp only [position,hk t ht]
    simp [energyNorm,square,row]
  rw [intervalIntegral.integral_congr h0]
  simp

theorem travel_bound (hh : 0 ≤ h) (hc : Covers g N h Z d)
    (hk : ∀ i < N, ∀ t ∈ Icc 0 h, (Z i t).1 = 0) (hn : n ≤ N) :
    travel g n h D d Z ≤ n * h * budget n D d := by
  have cc : Covers g n h Z d := fun i hi => hc i (hi.trans_le hn)
  calc
    _ ≤ ∑ _ ∈ Finset.range n, h * budget n D d := by
      refine Finset.sum_le_sum fun i hi => ?_
      have u := Finset.mem_range.mp hi
      rw [drift_zero g hh (hk i (u.trans_le hn)), add_zero]
      exact mul_le_mul_of_nonneg_left (budget_mono hh cc u) hh
    _ = _ := by simp [mul_assoc]

/-- The unfinished step pays only the integral already accrued at time t.
Prior dissipation stays in the same square as current state and loss. -/
theorem running_loss (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z) (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D)
    (hc : Covers g N h Z d) (hn : n < N) (ht : t ∈ Icc 0 h) :
    g.square (Y n t - X n t) + 2*(accumulated g n h (Y-X) + loss g t (Y n-X n)) ≤
      (budget n D d + spend g t (Z n))^2 := by
  have c := accumulated_nonneg g n hh (Y-X)
  have s := shared_bound (hx.trace n hn) (hy.trial n hn) (mul_nonneg zero_le_two c) ht
  rw [add_comm (2*_) (g.square (Y n 0 - X n 0))] at s
  have u := s.trans (add_le_add (prefix_bound hh hx hy hi hc hn.le) (le_refl _))
  have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  have v := add_nonneg (add_nonneg (mul_nonneg zero_le_two c) (g.square_nonneg (Y n t - X n t)))
    (mul_nonneg zero_le_two (loss_nonneg g ht.1 (Y n-X n)))
  rw [Real.sq_sqrt v] at k
  linarith only [k]

def running (g : Mesh I R) (n : ℕ) (h t : ℝ) (k : Fin 4) (X : Path I) :=
  amount g n h k X + dose g t k (X n)

theorem running_joint (hh : 0 ≤ h) (hx : March g N h F X)
    (hy : Reconstruction g N h F Y Z) (hi : g.energyNorm (Y 0 0 - X 0 0) ≤ D)
    (hc : Covers g N h Z d) (hn : n < N) (ht : t ∈ Icc 0 h) :
    g.square (Y n t - X n t) +
      2*(∑ k, (Real.sqrt (running g n h t k Y) - Real.sqrt (running g n h t k X))^2) ≤
      (budget n D d + spend g t (Z n))^2 := by
  have cy (i : ℕ) (u : i < n) := trial_continuous (hy.trial i (u.trans hn))
  have cx (i : ℕ) (u : i < n) := trace_continuous (hx.trace i (u.trans hn))
  have cp : ∀ i < n, ContinuousOn ((Y-X) i) (Icc 0 h) :=
    fun i u => (cy i u).sub (cx i u)
  have sx := (trace_continuous (hx.trace n hn)).mono (Icc_subset_Icc_right ht.2)
  have sy := (trial_continuous (hy.trial n hn)).mono (Icc_subset_Icc_right ht.2)
  refine le_trans ?_ (running_loss hh hx hy hi hc hn ht)
  have sc : ContinuousOn (Y n-X n) (Icc 0 t) := sy.sub sx
  rw [← sum_amount g hh cp, ← total_loss g ht.1 sc, ← Finset.sum_add_distrib]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine Finset.sum_le_sum fun k _ => ?_
  have q : Triple (amount g n h k Y) (amount g n h k X) (amount g n h k (Y-X)) :=
    sum_triple fun i u => dose_triple g hh (cx i u) (cy i u) k
  have b := triple_add q (dose_triple g ht.1 sx sy k)
  have a := pow_le_pow_left₀ (abs_nonneg _) (root_distance b) 2
  rw [sq_abs,Real.sq_sqrt b.third] at a
  exact a

/-- Simultaneous guarantees for the single exact history determined by
the load and initial state. All sums include the first n steps, so
prefix zero and the final node are part of the statement. -/
structure Certificate (g : Mesh I R) (N : ℕ) (h : ℝ) (F : ℕ → ℝ → Field I)
    (p : State I) (Y Z X : Path I) (D : ℝ) (d : ℕ → ℝ) : Prop where
  initial : X 0 0 = p
  path : March g N h F X
  nodes : ∀ U : Path I, U 0 0 = p → March g N h F U → ∀ n ≤ N, U n 0 = X n 0
  unique : ∀ U : Path I, U 0 0 = p → March g N h F U →
    ∀ n < N, EqOn (U n) (X n) (Icc 0 h)
  balance : ∀ n ≤ N, g.square (X n 0)/2 + (∑ k, amount g n h k X) =
    g.square p/2 + supplied n h F X
  state : ∀ n ≤ N, g.square (Y n 0 - X n 0) + 2*accumulated g n h (Y-X) ≤ (budget n D d)^2
  joint : ∀ n ≤ N, g.square (Y n 0 - X n 0) +
    2 * (∑ k, (Real.sqrt (amount g n h k Y) - Real.sqrt (amount g n h k X))^2) ≤
    (budget n D d)^2
  history : ∀ n < N, ∀ t ∈ Icc 0 h,
    g.square (Y n t - X n t) + 2*(accumulated g n h (Y-X) + loss g t (Y n-X n)) ≤
      (budget n D d + spend g t (Z n))^2
  progress : ∀ n < N, ∀ t ∈ Icc 0 h, g.square (Y n t - X n t) +
    2*(∑ k, (Real.sqrt (running g n h t k Y) - Real.sqrt (running g n h t k X))^2) ≤
    (budget n D d + spend g t (Z n))^2
  mechanical : ∀ n < N, ∀ t ∈ Icc 0 h, g.energyNorm (Y n t - X n t) ≤ budget (n+1) D d
  velocity : ∀ n < N, ∀ t ∈ Icc 0 h, ∀ i,
    |(Y n t).2 i - (X n t).2 i| ≤ budget (n+1) D d / Real.sqrt (g.mass i)
  displacement : ∀ n < N, ∀ t ∈ Icc 0 h, ∀ i,
    |(Y n t).1 i - (X n t).1 i| ≤
      (position g (Y 0 0 - p) + travel g (n+1) h D d Z) / Real.sqrt (g.mass i)
  restoring : ∀ n < N, ∀ t ∈ Icc 0 h, ∀ r,
    |g.spring r * (g.row (Y n t).1 r - g.row (X n t).1 r)| ≤
      Real.sqrt (g.spring r) * budget (n+1) D d
  roots : ∀ n ≤ N, ∀ k, |Real.sqrt (amount g n h k Y) - Real.sqrt (amount g n h k X)| ≤
    budget n D d / Real.sqrt 2
  total : ∀ n ≤ N, |Real.sqrt (accumulated g n h Y) - Real.sqrt (accumulated g n h X)| ≤
    budget n D d / Real.sqrt 2
  intervals : ∀ n ≤ N, ∀ k,
    (max 0 (Real.sqrt (amount g n h k Y) - budget n D d / Real.sqrt 2))^2 ≤ amount g n h k X ∧
    amount g n h k X ≤ (Real.sqrt (amount g n h k Y) + budget n D d / Real.sqrt 2)^2

theorem certify (g : Mesh I R) (hh : 0 ≤ h)
    (hf : ∀ n < N, ContinuousOn (F n) (Icc 0 h)) (p : State I)
    (hy : Reconstruction g N h F Y Z) (hi : g.energyNorm (Y 0 0 - p) ≤ D)
    (hc : Covers g N h Z d) : ∃ X, Certificate g N h F p Y Z X D d := by
  obtain ⟨X,ip,hx⟩ := exists_march g hh hf p
  rw [← ip] at hi ⊢
  refine ⟨X, {
    initial := rfl
    path := hx
    nodes := fun _ iu hu _ hn => unique_nodes hh hu hx iu hn
    unique := fun _ iu hu _ hn => unique_paths hh hu hx iu hn
    balance := ?_
    state := fun _ hn => prefix_square hh hx hy hi hc hn
    joint := fun _ hn => joint_error hh hx hy hi hc hn
    history := fun _ hn _ ht => running_loss hh hx hy hi hc hn ht
    progress := fun _ hn _ ht => running_joint hh hx hy hi hc hn ht
    mechanical := fun _ hn _ ht => point_error hh hx hy hi hc hn ht
    velocity := fun _ hn _ ht => velocity_error hh hx hy hi hc hn ht
    displacement := fun _ hn _ ht => displacement_error hh hx hy hi hc hn ht
    restoring := fun _ hn _ ht => restoring_error hh hx hy hi hc hn ht
    roots := fun _ hn => total_heat_error hh hx hy hi hc hn
    total := fun _ hn => all_channels_error hh hx hy hi hc hn
    intervals := fun n hn k => amount_bounds (amount_nonneg g n hh k X)
      (total_heat_error hh hx hy hi hc hn k) }⟩
  intro n hn
  exact sum_balance hh (fun i hi => hf i (hi.trans_le hn))
    ⟨fun i u => hx.trace i (u.trans_le hn),fun i u => hx.link i (u.trans_le hn)⟩

theorem same_initial (g : Mesh I R) (hh : 0 ≤ h)
    (hf : ∀ n < N, ContinuousOn (F n) (Icc 0 h))
    (hy : Reconstruction g N h F Y Z) (hc : Covers g N h Z d) :
    ∃ X, Certificate g N h F (Y 0 0) Y Z X 0 d :=
  certify g hh hf _ hy (by simp [energyNorm,square,row]) hc

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.drift_zero
#print axioms Kasumi.Grid.Mesh.History.travel_bound
#print axioms Kasumi.Grid.Mesh.History.running_loss
#print axioms Kasumi.Grid.Mesh.History.running_joint
#print axioms Kasumi.Grid.Mesh.History.certify
#print axioms Kasumi.Grid.Mesh.History.same_initial
