import grid_history_integral

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- Quadratic positivity is closed under summation and time integration.
It yields a bound for the heat of each channel without dividing by it. -/
structure Triple (A B D : ℝ) : Prop where
  first : 0 ≤ A
  second : 0 ≤ B
  third : 0 ≤ D
  square : ∀ a b : ℝ, 0 ≤ a^2*A + a*b*(A+B-D) + b^2*B

theorem triple_zero : Triple 0 0 0 :=
  ⟨le_rfl,le_rfl,le_rfl,by simp⟩

theorem triple_add {u v w U V W : ℝ} (h : Triple u v w) (i : Triple U V W) :
    Triple (u+U) (v+V) (w+W) := by
  refine ⟨add_nonneg h.first i.first,add_nonneg h.second i.second,
    add_nonneg h.third i.third,?_⟩
  intro a b
  linarith only [h.square a b,i.square a b]

theorem root_distance {A B D : ℝ} (p : Triple A B D) :
    |Real.sqrt A - Real.sqrt B| ≤ Real.sqrt D := by
  have k : (A+B-D)/2 ≤ Real.sqrt A * Real.sqrt B := by
    apply cauchy
    intro a b
    linarith only [p.square a b]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, sub_sq,Real.sq_sqrt p.first,Real.sq_sqrt p.second]
  linarith only [k]

theorem integral_triple {u v w : ℝ → ℝ} (hh : 0 ≤ h)
    (hu : IntervalIntegrable u volume 0 h) (hv : IntervalIntegrable v volume 0 h)
    (hw : IntervalIntegrable w volume 0 h) (p : ∀ s ∈ Icc 0 h, Triple (u s) (v s) (w s)) :
    Triple (∫ s in (0:ℝ)..h, u s) (∫ s in (0:ℝ)..h, v s) (∫ s in (0:ℝ)..h, w s) := by
  refine ⟨intervalIntegral.integral_nonneg hh fun s hs => (p _ hs).first,
          intervalIntegral.integral_nonneg hh fun s hs => (p _ hs).second,
          intervalIntegral.integral_nonneg hh fun s hs => (p _ hs).third,?_⟩
  intro a b
  rw [← intervalIntegral.integral_add hu hv,
    ← intervalIntegral.integral_sub (hu.add hv) hw,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hu.const_mul _) (((hu.add hv).sub hw).const_mul _),
    ← intervalIntegral.integral_add
      ((hu.const_mul _).add (((hu.add hv).sub hw).const_mul _)) (hv.const_mul _)]
  exact intervalIntegral.integral_nonneg hh fun s hs => (p _ hs).square a b

variable (g)

theorem heat_triple (k : Fin 4) (u v : Field I) :
    Triple (g.heat k u) (g.heat k v) (g.heat k (u-v)) := by
  refine ⟨g.heat_nonneg _ _,g.heat_nonneg _ _,g.heat_nonneg _ _,?_⟩
  intro a b
  have m := g.heat_nonneg k (a • u + b • v)
  refine m.trans_eq ?_
  simp only [heat, combine_row, row_sub, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · ring
  ring

theorem dose_triple (hh : 0 ≤ h) (hx : ContinuousOn x (Icc 0 h))
    (hy : ContinuousOn y (Icc 0 h)) (k : Fin 4) :
    Triple (dose g h k y) (dose g h k x) (dose g h k (y-x)) :=
  integral_triple hh (heat_integrable g hh hy k) (heat_integrable g hh hx k)
    (heat_integrable g hh (hy.sub hx) k) (fun t _ => heat_triple g k (y t).2 (x t).2)

theorem sum_triple {N : ℕ} {u v w : ℕ → ℝ}
    (hj : ∀ n < N, Triple (u n) (v n) (w n)) :
    Triple (∑ n ∈ Finset.range N, u n) (∑ n ∈ Finset.range N, v n)
      (∑ n ∈ Finset.range N, w n) := by
  induction N with
  | zero => simpa using triple_zero
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    exact triple_add (ih fun i h => hj i (Nat.lt_succ_of_lt h)) (hj n (Nat.lt_succ_self n))

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.triple_zero
#print axioms Kasumi.Grid.Mesh.History.triple_add
#print axioms Kasumi.Grid.Mesh.History.root_distance
#print axioms Kasumi.Grid.Mesh.History.integral_triple
#print axioms Kasumi.Grid.Mesh.History.heat_triple
#print axioms Kasumi.Grid.Mesh.History.dose_triple
#print axioms Kasumi.Grid.Mesh.History.sum_triple
