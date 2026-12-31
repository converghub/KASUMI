import grid_history_core

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- The quadratic lemma covers null modes of the stiffness matrix. -/
theorem cauchy {A B D : ℝ} (hq : ∀ a b : ℝ, 0 ≤ a^2*A + 2*a*b*B + b^2*D) :
    B ≤ Real.sqrt A * Real.sqrt D := by
  have ha : 0 ≤ A := by simpa using hq 1 0
  have hd : 0 ≤ D := by simpa using hq 0 1
  rw [← Real.sqrt_mul ha]
  apply Real.le_sqrt_of_sq_le
  rcases ha.eq_or_lt with h|h
  · by_cases k : B = 0
    · simp [← h, k]
    have j := hq (-(D+1)) B
    rw [← h] at j
    have m : 0 < B^2 * (D+2) := by positivity
    linarith only [j,m]
  have m : 0 ≤ A * (A*D-B^2) := by linarith only [hq (-B) A]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right m h)

variable (g)

def mixed (u v : State I) :=
  (∑ i, g.mass i * u.2 i * v.2 i) + ∑ r, g.spring r * g.row u.1 r * g.row v.1 r

theorem square_form (u v : State I) (a b : ℝ) :
    g.square (a • u + b • v) =
      a^2*g.square u + 2*a*b*mixed g u v + b^2*g.square v := by
  simp only [square, mixed, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    combine_row, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have rearrange (p q r s t w : ℝ) :
      p + q + (r+s) + (t+w) = (p+r+t) + (q+s+w) := by ring
  rw [mul_add (a^2), mul_add (2*a*b), mul_add (b^2), rearrange]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem mixed_le (u v : State I) :
    mixed g u v ≤ g.energyNorm u * g.energyNorm v :=
  cauchy fun a b => by rw [← square_form]; exact g.square_nonneg _

omit [Fintype R] in
theorem row_sub (u v : Field I) (r : R) :
    g.row (u-v) r = g.row u r - g.row v r := by
  simp only [row, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype R] in
theorem row_add (u v : Field I) (r : R) :
    g.row (u+v) r = g.row u r + g.row v r := by
  simp only [row, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem rate_balance (u z : State I) :
    mixed g u (g.rate 0 u + z) = mixed g u z - g.power u.2 := by
  let s := fun r => g.spring r * g.row u.1 r + g.drag r * g.row u.2 r
  have kin : (∑ i, g.mass i * u.2 i * (g.rate 0 u + z).2 i) =
      (∑ i, g.mass i * u.2 i * z.2 i) - pairing (g.adj s) u.2 := by
    rw [pairing, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := g.positive i
    change g.mass i * u.2 i * ((0 - g.adj s i)/g.mass i + z.2 i) = _
    field_simp
    ring
  rw [mixed, kin, g.adjoint, mixed, power]
  dsimp only [s]
  simp only [Prod.fst_add, show (g.rate 0 u).1 = u.2 from rfl, row_add]
  rw [sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc (_ : ℝ) (∑ r, g.spring r * g.row u.1 r * g.row z.1 r)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype R] in
theorem row_deriv {u : ℝ → Field I} {v : Field I} {A : Set ℝ}
    (hu : HasDerivWithinAt u v A t) (r : R) :
    HasDerivWithinAt (fun s => g.row (u s) r) (g.row v r) A t := by
  have hv := hasDerivWithinAt_pi.mp hu
  exact HasDerivWithinAt.sum (A := fun i s => g.coeff r i * u s i)
    (fun i _ => (hv i).const_mul _)

theorem square_deriv {A : Set ℝ} {v : State I} (hx : HasDerivWithinAt x v A t) :
    HasDerivWithinAt (fun s => g.square (x s)) (2 * mixed g (x t) v) A t := by
  have hd : HasDerivWithinAt (fun s => (x s).1) v.1 A t :=
    by
      have k := (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hx
      exact k
  have hv : HasDerivWithinAt (fun s => (x s).2) v.2 A t :=
    by
      have k := (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hx
      exact k
  rw [mixed, mul_add, Finset.mul_sum, Finset.mul_sum]
  apply HasDerivWithinAt.add
  · refine HasDerivWithinAt.sum (A := fun i s => g.mass i * ((x s).2 i)^2)
      (fun i _ => ?_)
    exact (((hasDerivWithinAt_pi.mp hv i).pow 2).const_mul _).congr_deriv (by norm_num; ring)
  refine HasDerivWithinAt.sum (A := fun r s => g.spring r * (g.row (x s).1 r)^2)
    (fun r _ => ?_)
  exact (((row_deriv g hd r).pow 2).const_mul _).congr_deriv (by norm_num; ring)

variable {g}

theorem difference (hx : Trace g h f x) (hy : Trial g h f y z) :
    Trial g h (fun _ => 0) (y-x) z := by
  refine ⟨hy.1,fun t ht => ?_⟩
  have k := (hy.2 _ ht).sub (hx _ ht)
  apply k.congr_deriv
  rw [Pi.sub_apply, add_sub_right_comm, rate_sub]

theorem work (hy : Trial g h (fun _ => 0) y z) (ht : t ∈ Icc 0 h) :
    HasDerivWithinAt (fun s => g.square (y s))
      (2 * (mixed g (y t) (z t) - g.power (y t).2)) (Icc 0 h) t := by
  rw [← rate_balance]
  exact square_deriv _ (hy.2 _ ht)

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.cauchy
#print axioms Kasumi.Grid.Mesh.History.square_form
#print axioms Kasumi.Grid.Mesh.History.mixed_le
#print axioms Kasumi.Grid.Mesh.History.row_sub
#print axioms Kasumi.Grid.Mesh.History.row_add
#print axioms Kasumi.Grid.Mesh.History.rate_balance
#print axioms Kasumi.Grid.Mesh.History.row_deriv
#print axioms Kasumi.Grid.Mesh.History.square_deriv
#print axioms Kasumi.Grid.Mesh.History.difference
#print axioms Kasumi.Grid.Mesh.History.work
