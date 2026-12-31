import ImpactLensExactFee

/-! Closed component intervals for unequal deterministic error bars. Every endpoint is attained on the unconstrained input box. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable (M : Modes ℝ) {p ε : ℝ}

def radius (p : ℝ) (d : Channels) (i : Fin 5) :=
  (∑ j, |decodeRows M p i j| * d j)/p

def signs (p : ℝ) (d : Channels) (i j : Fin 5) :=
  if 0 ≤ decodeRows M p i j then d j else -d j

def amplification (p : ℝ) := max (p+2) (peak M)/p

theorem solution_sub (p : ℝ) (y w : Channels) :
    solution M p (y-w) = solution M p y - solution M p w := by
  ext i
  simp only [solution,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem solution_add (p : ℝ) (y w : Channels) :
    solution M p (y+w) = solution M p y + solution M p w := by
  ext i
  simp only [solution,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]

theorem saturated {d : Channels} (hd : 0 ≤ d) (p : ℝ) (i j : Fin 5) :
    |signs M p d i j| = d j := by
  unfold signs
  split <;> simp [abs_of_nonneg (hd j)]

theorem radius_exact (d : Channels) (p : ℝ) (i : Fin 5) :
    solution M p (signs M p d i) i = radius M p d i := by
  have he (j) : decodeRows M p i j * signs M p d i j = |decodeRows M p i j| * d j := by
    unfold signs
    split
    · next h => rw [abs_of_nonneg h]
    next h => rw [abs_of_neg (lt_of_not_ge h),neg_mul,mul_neg]
  simp only [solution,radius,he]

theorem radius_bound (hp : 0 < p) {d y w : Channels} (hy : ∀ j, |y j-w j| ≤ d j)
    (i : Fin 5) : |solution M p y i - solution M p w i| ≤ radius M p d i := by
  rw [solution,solution,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)

theorem flat (p ε : ℝ) (i : Fin 5) :
    radius M p (fun _ => ε) i = massCost M p i/p*ε := by
  rw [radius,massCost,←Finset.sum_mul,div_mul_eq_mul_div]

theorem error (m : Shape) (hp : 0 < p) (hm : determinant (modes m) ≠ 0)
    (x y : Channels) (hy : ∀ j, |y j - simulate (modes m) p x j| ≤ ε) (i : Fin 5) :
    |solution (modes m) p y i - x i| ≤ amplification (modes m) p*ε := by
  have hε := (abs_nonneg _).trans (hy 0)
  have h := radius_bound (modes m) hp (d:=fun _ => ε) hy i
  rw [invert hp.ne' hm,flat] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ((all_cost _ hp _).mpr le_rfl i) hp.le) hε)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.solution_sub
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.solution_add
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.saturated
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.radius_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.radius_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.flat
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.error
