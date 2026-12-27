import SimplexCovariance

/-! Geometry-independent constants obtained by inverting the sample
matrix once. Each inverse column is characterized by a finite identity. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {x : Pt I} {a : Index I n} {c : Index I n → ℝ}

def modeColumn (a : Index I n) : Index I n → ℝ :=
  Classical.choose (expand_poly (sampleMode_poly a))

theorem mode_column_expands (a : Index I n) : expansion (modeColumn a) = sampleMode a :=
  Classical.choose_spec (expand_poly (sampleMode_poly a))

theorem mode_column_test (hn : n ≠ 0) (a b : Index I n) :
    assembled (modeColumn a) b = if a = b then 1 else 0 := by
  rw [assembled_eq,rows,mode_column_expands,sampleMode_tri,lagrange_node hn]

theorem mode_column_unique (hn : n ≠ 0)
    (h : ∀ b, assembled c b = if a = b then 1 else 0) : c = modeColumn a := by
  apply (rows_bijective hn).1
  funext b
  rw [← assembled_eq,← assembled_eq,h,mode_column_test hn]

def gradCost (c : Index I n → ℝ) :=
  ∑ b, |c b| * (total (powers b) : ℝ)

theorem gradCost_pos (c : Index I n → ℝ) : 0 ≤ gradCost c :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem derivative_bound (hx : Inside x) (c : Index I n → ℝ) (i : I) :
    |D i (expansion c) x| ≤ gradCost c := by
  rw [gradient_eq,gradient]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (powers b i) : (0:ℝ) ≤ _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have he : ((powers b i : ℕ) : ℝ) ≤ total (powers b) := by exact_mod_cast exp_le (powers b) i
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (mon_unit hx _)).trans he

def modeCost (a : Index I n) := gradCost (modeColumn a) / 2

theorem modeCost_pos (a : Index I n) : 0 ≤ modeCost a :=
  div_nonneg (gradCost_pos _) (by norm_num)

theorem mode_bound (hx : Inside x) (a : Index I n) (i : I) :
    |bubble (sampleMode a) i x| ≤ modeCost a := by
  rw [← mode_column_expands,bubble]
  exact H_bound hx (derivative_bound hx (modeColumn a)) i

def rowSize (F : Field I) (j : I) (x : Pt I) := ∑ i, |jac F j i x|

theorem rowSize_pos (F : Field I) (j : I) (x : Pt I) : 0 ≤ rowSize F j x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem row_enclosure {F : Field I} (hF : ∀ i, Poly 2 (F i)) (hx : Inside x) {j : I} {B : ℝ}
    (h : ∀ f, rowSize F j (knot f) ≤ B) : rowSize F j x ≤ B := by
  have he (i : I) : |jac F j i x| ≤ ∑ f, bary f x * |jac F j i (knot f)| := by
    rw [jac_corner hF]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun f _ => by rw [abs_mul,abs_of_nonneg (bary_nonneg hx f)]
  apply le_trans (sum_le_sum (fun i _ => he i) (s := univ))
  rw [sum_comm]
  simp only [← mul_sum]
  have hb := sum_le_sum (s := univ) fun f _ =>
    mul_le_mul_of_nonneg_left (h f) (bary_nonneg hx f)
  rw [← sum_mul,bary_sum,one_mul] at hb
  exact hb

theorem push_bound {F : Field I} {Z : Scalar I} (hF : ∀ i, Poly 2 (F i))
    (hx : Inside x) {j : I} {B l M : ℝ} (hl : 0 < l)
    (hj : ∀ f, rowSize F j (knot f) ≤ B) (hz : l ≤ Z x)
    {v : Field I} (hM : 0 ≤ M) (hv : ∀ i, |v i x| ≤ M) :
    |push F Z v j x| ≤ B*M/l := by
  have h := row_enclosure hF hx hj
  rw [push,abs_div,abs_of_pos (hl.trans_le hz),applyMatrix]
  refine div_le_div₀ (mul_nonneg ((rowSize_pos _ _ _).trans h) hM) ?_ hl hz
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h hM)
  unfold rowSize
  rw [sum_mul]
  exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.mode_column_expands
#print axioms Kasumi.Simplex.mode_column_test
#print axioms Kasumi.Simplex.mode_column_unique
#print axioms Kasumi.Simplex.gradCost_pos
#print axioms Kasumi.Simplex.derivative_bound
#print axioms Kasumi.Simplex.modeCost_pos
#print axioms Kasumi.Simplex.mode_bound
#print axioms Kasumi.Simplex.rowSize_pos
#print axioms Kasumi.Simplex.row_enclosure
#print axioms Kasumi.Simplex.push_bound
