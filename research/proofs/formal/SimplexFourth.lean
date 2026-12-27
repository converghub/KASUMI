import SimplexGaussRule

/-! Rational coefficients and one isolating interval per shifted Jacobi
root for the 4-node rules. The three densities correspond to first,
second and third stages in collapsed coordinates. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def jacobi4 (k : ℕ) : Fin 4 → ℝ :=
  if k = 1 then ![1/70,-2/7,9/7,-2] else
  if k = 2 then ![1/126,-4/21,1,-16/9] else ![1/210,-2/15,4/5,-8/5]

def cuts4 (i : Fin 5) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 3/20 else if i.val = 2 then 9/20 else if i.val = 3 then 3/4 else 1

variable {k : ℕ}

set_option maxHeartbeats 3000000 in
theorem orthogonal4 (hk : 1 ≤ k) (hm : k ≤ 3) : Orthogonal k (jacobi4 k) := by
  intro a ha
  interval_cases k <;> interval_cases a <;>
    norm_num [jacobi4,Fin.sum_univ_succ,betaMoment,fact,Nat.factorial]

set_option maxHeartbeats 3000000 in
theorem brackets4 (hk : 1 ≤ k) (hm : k ≤ 3) : Bracket (jacobi4 k) cuts4 := by
  refine ⟨rfl,rfl,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
  · intro i; fin_cases i <;> norm_num [cuts4]
  · intro i
    interval_cases k <;> fin_cases i <;>
      norm_num [jacobi4,cuts4,monicValue,Fin.sum_univ_succ]

theorem order4_exists (hk : 1 ≤ k) (hm : k ≤ 3) :
    ∃ R : Segment (Fin 4) k 7, InteriorNodes R ∧ ∀ i, monicValue (jacobi4 k) (R.t i) = 0 :=
  gauss_exists (by decide) (orthogonal4 hk hm) (brackets4 hk hm)

def order4 (hk : 1 ≤ k) (hm : k ≤ 3) : Segment (Fin 4) k 7 :=
  (order4_exists hk hm).choose

theorem order4_interior (hk : 1 ≤ k) (hm : k ≤ 3) : InteriorNodes (order4 hk hm) :=
  (order4_exists hk hm).choose_spec.1

def uniform4 := order4 (k := 1) (by decide) (by decide)
def collapsed4 := order4 (k := 2) (by decide) (by decide)
def height4 := order4 (k := 3) (by decide) (by decide)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.orthogonal4
#print axioms Kasumi.Simplex.brackets4
#print axioms Kasumi.Simplex.order4_exists
#print axioms Kasumi.Simplex.order4_interior
