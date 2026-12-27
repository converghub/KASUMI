import SimplexGaussRule

/-! Rational coefficients and one isolating interval per shifted Jacobi
root for the 5-node rules. The three densities correspond to first,
second and third stages in collapsed coordinates. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def jacobi5 (k : ℕ) : Fin 5 → ℝ :=
  if k = 1 then ![-1/252,5/42,-5/6,20/9,-5/2] else
  if k = 2 then ![-1/462,5/66,-20/33,20/11,-25/11] else ![-1/792,5/99,-5/11,50/33,-25/12]

def cuts5 (i : Fin 6) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 3/25 else if i.val = 2 then 33/100 else if i.val = 3 then 57/100 else if i.val = 4 then 4/5 else 1

variable {k : ℕ}

set_option maxHeartbeats 3000000 in
theorem orthogonal5 (hk : 1 ≤ k) (hm : k ≤ 3) : Orthogonal k (jacobi5 k) := by
  intro a ha
  interval_cases k <;> interval_cases a <;>
    norm_num [jacobi5,Fin.sum_univ_succ,betaMoment,fact,Nat.factorial]

set_option maxHeartbeats 3000000 in
theorem brackets5 (hk : 1 ≤ k) (hm : k ≤ 3) : Bracket (jacobi5 k) cuts5 := by
  refine ⟨rfl,rfl,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
  · intro i; fin_cases i <;> norm_num [cuts5]
  · intro i
    interval_cases k <;> fin_cases i <;>
      norm_num [jacobi5,cuts5,monicValue,Fin.sum_univ_succ]

theorem order5_exists (hk : 1 ≤ k) (hm : k ≤ 3) :
    ∃ R : Segment (Fin 5) k 9, InteriorNodes R ∧ ∀ i, monicValue (jacobi5 k) (R.t i) = 0 :=
  gauss_exists (by decide) (orthogonal5 hk hm) (brackets5 hk hm)

def order5 (hk : 1 ≤ k) (hm : k ≤ 3) : Segment (Fin 5) k 9 :=
  (order5_exists hk hm).choose

theorem order5_interior (hk : 1 ≤ k) (hm : k ≤ 3) : InteriorNodes (order5 hk hm) :=
  (order5_exists hk hm).choose_spec.1

def uniform5 := order5 (k := 1) (by decide) (by decide)
def collapsed5 := order5 (k := 2) (by decide) (by decide)
def height5 := order5 (k := 3) (by decide) (by decide)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.orthogonal5
#print axioms Kasumi.Simplex.brackets5
#print axioms Kasumi.Simplex.order5_exists
#print axioms Kasumi.Simplex.order5_interior
