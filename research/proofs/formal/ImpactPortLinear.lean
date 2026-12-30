import ImpactPortCap

/-! Signed coefficient rows. They act on the observed increments directly. The absolute row sums control arbitrary independent errors, including adversarial choices. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

abbrev Triple := Fin 3 → ℝ

def rows (h : ℝ) (n j : ℕ) : Fin 3 → Triple :=
  let r := rho h n j
  let s := eta h n j
  ![![r,-1-r,2],![s-r,2-(s-r),-2],![1-s,s-1,0]]

def cost (r d : Triple) := ∑ k, |r k| * d k

def value (r y : Triple) := ∑ k, r k*y k

theorem by_rows (hh : 0 < h) (hn : 0 < n) (hj : 0 < j)
    (y : Triple) (i : Fin 3) :
    infer h n j y i = value (rows h n j i) y := by
  have he : damping h n j / gain h n j = 1-eta h n j := by
    rw [eta,eq_sub_iff_add_eq,←add_div,div_eq_iff (gain_pos hh hn hj).ne',one_mul]
    rw [gain_split,add_comm]
  fin_cases i
  · simp [infer,value,rows,Fin.sum_univ_three,excess,rho]
    ring
  · simp [infer,value,rows,Fin.sum_univ_three,excess,rho,eta]
    ring
  simp [infer,value,rows,Fin.sum_univ_three,excess]
  rw [←mul_div_assoc,mul_comm,mul_div_assoc,he]
  ring

theorem value_sub (r y z : Triple) : value r (y-z) = value r y - value r z := by
  simp only [value,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem box {y z d : Triple} (r : Triple) (hy : ∀ k, |y k-z k| ≤ d k) :
    |value r y-value r z| ≤ cost r d := by
  rw [←value_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _)

theorem witness {d : Triple} (hd : 0 ≤ d) (r : Triple) :
    ∃ y : Triple, (∀ i, |y i| = d i) ∧ value r y = cost r d := by
  refine ⟨fun i => if r i < 0 then -d i else d i,fun i => ?_,?_⟩
  · dsimp only
    split <;> simp [abs_of_nonneg (show 0 ≤ d i from hd i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split
  · rename_i h
    rw [abs_of_neg h]
    ring
  rename_i h
  rw [abs_of_nonneg (not_lt.mp h)]

theorem radius (hh : 0 < h) (hn : 0 < n) (hj : 0 < j)
    {y z d : Triple} (hy : ∀ k, |y k - z k| ≤ d k) (i : Fin 3) :
    |infer h n j y i - infer h n j z i| ≤ cost (rows h n j i) d := by
  rw [by_rows hh hn hj,by_rows hh hn hj]
  exact box _ hy

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.by_rows
#print axioms Kasumi.Impact.Port.value_sub
#print axioms Kasumi.Impact.Port.box
#print axioms Kasumi.Impact.Port.witness
#print axioms Kasumi.Impact.Port.radius
