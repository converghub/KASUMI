import Sampling

/-! A scalar integer certificate for a continuous-input risk bound. -/
noncomputable section
namespace Kasumi.Grid
open Band
variable {m k : ℕ}

theorem grid_sample (hm : 0 < m) (hk : k ≤ 2*m*m) (a D : ℝ)
    (h : ∀ p : ℕ, m*m ≤ p → p ≤ m*m+m →
      hyper (2*m*m) k p a ≤ ((2*m*m).choose k : ℝ) * D) :
    LinearCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) k D := by
  have hsize := slab_card (n := 2*m) (m := m) (w := 2*m) (by omega)
  have hcut : cut (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) = 2*(m:ℝ) := by
    rw [unitGrid,slab_cut zero_le_one zero_le_one hm (by omega),mul_one]
    push_cast
    rfl
  apply sample (a := a) (u := m*m+m)
  · rwa [hsize]
  · rw [hsize,mul_assoc]; omega
  · rw [hcut,hsize]; push_cast; exact le_of_eq (by ring)
  · rw [hsize]
    intro p hp hu
    rw [mul_assoc] at hp
    exact h p (by omega) hu

theorem four_risk_upper : LinearCan (unitGrid 4 4) (slab 4 4 2) 2 (20/9) := by
  apply grid_sample (m := 2) (by decide) (by decide) (16/9)
  intro p hl hu
  have hp : p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp with rfl|rfl|rfl <;> norm_num [hyper,Finset.sum_range_succ,Nat.choose,abs_of_nonneg]

theorem four_upper : LinearCan (unitGrid 4 4) (slab 4 4 2) 3 2 := by
  apply grid_sample (m := 2) (by decide) (by decide) (4/3)
  intro p hl hu
  have hp : p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp with rfl|rfl|rfl <;> norm_num [hyper,Finset.sum_range_succ,Nat.choose,abs_of_nonneg]

end Kasumi.Grid
#print axioms Kasumi.Grid.four_risk_upper
#print axioms Kasumi.Grid.four_upper
