import RandomLower

/-! The same numerical risk threshold under deterministic and finite
randomized information. Both models use the two unit caps. -/
noncomputable section
namespace Kasumi.Grid

variable {m k : ℕ}

theorem matched_budget (hm : 3 ≤ m) :
    Capped (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 1 k
      (shrink m ((2*m : ℕ):ℝ)) ↔ m*m + 2*m - 1 ≤ k := by
  have hp : 2*m-2 < 2*m := by omega
  have hh : 2*m*m-max (2*m-2) ((2*m-2)*(2*m-2)/4) = m*m+2*m-1 := by
    have h : (2*m-2)*(2*m-2) + 8*m = 4*(m*m) + 4 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [show 2*j.succ-2 = 2*j by omega]
      simp only [Nat.succ_eq_add_one]
      ring
    have hsq : 4*m ≤ m*m + 3 := by
      have h3 : 0 ≤ ((m:ℤ) - 3) * (m-1) := mul_nonneg (by omega) (by omega)
      have h4 : 4*(m:ℤ) ≤ (m:ℤ)*m + 3 := by linarith only [h3]
      exact_mod_cast h4
    rw [Nat.mul_assoc]
    omega
  let u := shrink m ((2*m : ℕ) : ℝ)
  have hmul : u * (m+1 : ℝ) = m*((2*m : ℕ):ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  have hn : 0 < (m:ℝ)+1 := by positivity
  have hlo : ((2*m-2 : ℕ):ℝ) ≤ u := by
    apply le_of_mul_le_mul_right _ hn
    rw [hmul,Nat.cast_sub (show 2 ≤ 2*m by omega)]
    push_cast
    linarith
  have hhi : u < ((2*m-2 : ℕ):ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ hn.le
    rw [hmul,Nat.cast_sub (show 2 ≤ 2*m by omega)]
    push_cast
    have : (3:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcast (j : ℕ) : (j:ℝ) ≤ u ↔ (j:ℝ) ≤ ((2*m-2 : ℕ):ℝ) := by
    refine ⟨fun h => ?_, fun h => h.trans hlo⟩
    have ht := h.trans_lt hhi
    rw [← Nat.cast_succ, Nat.cast_lt] at ht
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ ht)
  have hm0 : 0 < m := by omega
  rw [← hh, ← capped_budget hm0 hp,capped_square hm0,capped_square hm0]
  unfold u at hcast
  simp only [hcast]

theorem separation (hm : 3 ≤ m) (k : ℕ) :
    let D := shrink m ((2*m : ℕ):ℝ)
    IsLeast {d | RandomCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 1 d} D ∧
    (Capped (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 1 k D ↔
      m*m + 2*m - 1 ≤ k) :=
  ⟨random_one (by omega),matched_budget hm⟩

end Kasumi.Grid
#print axioms Kasumi.Grid.matched_budget
#print axioms Kasumi.Grid.separation
