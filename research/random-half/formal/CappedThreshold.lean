import Section

/-! Exact square thresholds with both unit face and unit cell caps.
An unread cell inside the difference set costs one unit. For a target
p less than the slab capacity one can either leave p cells unread, or
save the area of an optimal corner at perimeter p. -/
noncomputable section
namespace Kasumi.Grid

variable {m k p : ℕ} {D : ℝ}

theorem capped_square (hm : 0 < m) :
    Capped (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 1 k D ↔
    ((2*m : ℕ) : ℝ) ≤ D ∨
    ∃ a b : ℕ, a < 2*m ∧ b ≤ m ∧ ((a+b+(2*m*m-a*b-k) : ℕ) : ℝ) ≤ D := by
  unfold unitGrid
  rw [capped_section_iff hm le_rfl zero_le_one zero_le_one le_rfl zero_le_one]
  simp only [toll, mul_zero, mul_one, zero_add, Nat.cast_add]

/-- Any mixture of perimeter and unread-cell costs is dominated by
one of the two pure choices. -/
private theorem area_or_cells (a b : ℕ) (h : a+b ≤ p) :
    a*b + (p-a-b) ≤ max p (p*p/4) := by
  by_cases hb : b = 0
  · simp only [hb, mul_zero, zero_add, Nat.sub_zero]
    exact (Nat.sub_le _ _).trans (le_max_left _ _)
  have h1 : p-a-b ≤ (p-a-b)*b := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 4*((p-b)*b) ≤ p*p := by
    have hz : 4*(((p-b : ℕ):ℤ)*b) ≤ (((p-b : ℕ):ℤ)+b)*(((p-b : ℕ):ℤ)+b) := by
      linarith only [sq_nonneg (((p-b : ℕ):ℤ)-b)]
    have hq : 4*((p-b)*b) ≤ (p-b+b)*(p-b+b) := by exact_mod_cast hz
    rwa [Nat.sub_add_cancel (by omega : b ≤ p)] at hq
  have h3 := Nat.add_le_add_left h1 (a*b)
  rw [← Nat.add_mul, show a+(p-a-b) = p-b by omega] at h3
  omega

/-- Sharp integer query complexity. The smaller tolerance branch
reflects the extra unit bound on each residual. -/
theorem capped_budget (hm : 0 < m) (hp : p < 2*m) :
    Capped (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 1 k (p:ℝ) ↔
      2*m*m - max p (p*p/4) ≤ k := by
  constructor
  · intro hh
    rcases (capped_square hm).mp hh with hn|⟨a,b,_,_,h⟩
    · rw [Nat.cast_le] at hn
      omega
    · rw [Nat.cast_le] at h
      have hs := area_or_cells a b (by omega : a+b ≤ p)
      omega
  · intro hk
    rcases le_total (p*p/4) p with h|h
    · rw [max_eq_left h] at hk
      apply (capped_square hm).mpr
      refine Or.inr ⟨0,0,by omega,by omega,?_⟩
      rw [Nat.cast_le]
      simp only [Nat.zero_mul]
      omega
    · rw [max_eq_right h] at hk
      obtain ⟨alg,ha,hs⟩ := (tolerance_budget hm le_rfl le_rfl hp).mpr hk
      exact ⟨alg,ha,fun f z hz _ => hs f z hz⟩

/-- Arbitrary real error guarantees below the baseline round down to
the largest integer below the baseline. -/
theorem capped_first (hm : 3 ≤ m) :
    (∃ D : ℝ, D < ((2*m : ℕ) : ℝ) ∧
        Capped (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 1 k D) ↔
      m*m + m ≤ k := by
  have hm0 : 0 < m := by omega
  have hp : 2*m-1 < 2*m := by omega
  have he : 2*m*m - max (2*m-1) ((2*m-1)*(2*m-1)/4) = m*m + m := by
    have h : (2*m-1)*(2*m-1) + 4*m = 4*(m*m) + 1 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
      rw [show 2*j.succ-1 = 2*j+1 by omega]
      simp only [Nat.succ_eq_add_one]
      ring
    have hsq := Nat.mul_le_mul_right m hm
    rw [Nat.mul_assoc]
    omega
  rw [← he, ← capped_budget hm0 hp, capped_square hm0]
  constructor
  · rintro ⟨D,hD,h⟩
    rcases (capped_square hm0).mp h with hn|⟨a,b,ha,hb,hr⟩
    · exact (not_le.mpr hD hn).elim
    · have hlt := hr.trans_lt hD
      rw [Nat.cast_lt] at hlt
      exact Or.inr ⟨a,b,ha,hb,Nat.cast_le.mpr (by omega)⟩
  · intro h
    exact ⟨_,Nat.cast_lt.mpr hp,(capped_square hm0).mpr h⟩

theorem capped_half (hm : 4 ≤ m) :
    Capped (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 1 k (m:ℝ) ↔
      2*m*m - m*m/4 ≤ k := by
  have h := Nat.mul_le_mul_right m hm
  rw [capped_budget (by omega) (by omega), max_eq_right (by omega : m ≤ m*m/4)]

end Kasumi.Grid
#print axioms Kasumi.Grid.capped_budget
#print axioms Kasumi.Grid.capped_first
#print axioms Kasumi.Grid.capped_half
