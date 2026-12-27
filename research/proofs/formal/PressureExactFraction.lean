import PressureWorkVectors

/-! Bounded continued-fraction inversion on a closed interval. The routine always returns an admissible test point, including zero or a rational endpoint. -/
namespace Kasumi.PressureExact
def simple : ℕ → ℚ → ℚ → ℚ
  | 0,l,_ => l
  | n+1,l,r =>
    if (⌈l⌉₊ : ℚ) ≤ r then ⌈l⌉₊
    else let k : ℚ := ⌊l⌋₊
         k+1/simple n (1/(r-k)) (1/(l-k))

def recover (n : ℕ) (l r : ℚ) := if l=0 then 0 else 1/simple n (1/r) (1/l)

variable {l r : ℚ} {p d k e : ℕ}

theorem floor_step (hl : 1 ≤ l) (hr : l ≤ r) (h : ¬ (⌈l⌉₊ : ℚ) ≤ r) :
    1 ≤ ⌊l⌋₊ ∧ (⌊l⌋₊:ℚ) < l ∧ r < (⌊l⌋₊:ℚ)+1 := by
  have hf := Nat.floor_le (zero_le_one.trans hl)
  refine ⟨(Nat.one_le_floor_iff _).mpr hl,lt_of_le_of_ne hf ?_,?_⟩
  · intro he
    have hc := Nat.ceil_le.mpr he.ge
    have ht : (⌈l⌉₊ : ℚ) ≤ ⌊l⌋₊ := by exact_mod_cast hc
    exact h (ht.trans (hf.trans hr))
  have hc : ⌈l⌉₊ ≤ ⌊l⌋₊+1 := Nat.ceil_le.mpr (by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one l).le)
  exact lt_of_lt_of_le (lt_of_not_ge h) (by exact_mod_cast hc)

theorem inverse_bounds (hk : (k:ℚ)<l) (hr : r < (k:ℚ)+1)
    (he : l ≤ r) :
    1 ≤ 1/(r-k) ∧ 1/(r-k) ≤ 1/(l-k) := by
  have h₀ := sub_pos.mpr (hk.trans_le he)
  refine ⟨(le_div_iff₀ h₀).mpr (by linarith only [hr]),?_⟩
  exact one_div_le_one_div_of_le (sub_pos.mpr hk) (sub_le_sub_right he _)

theorem back_bounds {s : ℚ} (hk : (k:ℚ)<l) (he : l ≤ r)
    (h₀ : 1/(r-k) ≤ s) (h₁ : s ≤ 1/(l-k)) :
    l ≤ k+1/s ∧ k+1/s ≤ r := by
  have hp : 0 < 1/(r-k) := one_div_pos.mpr (sub_pos.mpr (hk.trans_le he))
  have hl := one_div_le_one_div_of_le (hp.trans_le h₀) h₁
  have hr := one_div_le_one_div_of_le hp h₀
  rw [one_div_one_div] at hl hr
  constructor <;> linarith only [hl,hr]

theorem simple_inside (n : ℕ) (hl : 1 ≤ l) (hr : l ≤ r) :
    l ≤ simple n l r ∧ simple n l r ≤ r := by
  induction n generalizing l r with
  | zero => exact ⟨le_rfl,hr⟩
  | succ n ih =>
    rw [simple]
    split
    · exact ⟨Nat.le_ceil _,by assumption⟩
    rename_i h
    obtain ⟨_,hk,hu⟩ := floor_step hl hr h
    obtain ⟨ha,hb⟩ := inverse_bounds hk hu hr
    exact (back_bounds hk hr) (ih ha hb).1 (ih ha hb).2

theorem recover_inside (n : ℕ) (hl : 0 ≤ l) (hr : l ≤ r) (hu : r ≤ 1) :
    l ≤ recover n l r ∧ recover n l r ≤ r := by
  rcases hl.eq_or_lt with he|hp
  · subst l
    simp [recover,hr]
  have hq := hp.trans_le hr
  have ht : 1 ≤ 1/r := (le_div_iff₀ hq).mpr (by simpa using hu)
  obtain ⟨ha,hb⟩ := simple_inside n ht (one_div_le_one_div_of_le hp hr)
  rw [recover,if_neg hp.ne']
  have h₀ := one_div_le_one_div_of_le ((one_div_pos.mpr hq).trans_le ha) hb
  have h₁ := one_div_le_one_div_of_le (one_div_pos.mpr hq) ha
  rw [one_div_one_div] at h₀ h₁
  exact ⟨h₀,h₁⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.floor_step
#print axioms Kasumi.PressureExact.inverse_bounds
#print axioms Kasumi.PressureExact.back_bounds
#print axioms Kasumi.PressureExact.simple_inside
#print axioms Kasumi.PressureExact.recover_inside
