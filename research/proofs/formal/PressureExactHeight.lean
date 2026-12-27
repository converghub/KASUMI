import PressureExactFraction

/-! At sufficient recursion depth the returned fraction is no larger in either numerator or denominator than any prescribed positive reference in the interval. The argument needs no continued-fraction library. -/
noncomputable section
namespace Kasumi.PressureExact
variable {l r : ℚ} {p d k e n : ℕ}

theorem euclid_step (hd : 0 < d) (hk : (k:ℚ)<l) (hr : r < (k:ℚ)+1)
    (h₀ : l ≤ (p:ℚ)/d) (h₁ : (p:ℚ)/d ≤ r) :
    ∃ e : ℕ, p=k*d+e ∧ 0<e ∧ e<d ∧ 1/(r-k) ≤ (d:ℚ)/e ∧ (d:ℚ)/e ≤ 1/(l-k) := by
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  have ha : k*d<p := by exact_mod_cast (lt_div_iff₀ hd').mp (hk.trans_le h₀)
  have hb : p<(k+1)*d := by exact_mod_cast (div_lt_iff₀ hd').mp (h₁.trans_lt hr)
  rw [add_mul,one_mul] at hb
  let e := p-k*d
  have he : p=k*d+e := by unfold e; omega
  have hid : 1/((p:ℚ)/d-k)=(d:ℚ)/e := by
    have hd₀ := hd'.ne'
    rw [he,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ hd₀,add_sub_cancel_left,
      one_div,inv_div]
  refine ⟨e,he,by unfold e;omega,by unfold e;omega,?_⟩
  rw [←hid]
  exact ⟨one_div_le_one_div_of_le (sub_pos.mpr (hk.trans_le h₀)) (sub_le_sub_right h₁ _),
    one_div_le_one_div_of_le (sub_pos.mpr hk) (sub_le_sub_right h₀ _)⟩

theorem height_drop (hk : 1 ≤ k) (hp : p=k*d+e) (he : e<d)
    (hh : (p+d)^2 < 2^(n+1)) : (d+e)^2 < 2^n := by
  have h₀ : d+e ≤ p := by
    rw [hp]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right d hk) _
  have h₁ : 2*(d+e)^2 ≤ (d+e+d)^2 := by
    nlinarith only [Nat.pow_le_pow_left he.le 2]
  have h₂ := h₁.trans (Nat.pow_le_pow_left (Nat.add_le_add_right h₀ d) 2)
  rw [pow_succ (2:ℕ) n] at hh
  omega

theorem height_bound (n : ℕ) (hl : 1 ≤ l) (hd : 0 < d)
    (h₀ : l ≤ (p:ℚ)/d) (h₁ : (p:ℚ)/d ≤ r) (hh : (p+d)^2 < 2^n) :
    ∃ a b : ℕ, a ≤ p ∧ b ≤ d ∧ 0 < a ∧ 0 < b ∧ simple n l r=(a:ℚ)/b := by
  induction n generalizing l r p d with
  | zero =>
    have h : 0 < (p+d)^2 := by positivity
    rw [pow_zero] at hh
    omega
  | succ n ih =>
    rw [simple]
    split
    · have hd' : (1:ℚ) ≤ d := by exact_mod_cast hd
      have hp : ⌈l⌉₊ ≤ p :=
        Nat.ceil_le.mpr (h₀.trans (div_le_self (by positivity) hd'))
      exact ⟨_,1,hp,hd,Nat.ceil_pos.mpr (zero_lt_one.trans_le hl),one_pos,by simp⟩
    rename_i hn
    obtain ⟨hk,hk',hr⟩ := floor_step hl (h₀.trans h₁) hn
    obtain ⟨e,hp,hepos,he,hu,hv⟩ := euclid_step hd hk' hr h₀ h₁
    have ht := (inverse_bounds hk' hr (h₀.trans h₁)).1
    obtain ⟨a,b,ha,hb,ha',hb',hf⟩ := ih ht hepos hu hv (height_drop hk hp he hh)
    refine ⟨⌊l⌋₊*a+b,a,?_,ha,by positivity,ha',?_⟩
    · rw [hp]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb
    · dsimp only
      rw [hf,one_div,inv_div,Nat.cast_add,Nat.cast_mul,add_div,
        mul_div_cancel_right₀ _ (by positivity : (a:ℚ)≠0)]

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.euclid_step
#print axioms Kasumi.PressureExact.height_drop
#print axioms Kasumi.PressureExact.height_bound
