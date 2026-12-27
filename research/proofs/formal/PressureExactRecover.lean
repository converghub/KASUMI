import PressureExactHeight

/-! Exact rational recovery at dyadic depth n as soon as 2^n exceeds the square of numerator plus denominator. No denominator is supplied to the routine. -/
noncomputable section
namespace Kasumi.PressureExact
variable {l r : ℚ} {p d a b n : ℕ}

theorem order_from_width (hd : 0 < d) (hb : 0 < b)
    (h₀ : l ≤ (a:ℚ)/b) (h₁ : (p:ℚ)/d ≤ r) (h : (r-l)*(b*d:ℚ)<1) :
    (p:ℚ)/d ≤ (a:ℚ)/b := by
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  rw [div_le_div_iff₀ hd' hb']
  by_contra! ht
  have hh : a*d+1 ≤ p*b := Nat.succ_le_of_lt (by exact_mod_cast ht)
  have hh' : (a:ℚ)*d+1 ≤ (p:ℚ)*b := by exact_mod_cast hh
  have ha := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb').mp h₀) hd'.le
  have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd').mp h₁) hb'.le
  linarith only [hh',ha,hp,h]

theorem collapse (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    (h₀ : l ≤ (p:ℚ)/d) (h₁ : (p:ℚ)/d ≤ r) (ha : l ≤ (a:ℚ)/b)
    (hc : (a:ℚ)/b ≤ r) (hw : (r-l)*(d:ℚ)^2<1) :
    (a:ℚ)/b = (p:ℚ)/d := by
  have ht : (b:ℚ) ≤ d := by exact_mod_cast hbd
  have hn : 0 ≤ r-l := sub_nonneg.mpr (h₀.trans h₁)
  have hh : (r-l)*(b*d:ℚ)<1 := by
    rw [sq] at hw
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht (by positivity)) hn) hw
  exact le_antisymm (order_from_width hb hd h₀ hc (by rw [mul_comm (d:ℚ)]; exact hh))
    (order_from_width hd hb ha h₁ hh)

theorem recover_height (hl : 0 ≤ l) (hr : r ≤ 1) (hd : 0 < d)
    (h₀ : l ≤ (p:ℚ)/d) (h₁ : (p:ℚ)/d ≤ r) (hh : (p+d)^2 < 2^n) :
    ∃ a b : ℕ, b ≤ d ∧ 0 < b ∧ recover n l r=(a:ℚ)/b := by
  rcases hl.eq_or_lt with he|hp
  · subst l
    exact ⟨0,1,hd,one_pos,by simp [recover]⟩
  have hu : 0 < (p:ℚ)/d := hp.trans_le h₀
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  have hp' : 0 < p := by
    have ht := (lt_div_iff₀ hd').mp hu
    rw [zero_mul] at ht
    exact_mod_cast ht
  have hl' : 1 ≤ 1/r := (le_div_iff₀ (hu.trans_le h₁)).mpr (by simpa using hr)
  have ha := one_div_le_one_div_of_le hu h₁
  have hb := one_div_le_one_div_of_le hp h₀
  rw [one_div ((p:ℚ)/d),inv_div] at ha hb
  obtain ⟨a,b,had,_,hn,_,hs⟩ := height_bound n hl' hp' ha hb (by rw [add_comm]; exact hh)
  exact ⟨b,a,had,hn,by rw [recover,if_neg hp.ne',hs,one_div,inv_div]⟩

theorem recover_exact (hl : 0 ≤ l) (hr : r ≤ 1) (hd : 0 < d)
    (h₀ : l ≤ (p:ℚ)/d) (h₁ : (p:ℚ)/d ≤ r) (hh : (p+d)^2 < 2^n)
    (hw : r-l ≤ 1/(2:ℚ)^n) : recover n l r=(p:ℚ)/d := by
  have hw' : (r-l)*(d:ℚ)^2 < 1 := by
    have hs : (d:ℚ)^2 < 2^n := by
      exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_add_left d p) 2) hh
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
    rw [one_div,inv_mul_lt_iff₀ (by positivity),mul_one]
    exact hs
  obtain ⟨a,b,hbd,hb,he⟩ := recover_height hl hr hd h₀ h₁ hh
  obtain ⟨ha,hc⟩ := recover_inside n hl (h₀.trans h₁) hr
  rw [he] at ha hc ⊢
  exact collapse hd hb hbd h₀ h₁ ha hc hw'

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.order_from_width
#print axioms Kasumi.PressureExact.collapse
#print axioms Kasumi.PressureExact.recover_height
#print axioms Kasumi.PressureExact.recover_exact
