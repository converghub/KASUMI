import ExtraLowerScalePulse

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]


namespace Cup
open Large.Phase

def roof (s : ℝ) :=
  (80 + 9864*pulse (s-(58:ℕ)/100) + 3961*pulse (s-(153:ℕ)/100) +
    1254*pulse (s-(244:ℕ)/100) + 351*pulse (s-(332:ℕ)/100) +
    79*pulse (s-(407:ℕ)/100))/10000

def score (i : ℕ) := 80*80000^16 + 9864*power i 58 + 3961*power i 153 +
    1254*power i 244 + 351*power i 332 + 79*power i 407

def test (i : ℕ) :=
  decide ((i+1)*272*(6000^100*(10000*80000^16)) ≤ ((6000+i)^100*score i)*6000)

set_option maxRecDepth 12000 in
theorem all_checked : Cert.every test 480 = true := by decide +kernel

theorem base (s : ℝ) : 80/10000 ≤ roof s := by
  unfold roof
  linarith only [pulse_pos (s-(58:ℕ)/100),pulse_pos (s-(153:ℕ)/100),
    pulse_pos (s-(244:ℕ)/100),pulse_pos (s-(332:ℕ)/100),pulse_pos (s-(407:ℕ)/100)]

theorem on_interval {i : ℕ} (hi : i < 480) :
    (i+1:ℝ)*272/6000 ≤ ((6000+(i:ℝ))/6000)^100 *
      ((score i:ℝ)/(10000*80000^16)) := by
  have h : (i+1)*272*(6000^100*(10000*80000^16)) ≤ ((6000+i)^100*score i)*6000 :=
    of_decide_eq_true (Cert.test all_checked i hi)
  have ht := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at ht
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  exact ht

theorem roof_lower {s : ℝ} {i : ℕ} (lo : (i:ℝ) ≤ 100*s) (hi : 100*s ≤ i+1) :
    (score i:ℝ)/(10000*80000^16) ≤ roof s := by
  unfold score roof
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [pulse_floor lo hi 58,pulse_floor lo hi 153,pulse_floor lo hi 244,
    pulse_floor lo hi 332,pulse_floor lo hi 407]

theorem upper : exp 1 ≤ 272/100 := by
  have hu := (abs_le.mp (Real.exp_bound (by norm_num : |(1:ℝ)| ≤ 1)
    (by decide : 0<8))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  linarith only [hu]

theorem step {s : ℝ} {i : ℕ} (h : (i:ℝ) ≤ 60*s) :
    ((6000+(i:ℝ))/6000)^100 ≤ exp s := by
  have hx : (6000+(i:ℝ))/6000 ≤ s/100+1 := by linarith only [h]
  have ht := pow_le_pow_left₀ (by positivity) (hx.trans (add_one_le_exp _)) 100
  rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0)] at ht
  exact ht

theorem floor (s : ℝ) : s*exp 1 ≤ exp s * roof (3/5*s) := by
  by_cases h : s ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h (exp_pos _).le).trans
      (mul_nonneg (exp_pos _).le ((by norm_num : (0:ℝ) ≤ 80/10000).trans (base _)))
  by_cases ht : 8 ≤ s
  · have hu := pow_le_pow_left₀ (by norm_num) expHalf 16
    rw [← exp_nat_mul] at hu
    norm_num at hu
    have he : s*exp 1 ≤ (s-8+1)*exp 8*(80/10000) := by
      have hp := mul_le_mul_of_nonneg_left hu (show 0 ≤ s-8+1 by linarith only [ht])
      linarith only [hp,ht,mul_le_mul_of_nonneg_left upper (le_of_not_ge h)]
    have h₁ : (s-8+1)*exp 8 ≤ exp s :=
      (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq
        (by rw [← exp_add,sub_add_cancel])
    exact he.trans (mul_le_mul h₁ (base _) (by norm_num) (exp_pos _).le)
  let i := ⌊60*s⌋₊
  have hp : 0 ≤ s := (lt_of_not_ge h).le
  have hlo : (i:ℝ) ≤ 60*s := Nat.floor_le (by positivity)
  have hhi : 60*s ≤ (i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hi : i < 480 := by
    have hu : (i:ℝ) < 480 := by linarith only [hlo,ht]
    exact_mod_cast hu
  refine le_trans ?_ ((on_interval hi).trans
    (mul_le_mul (step hlo) (roof_lower
      (s:=3/5*s) (i:=i) (by linarith only [hlo]) (by linarith only [hhi])) (by positivity) (exp_pos _).le))
  linarith only [hhi,mul_le_mul_of_nonneg_left upper hp]

theorem tangent (x : ℝ) : max 0 (1+x) ≤ exp x * roof (3/5*(x+1)) := by
  have hr : 0 ≤ roof (3/5*(x+1)) := (by norm_num : (0:ℝ) ≤ 80/10000).trans (base _)
  refine max_le (mul_nonneg (exp_pos _).le hr) ?_
  apply le_of_mul_le_mul_right _ (exp_pos 1)
  have he := floor (x+1)
  rw [exp_add] at he
  linarith only [he]

end Cup

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Cup.tangent
