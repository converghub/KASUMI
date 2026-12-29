import FreeNetwork

/-! Exact minimax radii for short schedules, at every positive time
scale. The two closed endpoints are justified by continuity. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset

variable {J : Type*} [Fintype J] {d e h r : ℝ}

theorem powers (n : ℕ) (d l : ℝ) :
    response l (n*d) = 1 - Real.exp (-2*l*d)^n := by
  rw [response,← Real.exp_nat_mul]
  congr 2
  ring

/-- An exact polynomial condition, including the limiting fast mode. -/
theorem polynomial (hd : 0 < d) (u : J → ℕ) (n : ℕ) (ε : J → ℝ) (r : ℝ) :
    Uniform (fun j => u j * d) ε (n*d) r ↔
      ∃ (a : ℝ) (b : J → ℝ), ∀ x ∈ Set.Icc (0:ℝ) 1,
        |1-x^n - (a + ∑ j, b j * (1-x^(u j)))| + (∑ j, |b j| * ε j) ≤ r := by
  constructor
  · rintro ⟨a,b,h⟩
    let S := {x : ℝ | |1-x^n - (a + ∑ j, b j * (1-x^(u j)))| + (∑ j, |b j| * ε j) ≤ r}
    have hc : IsClosed S := isClosed_le (by fun_prop) continuous_const
    have hs : Set.Ioc (0:ℝ) 1 ⊆ S := by
      intro x hx
      let l := -Real.log x / (2*d)
      have hl : 0 ≤ l := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))
        (by positivity)
      have he : Real.exp (-2*l*d) = x := by
        rw [show -2*l*d = Real.log x by unfold l; field_simp; ring,Real.exp_log hx.1]
      simpa only [powers,he] using h l hl
    have he := closure_minimal hs hc
    rw [closure_Ioc zero_ne_one] at he
    exact ⟨a,b,fun _ hx => he hx⟩
  rintro ⟨a,b,h⟩
  refine ⟨a,b,fun l hl => ?_⟩
  have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) hl) hd.le)
  simpa only [powers] using h _ ⟨(Real.exp_pos _).le,hh⟩

theorem twice (hd : 0 < d) (he : 0 ≤ e) (he' : e ≤ 1/4) :
    Uniform (fun _ : Unit => d) (fun _ => e) (2*d) r ↔ 1/8+e ≤ r := by
  have hp := polynomial hd (fun _ : Unit => 1) 2 (fun _ => e) r
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat,Fintype.sum_unique,pow_one] at hp
  rw [hp]
  constructor
  · rintro ⟨a,b,h⟩
    have h₁ := (abs_le.mp (le_sub_iff_add_le.mpr (h 0 ⟨le_rfl,zero_le_one⟩))).1
    have h₂ := (abs_le.mp (le_sub_iff_add_le.mpr (h (1/2) (by norm_num)))).2
    have h₃ := (abs_le.mp (le_sub_iff_add_le.mpr (h 1 ⟨zero_le_one,le_rfl⟩))).1
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr he'),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1/4+e by linarith),h₂,
      mul_le_mul_of_nonneg_right (le_abs_self (b default)) he]
  intro h
  refine ⟨1/8,fun _ => 1,fun x hx => ?_⟩
  simp only [abs_one,one_mul]
  apply le_trans _ h
  refine add_le_add ?_ le_rfl
  exact abs_le.mpr ⟨by nlinarith [hx.1,hx.2],by nlinarith [sq_nonneg (x-1/2)]⟩

theorem thrice (hd : 0 < d) (he : 0 ≤ e) (hh : 0 ≤ h) (hs : 20*e + 16*h ≤ 1) :
    Uniform ![d,2*d] ![e,h] (3*d) r ↔ 1/32+9/16*e+3/2*h ≤ r := by
  have hp := polynomial hd ![1,2] 3 ![e,h] r
  have ht : (fun j => ((![1,2] j : ℕ) : ℝ) * d) = ![d,2*d] := by
    funext i
    fin_cases i <;> simp
  rw [ht] at hp
  simp only [Nat.cast_ofNat,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,pow_one] at hp
  rw [hp]
  constructor
  · rintro ⟨a,b,hb⟩
    have h₀ := (abs_le.mp (le_sub_iff_add_le.mpr (hb 0 ⟨le_rfl,zero_le_one⟩))).2
    have h₁ := (abs_le.mp (le_sub_iff_add_le.mpr (hb (1/4) (by norm_num)))).1
    have h₂ := (abs_le.mp (le_sub_iff_add_le.mpr (hb (3/4) (by norm_num)))).2
    have h₃ := (abs_le.mp (le_sub_iff_add_le.mpr (hb 1 ⟨zero_le_one,le_rfl⟩))).1
    have w₀ : 0 ≤ 1-20*e-16*h := by linarith
    have w₁ : 0 ≤ 2-12*e-16*h := by linarith
    have w₂ : 0 ≤ 2+20*e+16*h := by positivity
    have w₃ : 0 ≤ 1+12*e+16*h := by positivity
    linarith only [mul_le_mul_of_nonneg_left h₀ w₀, mul_le_mul_of_nonneg_left h₁ w₁,
      mul_le_mul_of_nonneg_left h₂ w₂, mul_le_mul_of_nonneg_left h₃ w₃,
      mul_le_mul_of_nonneg_right (neg_le_abs (b 0)) he,
      mul_le_mul_of_nonneg_right (le_abs_self (b 1)) hh]
  intro hr
  refine ⟨1/32,![-9/16,3/2],fun x hx => ?_⟩
  have hl := mul_nonneg hx.1 (sq_nonneg (x-3/4))
  have hu := mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (x-1/4))
  norm_num
  apply le_sub_iff_add_le.mp
  rw [abs_of_pos (by norm_num : (0:ℝ) < 9/16),abs_of_pos (by norm_num : (0:ℝ) < 3/2),abs_le]
  constructor <;> linarith

/-- At larger noise the best slope changes continuously down to zero. -/
theorem twice_middle (hd : 0 < d) (he : 1/4 ≤ e) (he' : e ≤ 1/2) :
    Uniform (fun _ : Unit => d) (fun _ => e) (2*d) r ↔ 2*e*(1-e) ≤ r := by
  have hp := polynomial hd (fun _ : Unit => 1) 2 (fun _ => e) r
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat,Fintype.sum_unique,pow_one] at hp
  rw [hp]
  constructor
  · rintro ⟨a,b,h⟩
    have h₁ := (abs_le.mp (le_sub_iff_add_le.mpr (h 1 ⟨zero_le_one,le_rfl⟩))).1
    have h₂ := (abs_le.mp (le_sub_iff_add_le.mpr (h (1-2*e)
      ⟨by linarith,by linarith⟩))).2
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (le_abs_self (b default))
      (show 0 ≤ e by linarith)]
  intro h
  let c := 2*(1-2*e)
  have hc : 0 ≤ c := by unfold c; linarith
  have hu : c ≤ 1 := by unfold c; linarith
  refine ⟨(1-c)/2+c^2/8,fun _ => c,fun x hx => ?_⟩
  rw [abs_of_nonneg hc]
  apply le_sub_iff_add_le.mp
  rw [abs_le]
  have hs := sq_nonneg (x-c/2)
  have hl' := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr (hu.trans
    (le_add_of_nonneg_right hx.1)))
  dsimp only [c] at *
  constructor <;> linarith

theorem twice_large (hd : 0 < d) (he : 1/2 ≤ e) :
    Uniform (fun _ : Unit => d) (fun _ => e) (2*d) r ↔ 1/2 ≤ r := by
  have hp := polynomial hd (fun _ : Unit => 1) 2 (fun _ => e) r
  simp only [Nat.cast_one,one_mul,Nat.cast_ofNat,Fintype.sum_unique,pow_one] at hp
  rw [hp]
  constructor
  · rintro ⟨a,b,h⟩
    have h₁ := (abs_le.mp (le_sub_iff_add_le.mpr (h 1 ⟨zero_le_one,le_rfl⟩))).1
    have h₂ := (abs_le.mp (le_sub_iff_add_le.mpr (h 0 ⟨le_rfl,zero_le_one⟩))).2
    linarith only [h₁,h₂,le_abs_self (b default),
      mul_le_mul_of_nonneg_right he (abs_nonneg (b default))]
  intro h
  refine ⟨1/2,0,fun x hx => ?_⟩
  simp only [Pi.zero_apply,zero_mul,abs_zero,add_zero,abs_le]
  constructor <;> nlinarith [hx.1,hx.2,sq_nonneg x]

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.powers
#print axioms Kasumi.Thermal.Free.polynomial
#print axioms Kasumi.Thermal.Free.twice
#print axioms Kasumi.Thermal.Free.thrice
#print axioms Kasumi.Thermal.Free.twice_middle
#print axioms Kasumi.Thermal.Free.twice_large
