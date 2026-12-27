import FiniteWidthSweep

/-! A fully rational sharp test, including exact equality. The central range avoids a polynomial solve. No root-finding tolerance is used. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic PressureScan
variable {δ : ℚ}

def eligibleQ (n : ℕ) (d : ℚ) : Bool :=
  if 0<d ∧ d<1 then
    let r := ratio d
    if r≤1 ∧ (n:ℚ)^2*r≤4/3 then
      if (n:ℚ)^2*r≤1 then true else decide (0≤chi n r)
    else false
  else false

def termsQ (n : ℕ) (d : ℚ) :=
  let A := (coeffs n (ratio d)).get
  let a := (-1:ℚ)^n*amount n d
  storeRow (n+1) (fun j => a*(A j*(d⁻¹)^j))

theorem lift_ratio (δ : ℚ) : ((ratio δ:ℚ):ℝ)=ratio (δ:ℝ) := by simp [ratio]

theorem lift_effective (n : ℕ) (δ : ℚ) : ((effective n δ:ℚ):ℝ)=effective n (δ:ℝ) := by
  simp [effective]

theorem lift_amount (n : ℕ) (δ : ℚ) : ((amount n δ:ℚ):ℝ)=amount n (δ:ℝ) := by
  simp [amount,Lobe.lip,lift_effective]

theorem lift_cap (n : ℕ) (r : ℚ) : (n:ℚ)^2*r≤4/3 ↔ cap n (r:ℝ) := by
  rw [cap,←Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

theorem lift_safe (n : ℕ) (r : ℚ) : (n:ℚ)^2*r≤1 ↔ safe n (r:ℝ) := by
  rw [safe];norm_cast

theorem check_exact (hn : 1≤n) (δ : ℚ) : eligibleQ n δ=true ↔ Eligible n (δ:ℝ) := by
  rw [eligibleQ,Eligible,←lift_ratio]
  have hd : (0<δ ∧ δ<1) ↔ (δ:ℝ)∈Ioo (0:ℝ) 1 := by rw [Set.mem_Ioo];norm_cast
  split
  · rename_i hh
    have hu := hd.mp hh
    have hr := ratio_pos hu
    rw [←lift_ratio] at hr
    simp only [and_iff_right hu]
    have hg : (ratio δ≤1 ∧ (n:ℚ)^2*ratio δ≤4/3) ↔
        ((ratio δ:ℚ):ℝ)≤1 ∧ cap n ((ratio δ:ℚ):ℝ) := by
      rw [lift_cap];norm_cast
    split
    · rename_i h
      split
      · rename_i h'
        exact iff_of_true rfl (safe_active hn hr ((lift_safe n _).mp h'))
      rw [decide_eq_true_eq,Active,and_iff_right (hg.mp h).1,and_iff_right (hg.mp h).2,
        ←chi_exact,Rat.cast_nonneg]
    rename_i h
    exact iff_of_false (by decide) (fun hu => h (hg.mpr ⟨hu.1,hu.2.1⟩))
  rename_i h
  exact iff_of_false (by decide) (fun hu => h (hd.mpr hu.1))

theorem terms_exact (n : ℕ) (δ : ℚ) (j : ℕ) :
    ((termsQ n δ).get j:ℝ)=(design n (δ:ℝ)).coeff j := by
  rw [termsQ,stored,design,coeff_C_mul,zoom_coeff]
  split
  · simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_inv,
      coeffs_exact,lift_ratio,lift_amount,sign]
  rw [coeff_eq_zero_of_natDegree_lt ((potential_width ..).trans_lt (by omega)),zero_mul,
    mul_zero,Rat.cast_zero]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lift_ratio
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lift_effective
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lift_amount
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lift_cap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lift_safe
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.check_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.terms_exact
