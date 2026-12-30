import ImpactPortSigns

/-! The drag remaining after both discretizations is a difference of cumulative geometric ratios. These ratios keep the dependence on the horizon explicit. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Relax (factor fraction)
def P (h : ℝ) := Real.exp (-(2*h))
def Q (h : ℝ) (j : ℕ) := factor h (eps h j)^2
def ratio (x y : ℝ) (n : ℕ) := (1-y^n)/(1-x^n)

theorem sample_release (h : ℝ) (n : ℕ) : release 1 (grid 0 h n) = 1-P h^n := by
  rw [release,square_decay,Relax.grid,P,←Real.exp_nat_mul]
  ring_nf

theorem sample_update (h : ℝ) (n j : ℕ) : (approx 1 h j n)^2 = Q h j ^ n := by
  unfold approx Relax.stopped Q
  rw [one_mul,←pow_mul,←pow_mul,Nat.mul_comm]

theorem pressure (hh : 0 < h) : 0 < P h ∧ P h < 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩

theorem fractional (hh : 0 < h) (j : ℕ) :
    factor h (eps h j) = 1/(1+h) + fraction h ^ (j+1) := by
  rw [pow_succ,eps,factor,fraction]
  field_simp

theorem momentum_order (hh : 0 < h) (j : ℕ) : P h < Q h j := by
  have ha := (Relax.temporal_lag 0 zero_lt_one hh Nat.one_pos).trans
    (Relax.stopped_lag zero_lt_one hh (eps_bounds hh j).1 Nat.one_pos)
  have he := pow_lt_pow_left₀ ha (Relax.decay_pos zero_lt_one 0 _).le (by decide : 2 ≠ 0)
  have hl := sample_release h 1
  rw [release,one_pow,pow_one] at hl
  change _ < (approx 1 h j 1)^2 at he
  rw [sample_update,pow_one] at he
  linarith only [he,hl]

theorem retained_lag (hh : 0 < h) (hj : 0 < j) : Q h j < 1 := by
  have h₀ := eps_bounds hh j
  have h₁ := (Relax.factor_bound hh h₀.1.le h₀.2.1).1
  have h₂ : eps h j < 1 := pow_lt_one₀ (Relax.fraction_bounds hh).1.le
    (Relax.fraction_bounds hh).2.1 hj.ne'
  have h₃ : factor h (eps h j) < 1 :=
    (div_lt_one (by positivity : 0 < 1+h)).mpr (by
      linarith only [mul_lt_of_lt_one_left hh h₂])
  exact pow_lt_one₀ h₁.le h₃ (by decide : 2 ≠ 0)

theorem net_eq (h : ℝ) (n j : ℕ) :
    net h n j = ratio (P h) (Q h j) n - cut h := by
  rw [net,speed,damping,sub_add_eq_add_sub,←add_div,sample_release,resolved,
      unfinished,sample_update,one_pow,ratio]
  ring

theorem first_eq (hh : 0 < h) (j : ℕ) :
    net h 1 j * (Real.exp (2*h)-1) = (1-Q h j) * Real.exp (2*h) - 2*h := by
  have e : 0 < Real.exp (2*h)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [net_eq h 1,ratio,pow_one,pow_one,P,Real.exp_neg,cut]
  have v : 0 < 1-(Real.exp (2*h))⁻¹ := by
    rw [←Real.exp_neg]
    exact sub_pos.mpr (pressure hh).2
  field_simp

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.sample_release
#print axioms Kasumi.Impact.Port.sample_update
#print axioms Kasumi.Impact.Port.pressure
#print axioms Kasumi.Impact.Port.fractional
#print axioms Kasumi.Impact.Port.momentum_order
#print axioms Kasumi.Impact.Port.retained_lag
#print axioms Kasumi.Impact.Port.net_eq
#print axioms Kasumi.Impact.Port.first_eq
