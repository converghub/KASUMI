import ImpactPortRate

/-! A residual iteration with a fixed scalar preconditioner. The fractional drag error needs no count-dependent safety factor. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Relax (stopped fraction factor)
def eps (h : ℝ) (j : ℕ) := fraction h ^ j
def sweep (h x y : ℝ) := y - residual h x y / (1+h)^2
def approx (u h : ℝ) (j : ℕ) := stopped u h (eps h j)

theorem sweeps (hh : 0 < h) (x : ℝ) (j : ℕ) :
    (sweep h x)^[j] x = x * factor h (eps h j) := by
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply,eps,pow_zero,factor,one_mul,
      div_self (by positivity),mul_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,sweep,Relax.residual,factor,factor,eps,eps,pow_succ,
      fraction]
    field_simp
    ring

theorem update (u : ℝ) (hh : 0 < h) (j n : ℕ) :
    approx u h j (n+1) = (sweep h (approx u h j n))^[j] (approx u h j n) := by
  rw [sweeps hh]
  exact Relax.step_stop _ _ _ _

theorem eps_bounds (hh : 0 < h) (j : ℕ) :
    0 < eps h j ∧ eps h j ≤ 1 ∧ eps h j ≤ h^j := by
  obtain ⟨hp,hq,hr⟩ := Relax.fraction_bounds hh
  exact ⟨pow_pos hp _,pow_le_one₀ hp.le hq.le,pow_le_pow_left₀ hp.le hr _⟩

theorem feasible (hu : 0 < u) (hh : 0 < h) (j n : ℕ) : Admissible u (approx u h j) n :=
  Relax.admissible_stop hu hh (eps_bounds hh j).1.le (eps_bounds hh j).2.1 n

theorem step_residual (u : ℝ) (hh : 0 < h) (j n : ℕ) :
    residual h (approx u h j n) (approx u h j (n+1)) = eps h j*h*approx u h j n :=
  Relax.residual_stop u hh _ _

theorem affine_power (ha : 0 ≤ a) (hb : a ≤ 1) (he : 0 ≤ γ) (he' : γ ≤ 1) (n : ℕ) :
    (γ + (1-γ)*a)^n - a^n ≤ γ * (1-a^n) := by
  have H : a ≤ γ+(1-γ)*a := by linarith only [mul_le_of_le_one_right he hb]
  induction n with
  | zero => simp
  | succ n ih =>
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha H n)
      (mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hb))
    rw [pow_succ,pow_succ]
    linarith only [q,ih]

theorem relative (u : ℝ) (hh : 0 < h) (j n : ℕ) :
    (approx u h j n)^2 - (be u h n)^2 ≤ eps h j * resolved u h n := by
  have f : factor h (eps h j) = eps h j + (1-eps h j) * (1/(1+h)) := by
    rw [factor]
    field_simp
    ring
  have b : be u h n = u * (1/(1+h))^n := by simp [Relax.be,div_eq_mul_inv]
  have e := eps_bounds hh j
  have p := affine_power (a:=1/(1+h)) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_right hh.le)) e.1.le e.2.1 (n*2)
  rw [pow_mul,pow_mul] at p
  rw [approx,stopped,f,resolved,b]
  linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg u)]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.sweeps
#print axioms Kasumi.Impact.Port.update
#print axioms Kasumi.Impact.Port.eps_bounds
#print axioms Kasumi.Impact.Port.feasible
#print axioms Kasumi.Impact.Port.step_residual
#print axioms Kasumi.Impact.Port.affine_power
#print axioms Kasumi.Impact.Port.relative
