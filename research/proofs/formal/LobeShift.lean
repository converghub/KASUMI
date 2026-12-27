import OpticRawBits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev

/-! The shifted Chebyshev polynomial is a derivative profile on the normalized pressure interval. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}

def wave : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.C 2 * X - Polynomial.C 1
  | n+2 => Polynomial.C 4 * (X * wave (n+1)) - Polynomial.C 2 * wave (n+1) - wave n

theorem oscillation (n : ℕ) (x : ℝ) :
    (wave n).eval x=(T ℝ n).eval (2*x-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more n h₀ h₁ =>
    push_cast at h₁ ⊢
    rw [wave,T_add_two]
    simp only [eval_sub,eval_mul,eval_C,eval_X,h₀,h₁,eval_ofNat]
    ring

theorem amplitude_one (n : ℕ) (hx : x∈Icc (0:ℝ) 1) : |(wave n).eval x|≤1 := by
  have he := Real.cos_arccos (x:=2*x-1) (by linarith [hx.1]) (by linarith [hx.2])
  rw [oscillation,←he,T_real_cos]
  exact Real.abs_cos_le_one _

theorem width (n : ℕ) : (wave n).natDegree≤n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]
  | one =>
    rw [wave]
    refine (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans ?_) ?_)
    all_goals simp
  | more n h₀ h₁ =>
    rw [wave]
    refine (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_))
        ((natDegree_C_mul_le ..).trans ?_))) ?_)
    all_goals try simp only [natDegree_X]
    all_goals omega

theorem main_coeff (hn : 1≤n) : (wave n).coeff n=4^n/2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [wave,coeff_sub,coeff_C_mul,coeff_X_one,coeff_C]
      norm_num
    | succ n =>
      have h₁ := width (n+1)
      have h₀ := width n
      rw [wave,coeff_sub,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_C_mul,ih (by omega),
        coeff_eq_zero_of_natDegree_lt (p:=wave (n+1)) (by omega),
        coeff_eq_zero_of_natDegree_lt (p:=wave n) (by omega),pow_succ _ (n+1)]
      ring

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.oscillation
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.amplitude_one
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.width
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.main_coeff
