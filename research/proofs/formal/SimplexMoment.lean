import SimplexMean
import Mathlib.Data.Nat.Factorial.Cast

/-! Normalized simplex moments. The degree recurrence follows from the
differentiated monomials, without assuming an integration rule. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def fact (n : ℕ) : ℝ := Nat.factorial n
def numerator (a : Power I) := ∏ i, fact (a i)
def moment (d : ℕ) (a : Power I) := fact d * numerator a / fact (d + total a)

theorem fact_pos (n : ℕ) : 0 < fact n := by
  unfold fact
  exact_mod_cast Nat.factorial_pos n

theorem fact_succ (n : ℕ) : fact (n+1) = (n+1 : ℝ) * fact n := by
  simp [fact,Nat.factorial_succ]

theorem fact_one : fact 0 = 1 := by simp [fact]

theorem fact_nonzero (n : ℕ) : fact n ≠ 0 := (fact_pos n).ne'

theorem fact_down (n : ℕ) (hn : n ≠ 0) : (n : ℝ) * fact (n-1) = fact n := by
  cases n with
  | zero => contradiction
  | succ n => simp [fact_succ]

theorem numerator_lower (a : Power I) (i : I) (hi : a i ≠ 0) :
    (a i : ℝ) * numerator (lower a i) = numerator a := by
  unfold numerator
  rw [← mul_prod_erase _ (fun j => fact (lower a i j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => fact (a j)) (mem_univ i),← mul_assoc]
  congr 1
  · simpa [lower] using fact_down _ hi
  · exact prod_congr rfl fun j hj => by simp [lower,(mem_erase.mp hj).1]

theorem moment_lower (d : ℕ) (a : Power I) (i : I) (hi : a i ≠ 0) :
    (a i : ℝ) * moment d (lower a i) = (d + (total a : ℝ)) * moment d a := by
  have h : fact (d + total a) = (d + (total a : ℝ)) * fact (d + total (lower a i)) := by
    rw [← Nat.cast_add,← fact_down (d + total a) (by have := exp_le a i; omega)]
    congr 2
    have := lower_degree a i hi
    omega
  have ht : d + (total a : ℝ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact_mod_cast (show d + total a ≠ 0 by have := exp_le a i; omega)
  unfold moment
  rw [h,← numerator_lower a i hi]
  field_simp [fact_nonzero]
  ring

omit [DecidableEq I] in
theorem moment_one (d : ℕ) (a : Power I) (ha : total a = 0) : moment d a = 1 := by
  have he (i : I) : a i = 0 := Nat.eq_zero_of_le_zero (ha ▸ exp_le a i)
  simp [moment,ha,numerator,he,fact_one,fact_nonzero]

theorem avg_monomial (a : Power I) : avg (mon a) = moment (Fintype.card I) a := by
  generalize he : total a = n
  induction n generalizing a with
  | zero => rw [mon_zeroth a he,avg_const,moment_one _ _ he]
  | succ n ih =>
    let d := Fintype.card I
    let w := moment d a
    have hlow (i : I) : Poly n (fun x => (a i : ℝ)^2 * mon (lower a i) x) := by
      by_cases hi : a i = 0
      · simpa [hi] using poly_const (I := I) n 0
      have := lower_degree a i hi
      exact .scale _ (.term _ (by omega))
    have hterm (i : I) :
        avg (fun x => (a i : ℝ)^2 * mon (lower a i) x) =
          (a i : ℝ)*((d + (total a : ℝ)) * w) := by
      rw [avg_scale (Poly.term _ le_rfl)]
      by_cases hi : a i = 0
      · simp [hi]
      have hh := lower_degree a i hi
      rw [ih _ (by omega),sq,mul_assoc,moment_lower _ _ _ hi]
    have hs := avg_op (Poly.term a le_rfl)
    rw [op_mon,avg_sub ((Poly.term a le_rfl).scale _) (poly_remainder a he.le),
      avg_scale (Poly.term a le_rfl),
      avg_sum _ (p := fun i x => (a i : ℝ)^2 * mon (lower a i) x) (fun i _ => hlow i)] at hs
    simp only [hterm,← sum_mul,← Nat.cast_sum] at hs
    have hn : diagonal d (total a) ≠ 0 := he.symm ▸ diagonal_ne d n
    apply mul_left_cancel₀ hn
    change diagonal d (total a) * avg (mon a) = diagonal d (total a) * w
    change diagonal d (total a) * avg (mon a) - (total a : ℝ)*((d+(total a : ℝ))*w) = 0 at hs
    rw [sub_eq_zero.mp hs]
    unfold diagonal
    ring

omit [DecidableEq I] in
theorem side_factor {d : ℕ} (hd : d ≠ 0) (a : Power I) :
    (d : ℝ) * moment (d-1) a = (d + (total a : ℝ)) * moment d a := by
  have h : fact (d + total a) = (d + (total a : ℝ)) * fact (d-1 + total a) := by
    rw [← Nat.cast_add,← fact_down (d + total a) (by omega)]
    congr 2; omega
  have ht : d + (total a : ℝ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact_mod_cast (show d + total a ≠ 0 by omega)
  unfold moment
  rw [h,← fact_down d hd]
  field_simp [fact_nonzero]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.fact_pos
#print axioms Kasumi.Simplex.fact_succ
#print axioms Kasumi.Simplex.fact_one
#print axioms Kasumi.Simplex.fact_nonzero
#print axioms Kasumi.Simplex.fact_down
#print axioms Kasumi.Simplex.numerator_lower
#print axioms Kasumi.Simplex.moment_lower
#print axioms Kasumi.Simplex.moment_one
#print axioms Kasumi.Simplex.avg_monomial
#print axioms Kasumi.Simplex.side_factor
