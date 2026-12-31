import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Data.Nat.Prime.Infinite

/-!
Apply Mathlib's simultaneous exponential approximation to the consecutive
negative integers. The resulting algebraic values are integers, which gives
a nonvanishing remainder for each nonzero constant term.
-/
namespace Kasumi.Impact.Port.GridBox
open Polynomial Filter
open scoped BigOperators

noncomputable section

def clockRoot (i : ℕ) : ℤ := -((i:ℤ)+1)
def clockPolynomial (n : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range n, (X - C (clockRoot i))

theorem clockPolynomial_nonzero (n : ℕ) : (clockPolynomial n).eval 0 ≠ 0 := by
  rw [clockPolynomial,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_sub,eval_X,eval_C,clockRoot]
  omega

theorem clockPolynomial_root {n i : ℕ} (hi : i ∈ Finset.range n) :
    (clockRoot i : ℂ) ∈ (clockPolynomial n).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨fun h => clockPolynomial_nonzero n (by rw [h,eval_zero]),?_⟩
  rw [clockPolynomial,map_prod]
  apply Finset.prod_eq_zero hi
  simp

theorem integer_evaluation (g : ℤ[X]) (r : ℤ) :
    aeval (r:ℂ) g = (↑(g.eval r):ℂ) := by
  simpa using (aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) r g)

theorem separate_integer {p : ℕ} (hp : p.Prime) {A N : ℤ}
    (ha : A ≠ 0) (hl : A.natAbs < p) (hn : ¬(p:ℤ) ∣ N) (z : ℤ) :
    A*N+(p:ℤ)*z ≠ 0 := by
  intro he
  have h : (p:ℤ) ∣ A*N+(p:ℤ)*z := by rw [he]; exact dvd_zero _
  rw [dvd_add_left (dvd_mul_right _ _)] at h
  have h₁ := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).resolve_right hn
  exact not_le_of_gt hl (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h₁))

theorem integer_norm {z : ℤ} (hz : z ≠ 0) : 1 ≤ ‖(z:ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast (show (1:ℤ) ≤ |z| from Int.one_le_abs hz)

theorem large_prime (L : ℕ) (a c : ℝ) :
    ∃ p : ℕ, L < p ∧ p.Prime ∧ a*(c^p/((p-1).factorial:ℝ)) < 1 := by
  obtain ⟨m,hm⟩ :=
    eventually_atTop.1 (FloorSemiring.eventually_mul_pow_lt_factorial_sub a c 1)
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max m (L+1))
  refine ⟨p,by omega,hp,?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),one_mul]
  exact hm p (by omega)

end

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.clockPolynomial_nonzero
#print axioms Kasumi.Impact.Port.GridBox.clockPolynomial_root
#print axioms Kasumi.Impact.Port.GridBox.integer_evaluation
#print axioms Kasumi.Impact.Port.GridBox.separate_integer
#print axioms Kasumi.Impact.Port.GridBox.integer_norm
#print axioms Kasumi.Impact.Port.GridBox.large_prime
