import BuriedRisk

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
def coef : List ℂ → ℕ → ℂ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | p::xs, n+1 => coef xs (n+1)+(-p)*coef xs n

def tracePower (xs : List ℂ) (n : ℕ) := (xs.map (fun p => p^n)).sum

def fold (S C : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, S (n-i) * C i

variable (S : ℕ → ℂ) (p : ℂ) (xs : List ℂ) (n : ℕ)

theorem coef_zero : coef xs 0 = 1 := by cases xs <;> rfl

theorem convolve_cons :
    fold S (coef (p::xs)) (n+1) =
      fold S (coef xs) (n+1)+(-p)*fold S (coef xs) n := by
  unfold fold
  rw [sum_range_succ',sum_range_succ' (n:=n) (f:=fun i => S (n+1-i)*coef xs i)]
  simp only [coef,Nat.succ_sub_succ_eq_sub,mul_add,sum_add_distrib,coef_zero]
  rw [mul_sum]
  have he : (∑ i ∈ range n, S (n-i) * ((-p)*coef xs i)) =
      ∑ i ∈ range n, (-p)*(S (n-i)*coef xs i) := by
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  ring

theorem convolve_single :
    fold (fun k => p^k) (coef (p::xs)) (n+1) =
      p*coef xs n := by
  rw [convolve_cons]
  let u := p
  have he : fold (fun k => u^k) (coef xs) (n+1) =
      u*fold (fun k => u^k) (coef xs) n+u*coef xs n := by
    unfold fold
    rw [sum_range_succ,mul_sum]
    simp only [Nat.add_sub_cancel_left,pow_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega,pow_succ']
    ring
  dsimp only [u] at he
  rw [he]
  ring

theorem convolve_extend :
    fold (tracePower (p::xs)) (coef (p::xs)) (n+1) =
      fold (tracePower xs) (coef xs) (n+1) +
        (-p)*fold (tracePower xs) (coef xs) n - (-p)*coef xs n := by
  rw [←convolve_cons]
  have he (k : ℕ) : tracePower (p::xs) k = p^k+tracePower xs k := by
    simp [tracePower]
  have hu := convolve_single p xs n
  unfold fold at hu ⊢
  simp only [he,add_mul,sum_add_distrib]
  rw [hu]
  ring



theorem newton (n : ℕ) :
    fold (tracePower xs) (coef xs) n = -(n:ℂ)*coef xs n := by
  induction xs generalizing n with
  | nil =>
    cases n <;> simp [tracePower,coef,fold]
  | cons p xs ih =>
    cases n with
    | zero => simp [fold]
    | succ n =>
      rw [convolve_extend,ih,ih,coef]
      push_cast
      ring

theorem above (n : ℕ) (hn : xs.length < n) : coef xs n = 0 := by
  induction xs generalizing n with
  | nil => cases n with
    | zero => omega
    | succ n => rfl
  | cons p xs ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n => rw [coef,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem top (p : ℂ) :
    coef (p::xs) (p::xs).length = (-p)*coef xs xs.length := by
  rw [List.length_cons,coef,above _ _ (by omega),zero_add]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.coef_zero
#print axioms Kasumi.Buried.Hermite.convolve_cons
#print axioms Kasumi.Buried.Hermite.convolve_single
#print axioms Kasumi.Buried.Hermite.convolve_extend
#print axioms Kasumi.Buried.Hermite.newton
#print axioms Kasumi.Buried.Hermite.above
#print axioms Kasumi.Buried.Hermite.top
