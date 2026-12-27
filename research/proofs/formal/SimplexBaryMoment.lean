import SimplexOrientation

/-! Exact barycentric moments including the missing coordinate. They
supply the integer tensor for changes of the frozen weak force tests. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def extended (a : Power I) (k : ℕ) (x : Pt I) := mon a x * slack x ^ k
def extendedMoment (a : Power I) (k : ℕ) :=
  fact (Fintype.card I) * numerator a * fact k / fact (Fintype.card I + total a + k)
def nextDegree (a : Power I) (k : ℕ) := (Fintype.card I : ℝ) + total a + k + 1

omit [DecidableEq I] in
theorem poly_power {p : Scalar I} (hp : Poly 1 p) (m : ℕ) : Poly m (fun x => p x ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using (poly_const (I := I) 0 1)
  | succ m ih => simpa only [pow_succ] using poly_mul ih hp

theorem poly_extended (a : Power I) (k : ℕ) : Poly (total a + k) (extended a k) :=
  poly_mul (Poly.term a le_rfl) (poly_power poly_slack k)

def raiseExp (a : Power I) (i : I) : Power I :=
  fun j => a j + if j = i then 1 else 0

theorem raiseExp_total (a : Power I) (i : I) : total (raiseExp a i) = total a + 1 := by
  simp [total,raiseExp,sum_add_distrib]

theorem raised_monomial (a : Power I) (i : I) (x : Pt I) :
    mon (raiseExp a i) x = mon a x * x i := by
  unfold raiseExp
  rw [mon_mul]
  simp [mon,apply_ite (fun t : ℕ => x _ ^ t)]

omit [Fintype I] in
theorem lower_raise (a : Power I) (i : I) : lower (raiseExp a i) i = a := by
  funext j
  by_cases h : j = i <;> simp [lower,raiseExp,h]

theorem numerator_raise (a : Power I) (i : I) :
    numerator (raiseExp a i) = ((a i : ℝ)+1) * numerator a := by
  rw [← numerator_lower (raiseExp a i) i (by simp [raiseExp]),lower_raise]
  simp [raiseExp]

theorem next_raise (a : Power I) (k : ℕ) (i : I) :
    nextDegree a k * extendedMoment (raiseExp a i) k = ((a i : ℝ)+1) * extendedMoment a k := by
  unfold extendedMoment
  rw [numerator_raise,raiseExp_total,
    show Fintype.card I + (total a + 1) + k = Fintype.card I + total a + k + 1 by omega,
    fact_succ (Fintype.card I + total a + k)]
  simp only [Nat.cast_add,nextDegree]
  have h : 0 < (Fintype.card I : ℝ)+total a+k+1 := by positivity
  field_simp [fact_nonzero]
  ring

omit [DecidableEq I] in
theorem next_offset (a : Power I) (k : ℕ) :
    nextDegree a k * extendedMoment a (k+1) = ((k : ℝ)+1) * extendedMoment a k := by
  unfold extendedMoment
  rw [show Fintype.card I + total a + (k+1) = Fintype.card I + total a + k + 1 by omega,
    fact_succ (Fintype.card I + total a + k),fact_succ k]
  simp only [Nat.cast_add,nextDegree]
  have h : 0 < (Fintype.card I : ℝ)+total a+k+1 := by positivity
  field_simp [fact_nonzero]
  ring

theorem extended_step (a : Power I) (k : ℕ) :
    extendedMoment a (k+1) = extendedMoment a k - ∑ i, extendedMoment (raiseExp a i) k := by
  have h : 0 < nextDegree a k := by unfold nextDegree; positivity
  apply mul_left_cancel₀ h.ne'
  rw [next_offset,mul_sub,mul_sum]
  simp only [next_raise,← sum_mul,sum_add_distrib,← Nat.cast_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  unfold nextDegree total
  ring

theorem extended_next (a : Power I) (k : ℕ) :
    extended a (k+1) = fun x => extended a k x - ∑ i, extended (raiseExp a i) k x := by
  funext x
  simp only [extended,pow_succ,raised_monomial,← sum_mul,← mul_sum,slack]
  ring

theorem avg_extended (a : Power I) (k : ℕ) : avg (extended a k) = extendedMoment a k := by
  induction k generalizing a with
  | zero =>
    have he : extended a 0 = mon a := by funext x; simp [extended]
    rw [he,avg_monomial]
    simp [extendedMoment,moment,fact_one]
  | succ k ih =>
    have hp (i : I) (_ : i ∈ univ) : Poly (total a+1+k) (extended (raiseExp a i) k) := by
      rw [← raiseExp_total a i]
      exact poly_extended _ _
    rw [extended_next,avg_sub (poly_extended _ _) (poly_sum univ hp),avg_sum univ hp,
      extended_step]
    simp only [ih]

def baryMon (r : Power (Side I)) (x : Pt I) := ∏ f, bary f x ^ r f

omit [DecidableEq I] in
theorem bary_total (r : Power (Side I)) :
    total r = r none + total (fun i : I => r (some i)) := Fintype.sum_option _

omit [DecidableEq I] in
theorem bary_expansion (r : Power (Side I)) :
    baryMon r = extended (fun i => r (some i)) (r none) := by
  funext x
  rw [baryMon,Fintype.prod_option]
  simp only [bary,extended,mon,coord,mul_comm]

theorem poly_baryMon (r : Power (Side I)) : Poly (total r) (baryMon r) := by
  rw [bary_expansion,bary_total,Nat.add_comm]
  exact poly_extended _ _

theorem avg_baryMon (r : Power (Side I)) : avg (baryMon r) = moment (Fintype.card I) r := by
  rw [bary_expansion,avg_extended,extendedMoment,moment,bary_total]
  unfold numerator
  rw [Fintype.prod_option]
  simp only [add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_power
#print axioms Kasumi.Simplex.poly_extended
#print axioms Kasumi.Simplex.raiseExp_total
#print axioms Kasumi.Simplex.raised_monomial
#print axioms Kasumi.Simplex.lower_raise
#print axioms Kasumi.Simplex.numerator_raise
#print axioms Kasumi.Simplex.next_raise
#print axioms Kasumi.Simplex.next_offset
#print axioms Kasumi.Simplex.extended_step
#print axioms Kasumi.Simplex.extended_next
#print axioms Kasumi.Simplex.avg_extended
#print axioms Kasumi.Simplex.bary_total
#print axioms Kasumi.Simplex.bary_expansion
#print axioms Kasumi.Simplex.poly_baryMon
#print axioms Kasumi.Simplex.avg_baryMon
