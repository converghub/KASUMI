import SimplexRay

/-! Integer normalization of the unsymmetrized local weak reaction
coefficient. The factorial division is exact for all products of two
P2 terms, including terms on which one barycentric factor was removed. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ}
abbrev BPower (I : Type) := Power (Side I)

def momentUnits (r : BPower I) : ℕ :=
  (Nat.factorial (Fintype.card I + 4) / Nat.factorial (Fintype.card I + total r)) *
    ∏ f, Nat.factorial (r f)

def derivativeUnits (f : Side I) (p q : BPower I) : ℤ :=
  (total q : ℤ) * momentUnits (p+q) - (q f : ℤ) * momentUnits (p+lower q f)

omit [DecidableEq I] in
theorem bary_product (p q : BPower I) (x : Pt I) :
    baryMon p x * baryMon q x = baryMon (p+q) x := by
  simp only [baryMon,Pi.add_apply,pow_add,prod_mul_distrib]

omit [DecidableEq I] in
theorem total_sum (p q : Power I) : total (p+q) = total p + total q := by
  simp [total,sum_add_distrib]

theorem total_down (p : Power I) (i : I) : total (lower p i) ≤ total p := by
  unfold total
  refine sum_le_sum fun j _ => ?_
  unfold lower; split <;> omega

omit [DecidableEq I] in
theorem moment_product (r : BPower I) (hr : total r ≤ 4) :
    (momentUnits r : ℝ) * fact (Fintype.card I + total r) =
      fact (Fintype.card I + 4) * numerator r := by
  have h : (Nat.factorial (Fintype.card I + 4) / Nat.factorial (Fintype.card I + total r)) *
      Nat.factorial (Fintype.card I + total r) = Nat.factorial (Fintype.card I + 4) :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.add_le_add_left hr _))
  have he := congrArg (fun n : ℕ => (n : ℝ)) h
  unfold momentUnits numerator fact
  simp only [Nat.cast_mul,Nat.cast_prod] at he ⊢
  rw [← he]
  ring

theorem integrate_units (V : Volume I n) (hn : 4 ≤ n) (r : BPower I) (hr : total r ≤ 4) :
    fact (Fintype.card I + 4) * integrate V (baryMon r) = (momentUnits r : ℝ) := by
  rw [integrate,volume_exact V (poly_mono (poly_baryMon r) (hr.trans hn)),avg_baryMon,moment]
  have h := moment_product r hr
  field_simp [fact_nonzero]
  linear_combination -(fact (Fintype.card I))*h

omit [DecidableEq I] in
theorem integrate_scale (V : Volume I n) (s : ℝ) (p : Scalar I) :
    integrate V (fun x => s*p x) = s*integrate V p := by
  change V.Q (s • p) / _ = s * (V.Q p / _)
  rw [map_smul,smul_eq_mul,mul_div_assoc]

omit [DecidableEq I] in
theorem integrate_sub (V : Volume I n) (p q : Scalar I) :
    integrate V (fun x => p x-q x) = integrate V p - integrate V q := by
  change V.Q (p-q) / _ = V.Q p / _ - V.Q q / _
  rw [map_sub,sub_div]

omit [DecidableEq I] in
theorem integrate_add (V : Volume I n) (p q : Scalar I) :
    integrate V (fun x => p x+q x) = integrate V p + integrate V q := by
  change V.Q (p+q) / _ = V.Q p / _ + V.Q q / _
  rw [map_add,add_div]

omit [DecidableEq I] in
theorem integrate_sum {α : Type} [Fintype α] (V : Volume I n) (p : α → Scalar I) :
    integrate V (fun x => ∑ i, p i x) = ∑ i, integrate V (p i) := by
  have h : (fun x => ∑ i, p i x) = ∑ i, p i := by funext x; simp only [sum_apply]
  simp only [h,integrate,map_sum,div_eq_mul_inv,sum_mul]

def rayIntegral (V : Volume I n) (f : Side I) (p q : Scalar I) :=
  integrate V (fun x => p x * advect (ray f) q x)

theorem derivative_formula (V : Volume I n) (hn : 4 ≤ n) (f : Side I)
    (p q : BPower I) (hp : total p ≤ 2) (hq : total q ≤ 2) :
    fact (Fintype.card I+4) * rayIntegral V f (baryMon p) (baryMon q) =
      (derivativeUnits f p q : ℝ) := by
  have h₁ : total (p+q) ≤ 4 := by rw [total_sum]; omega
  have h₂ : total (p+lower q f) ≤ 4 := by rw [total_sum]; have := total_down q f; omega
  have he (x : Pt I) : baryMon p x * advect (ray f) (baryMon q) x =
      (total q : ℝ) * baryMon (p+q) x - (q f : ℝ) * baryMon (p+lower q f) x := by
    rw [ray_monomial,removed,← bary_product,← bary_product]
    ring
  simp only [rayIntegral,he,integrate_sub,integrate_scale,mul_sub,
    mul_left_comm (fact _) (↑(total q) : ℝ),mul_left_comm (fact _) (↑(q f) : ℝ),
    integrate_units V hn _ h₁,integrate_units V hn _ h₂,derivativeUnits,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.bary_product
#print axioms Kasumi.Simplex.total_sum
#print axioms Kasumi.Simplex.total_down
#print axioms Kasumi.Simplex.moment_product
#print axioms Kasumi.Simplex.integrate_units
#print axioms Kasumi.Simplex.integrate_scale
#print axioms Kasumi.Simplex.integrate_sub
#print axioms Kasumi.Simplex.integrate_add
#print axioms Kasumi.Simplex.integrate_sum
#print axioms Kasumi.Simplex.derivative_formula
