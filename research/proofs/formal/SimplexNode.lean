import SimplexMoment

/-! The lattice has exactly one point a/n for every monomial of degree at
most n. The missing barycentric exponent is n minus the total degree. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Index (I : Type) [Fintype I] (n : ℕ) :=
  {a : I → Fin (n+1) // ∑ i, (a i).val ≤ n}

variable {n : ℕ}

def powers (a : Index I n) : Power I := fun i => (a.val i).val
def offset (a : Index I n) := n - total (powers a)
def node (a : Index I n) (i : I) : ℝ := powers a i / (n : ℝ)
def Inside (x : Pt I) := (∀ i, 0 ≤ x i) ∧ 0 ≤ slack x

omit [DecidableEq I] in
theorem powers_deg (a : Index I n) : total (powers a) ≤ n := a.property

omit [DecidableEq I] in
theorem offset_eq (a : Index I n) : offset a + total (powers a) = n :=
  Nat.sub_add_cancel (powers_deg a)

omit [DecidableEq I] in
theorem node_cap (hn : n ≠ 0) (a : Index I n) :
    slack (node a) = offset a / (n : ℝ) := by
  simp only [slack,node,offset,Nat.cast_sub (powers_deg a),div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  unfold total
  field_simp

omit [DecidableEq I] in
theorem node_inside (hn : n ≠ 0) (a : Index I n) : Inside (node a) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold node; positivity
  · rw [node_cap hn]; positivity

omit [DecidableEq I] in
theorem exponents_distinguish (a b : Index I n) (hne : a ≠ b) :
    offset b < offset a ∨ ∃ i, powers b i < powers a i := by
  by_cases h : ∃ i, powers b i < powers a i
  · exact Or.inr h
  push_neg at h
  have hs : total (powers a) < total (powers b) := by
    refine sum_lt_sum (fun i _ => h i) ?_
    by_contra! hle
    apply hne
    exact Subtype.ext (funext fun i => Fin.ext ((h i).antisymm (hle i (mem_univ i))))
  left
  have := offset_eq a
  have := offset_eq b
  omega

def falling (n k : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ range k, ((n:ℝ)*t - j) / ((k:ℝ)-j)

def lagrange (a : Index I n) (x : Pt I) :=
  falling n (offset a) (slack x) * ∏ i, falling n (powers a i) (x i)

theorem falling_full (hn : n ≠ 0) (k : ℕ) : falling n k (k/(n : ℝ)) = 1 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine prod_eq_one fun j hj => ?_
  rw [mul_div_cancel₀ _ h]
  exact div_self (sub_ne_zero.mpr (by exact_mod_cast (mem_range.mp hj).ne'))

theorem falling_zero (hn : n ≠ 0) {b k : ℕ} (hb : b < k) :
    falling n k (b/(n : ℝ)) = 0 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact prod_eq_zero (mem_range.mpr hb) (by rw [mul_div_cancel₀ _ h,sub_self,zero_div])

omit [DecidableEq I] in
theorem poly_falling {p : Scalar I} (hp : Poly 1 p) (n k : ℕ) :
    Poly k (fun x => falling n k (p x)) := by
  have h (j : ℕ) : Poly 1 (fun x => ((n:ℝ)*p x - j) / ((k:ℝ)-j)) := by
    have hw := (poly_sub (hp.scale n) (poly_const _ (j:ℝ))).scale ((k:ℝ)-j)⁻¹
    simpa only [div_eq_inv_mul] using hw
  simpa [falling] using poly_prod (range k)
    (k := fun _ => 1) (p := fun j x => ((n:ℝ)*p x - j) / ((k:ℝ)-j)) (fun j _ => h j)

theorem poly_lagrange (a : Index I n) : Poly n (lagrange a) := by
  have h := poly_mul (poly_falling poly_slack n (offset a))
    (poly_prod univ (k := powers a) (p := fun i x => falling n (powers a i) (x i))
      (fun i _ => poly_falling (poly_coord i) n _))
  rwa [show offset a + ∑ i, powers a i = n from offset_eq a] at h

omit [DecidableEq I] in
theorem lagrange_node (hn : n ≠ 0) (a b : Index I n) :
    lagrange a (node b) = if a = b then 1 else 0 := by
  rw [lagrange,node_cap hn]
  simp only [node]
  split
  next he =>
    rw [he,falling_full hn]
    simp only [falling_full hn,prod_const_one,mul_one]
  next he =>
    rcases exponents_distinguish a b he with h | ⟨i,h⟩
    · rw [falling_zero hn h,zero_mul]
    · exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (falling_zero hn h))

def interp (f : Index I n → ℝ) (x : Pt I) := ∑ a, f a * lagrange a x

theorem poly_interp (f : Index I n → ℝ) : Poly n (interp f) :=
  poly_sum univ (p := fun a x => f a * lagrange a x) (fun a _ => (poly_lagrange a).scale _)

theorem interp_node (hn : n ≠ 0) (f : Index I n → ℝ) (a : Index I n) :
    interp f (node a) = f a := by
  simp [interp,lagrange_node hn]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.powers_deg
#print axioms Kasumi.Simplex.offset_eq
#print axioms Kasumi.Simplex.node_cap
#print axioms Kasumi.Simplex.node_inside
#print axioms Kasumi.Simplex.exponents_distinguish
#print axioms Kasumi.Simplex.falling_full
#print axioms Kasumi.Simplex.falling_zero
#print axioms Kasumi.Simplex.poly_falling
#print axioms Kasumi.Simplex.poly_lagrange
#print axioms Kasumi.Simplex.lagrange_node
#print axioms Kasumi.Simplex.poly_interp
#print axioms Kasumi.Simplex.interp_node
