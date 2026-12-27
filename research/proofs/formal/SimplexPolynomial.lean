import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Coordinate monomials on an arbitrary reference simplex. Degrees bound
the total degree. All polynomial predicates concern functions on the full
reference space, so coordinate derivatives also apply on the boundary. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Pt (I : Type) := I → ℝ
abbrev Scalar (I : Type) := Pt I → ℝ
abbrev Field (I : Type) := I → Scalar I
abbrev Power (I : Type) := I → ℕ

def total (a : Power I) := ∑ i, a i
def mon (a : Power I) (x : Pt I) := ∏ i, x i ^ a i
def lower (a : Power I) (i : I) : Power I := fun j => if j = i then a j - 1 else a j
def coord (i : I) (x : Pt I) := x i
def slack (x : Pt I) := 1 - ∑ i, x i

omit [DecidableEq I] in
theorem exp_le (a : Power I) (i : I) : a i ≤ total a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem lower_degree (a : Power I) (i : I) (hi : a i ≠ 0) :
    total (lower a i) + 1 = total a := by
  unfold total
  rw [← add_sum_erase _ (lower a i) (mem_univ i), ← add_sum_erase _ a (mem_univ i)]
  have eq : ∑ j ∈ univ.erase i, lower a i j = ∑ j ∈ univ.erase i, a j := by
    refine sum_congr rfl fun j hj => ?_
    simp [lower, (mem_erase.mp hj).1]
  rw [eq]
  simp only [lower, ↓reduceIte]
  omega

omit [DecidableEq I] in
theorem mon_mul (a b : Power I) : mon (fun i => a i + b i) = fun x => mon a x * mon b x := by
  funext x
  simp only [mon, pow_add, prod_mul_distrib]

theorem mon_axis (a : Power I) (i : I) (x : Pt I) :
    mon a x = x i ^ a i * ∏ j ∈ univ.erase i, x j ^ a j :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem mon_lower (a : Power I) (i : I) (x : Pt I) :
    mon (lower a i) x = x i ^ (a i - 1) * ∏ j ∈ univ.erase i, x j ^ a j := by
  rw [mon_axis (lower a i) i]
  congr 1
  · simp [lower]
  · exact prod_congr rfl fun j hj => by simp [lower, (mem_erase.mp hj).1]

theorem mon_origin (a : Power I) (ha : total a ≠ 0) : mon a 0 = 0 := by
  have hex : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (by simp [total,h])
  obtain ⟨i,hi⟩ := hex
  rw [mon_axis a i]
  simp [hi]

omit [DecidableEq I] in
theorem mon_zeroth (a : Power I) (ha : total a = 0) : mon a = fun _ => 1 := by
  have he (i : I) : a i = 0 := Nat.eq_zero_of_le_zero (ha ▸ exp_le a i)
  funext x
  simp [mon,he]

inductive Poly (n : ℕ) : Scalar I → Prop
| term (a : Power I) (ha : total a ≤ n) : Poly n (mon a)
| add {p q : Scalar I} (hp : Poly n p) (hq : Poly n q) : Poly n (fun x => p x + q x)
| scale (c : ℝ) {p : Scalar I} (hp : Poly n p) : Poly n (fun x => c * p x)

variable {m n : ℕ} {p q : Scalar I}

omit [DecidableEq I] in
theorem poly_const (n : ℕ) (c : ℝ) : Poly n (fun _ : Pt I => c) := by
  have h := (Poly.term (I := I) (n := n) 0 (by simp [total])).scale c
  simpa [mon] using h

theorem poly_coord (i : I) : Poly 1 (coord i) := by
  let a : Power I := fun j => if j = i then 1 else 0
  have h := Poly.term (n := 1) a (by simp [total,a])
  have he : mon a = coord i := by
    funext x
    simp [a,mon,coord, apply_ite (fun t : ℕ => x _ ^ t)]
  rwa [he] at h

omit [DecidableEq I] in
theorem poly_mono (h : Poly n p) (hn : n ≤ m) : Poly m p := by
  induction h with
  | term a ha => exact .term _ (ha.trans hn)
  | add _ _ hp hq => exact .add hp hq
  | scale c _ hp => exact .scale _ hp

omit [DecidableEq I] in
theorem poly_neg (h : Poly n p) : Poly n (fun x => -p x) := by
  simpa using h.scale (-1)

omit [DecidableEq I] in
theorem poly_sub (hp : Poly n p) (hq : Poly n q) : Poly n (fun x => p x - q x) := by
  simpa only [sub_eq_add_neg] using hp.add (poly_neg hq)

omit [DecidableEq I] in
theorem poly_mul (hp : Poly n p) (hq : Poly m q) : Poly (n+m) (fun x => p x * q x) := by
  induction hp with
  | term a ha =>
    induction hq with
    | term b hb =>
      rw [← mon_mul]
      exact .term _ (by simpa only [total,sum_add_distrib] using Nat.add_le_add ha hb)
    | add _ _ h₁ h₂ => simpa only [mul_add] using h₁.add h₂
    | scale c _ h => simpa only [mul_left_comm (mon a _) c] using h.scale c
  | add _ _ h₁ h₂ => simpa only [add_mul] using h₁.add h₂
  | scale c _ h => simpa only [mul_assoc] using h.scale c

omit [DecidableEq I] in
theorem poly_sum {α : Type} (s : Finset α) {p : α → Scalar I}
    (h : ∀ i ∈ s, Poly n (p i)) : Poly n (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using poly_const (I := I) n 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

omit [DecidableEq I] in
theorem poly_prod {α : Type} (s : Finset α) {p : α → Scalar I} {k : α → ℕ}
    (h : ∀ i ∈ s, Poly (k i) (p i)) : Poly (∑ i ∈ s, k i) (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty, sum_empty] using poly_const (I := I) 0 1
  | @insert a s ha ih =>
    simp only [prod_insert ha,sum_insert ha]
    exact poly_mul (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem poly_slack : Poly 1 (slack (I := I)) :=
  poly_sub (poly_const _ 1) (poly_sum univ (p := coord) (fun i _ => poly_coord i))

omit [DecidableEq I] in
theorem poly_zero_degree (hp : Poly 0 p) : p = fun _ => p 0 := by
  induction hp with
  | term a ha => rw [mon_zeroth a (Nat.eq_zero_of_le_zero ha)]
  | add _ _ h₁ h₂ => funext x; exact congrArg₂ (· + ·) (congrFun h₁ x) (congrFun h₂ x)
  | scale c _ h => funext x; exact congrArg (c * ·) (congrFun h x)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.exp_le
#print axioms Kasumi.Simplex.lower_degree
#print axioms Kasumi.Simplex.mon_mul
#print axioms Kasumi.Simplex.mon_axis
#print axioms Kasumi.Simplex.mon_lower
#print axioms Kasumi.Simplex.mon_origin
#print axioms Kasumi.Simplex.mon_zeroth
#print axioms Kasumi.Simplex.poly_const
#print axioms Kasumi.Simplex.poly_coord
#print axioms Kasumi.Simplex.poly_mono
#print axioms Kasumi.Simplex.poly_neg
#print axioms Kasumi.Simplex.poly_sub
#print axioms Kasumi.Simplex.poly_mul
#print axioms Kasumi.Simplex.poly_sum
#print axioms Kasumi.Simplex.poly_prod
#print axioms Kasumi.Simplex.poly_slack
#print axioms Kasumi.Simplex.poly_zero_degree
