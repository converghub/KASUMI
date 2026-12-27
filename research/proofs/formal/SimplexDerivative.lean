import SimplexPolynomial

/-! Coordinate derivatives are actual real derivatives along coordinate lines.
These lemmas include mixed derivative symmetry for the polynomial class. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def axis (x : Pt I) (i : I) (t : ℝ) : Pt I := fun j => if j = i then x j + t else x j

def D (i : I) (p : Scalar I) (x : Pt I) := deriv (fun t => p (axis x i t)) (0 : ℝ)

def HasD (i : I) (p : Scalar I) (b : ℝ) (x : Pt I) :=
  HasDerivAt (fun t => p (axis x i t)) b (0 : ℝ)

def Regular (p : Scalar I) := ∀ i x, HasD i p (D i p x) x

variable {n m : ℕ} {i j : I} {p q : Scalar I} {x : Pt I} {b c : ℝ}

omit [Fintype I] in
theorem axis_zero (x : Pt I) (i : I) : axis x i 0 = x := by funext j; simp [axis]

namespace HasD

omit [Fintype I] in
theorem der (h : HasD i p b x) : D i p x = b := HasDerivAt.deriv h

omit [Fintype I] in
theorem plus (hp : HasD i p b x) (hq : HasD i q c x) :
    HasD i (fun y => p y + q y) (b+c) x := HasDerivAt.add hp hq

omit [Fintype I] in
theorem minus (hp : HasD i p b x) (hq : HasD i q c x) :
    HasD i (fun y => p y - q y) (b-c) x := HasDerivAt.sub hp hq

omit [Fintype I] in
theorem smul (hp : HasD i p b x) (t : ℝ) :
    HasD i (fun y => t * p y) (t*b) x := HasDerivAt.const_mul t hp

omit [Fintype I] in
theorem times (hp : HasD i p b x) (hq : HasD i q c x) :
    HasD i (fun y => p y * q y) (b * q x + p x * c) x := by
  simpa only [axis_zero] using HasDerivAt.mul hp hq

end HasD

omit [Fintype I] in
theorem hasD_sum {α : Type} (s : Finset α) {p : α → Scalar I} {b : α → ℝ}
    (h : ∀ j ∈ s, HasD i (p j) (b j) x) :
    HasD i (fun y => ∑ j ∈ s, p j y) (∑ j ∈ s, b j) x :=
  HasDerivAt.sum (A := fun j t => p j (axis x i t)) h

omit [Fintype I] in
theorem hasD_const (i : I) (c : ℝ) (x : Pt I) : HasD i (fun _ => c) 0 x :=
  hasDerivAt_const _ _

omit [Fintype I] in
theorem hasD_coord (i j : I) (x : Pt I) : HasD i (coord j) (if j = i then 1 else 0) x := by
  by_cases he : j = i
  · simpa [HasD,coord,axis,he] using (hasDerivAt_id' (0 : ℝ)).const_add (x i)
  · simpa [HasD,coord,axis,he] using hasDerivAt_const (0 : ℝ) (x j)

theorem hasD_mon (a : Power I) (i : I) (x : Pt I) :
    HasD i (mon a) ((a i : ℝ)*mon (lower a i) x) x := by
  have he : (fun t => mon a (axis x i t)) =
      fun t => (x i + t) ^ a i * ∏ j ∈ univ.erase i, x j ^ a j := by
    funext t
    rw [mon_axis a i]
    congr 1
    · simp [axis]
    · exact prod_congr rfl fun j hj => by simp [axis,(mem_erase.mp hj).1]
  unfold HasD
  rw [he, mon_lower, ← mul_assoc]
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (x i)).pow (a i)).mul_const
      (∏ j ∈ univ.erase i, x j ^ a j)

theorem D_mon (a : Power I) (i : I) :
    D i (mon a) = fun x => (a i : ℝ) * mon (lower a i) x :=
  funext fun x => (hasD_mon a i x).der

theorem regular (hp : Poly n p) : Regular p := by
  intro i x
  induction hp with
  | term a ha => rw [D_mon]; exact hasD_mon a i x
  | add _ _ h₁ h₂ => rw [(h₁.plus h₂).der]; exact h₁.plus h₂
  | scale c _ h => rw [(h.smul c).der]; exact h.smul c

theorem D_add (hp : Poly n p) (hq : Poly m q) (i : I) :
    D i (fun x => p x + q x) = fun x => D i p x + D i q x :=
  funext fun x => ((regular hp i x).plus (regular hq i x)).der

theorem D_sub (hp : Poly n p) (hq : Poly m q) (i : I) :
    D i (fun x => p x - q x) = fun x => D i p x - D i q x :=
  funext fun x => ((regular hp i x).minus (regular hq i x)).der

theorem D_scale (hp : Poly n p) (c : ℝ) (i : I) :
    D i (fun x => c * p x) = fun x => c * D i p x :=
  funext fun x => ((regular hp i x).smul c).der

theorem D_mul (hp : Poly n p) (hq : Poly m q) (i : I) :
    D i (fun x => p x * q x) = fun x => D i p x * q x + p x * D i q x :=
  funext fun x => ((regular hp i x).times (regular hq i x)).der

theorem D_sum {α : Type} (s : Finset α) {p : α → Scalar I}
    (hp : ∀ j ∈ s, Poly n (p j)) (i : I) :
    D i (fun y => ∑ j ∈ s, p j y) = fun x => ∑ j ∈ s, D i (p j) x :=
  funext fun x => (hasD_sum (p := p) (b := fun j => D i (p j) x) s
    (fun j hj => regular (hp j hj) i x)).der

theorem poly_D (hp : Poly n p) (i : I) : Poly (n-1) (D i p) := by
  induction hp with
  | term a ha =>
    rw [D_mon]
    by_cases hi : a i = 0
    · simpa [hi] using poly_const (I := I) (n-1) 0
    · have := lower_degree a i hi
      exact .scale _ (.term _ (by omega))
  | add h₁ h₂ h₃ h₄ => rw [D_add h₁ h₂]; exact .add h₃ h₄
  | scale c h ih => rw [D_scale h c]; exact .scale _ ih

theorem mixed_monomial (a : Power I) (i j : I) : D i (D j (mon a)) = D j (D i (mon a)) := by
  by_cases he : i = j
  · rw [he]
  · rw [D_mon a j,D_mon a i,
      D_scale (Poly.term (lower a j) le_rfl),D_scale (Poly.term (lower a i) le_rfl),
      D_mon,D_mon]
    have hx : lower (lower a j) i = lower (lower a i) j := by
      funext k
      by_cases hk : k = i
      · simp [hk,lower,he]
      · simp [lower,hk]
    rw [hx]
    funext x
    simp only [lower, if_neg he, if_neg (Ne.symm he)]
    ring

theorem mixed (hp : Poly n p) (i j : I) : D i (D j p) = D j (D i p) := by
  induction hp with
  | term a _ => exact mixed_monomial a i j
  | add h₁ h₂ h₃ h₄ =>
    rw [D_add h₁ h₂,D_add h₁ h₂,D_add (poly_D h₁ _) (poly_D h₂ _),
      D_add (poly_D h₁ _) (poly_D h₂ _),h₃,h₄]
  | scale c h ih =>
    rw [D_scale h,D_scale h,D_scale (poly_D h _),D_scale (poly_D h _),ih]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.axis_zero
#print axioms Kasumi.Simplex.HasD.der
#print axioms Kasumi.Simplex.HasD.plus
#print axioms Kasumi.Simplex.HasD.minus
#print axioms Kasumi.Simplex.HasD.smul
#print axioms Kasumi.Simplex.HasD.times
#print axioms Kasumi.Simplex.hasD_sum
#print axioms Kasumi.Simplex.hasD_const
#print axioms Kasumi.Simplex.hasD_coord
#print axioms Kasumi.Simplex.hasD_mon
#print axioms Kasumi.Simplex.D_mon
#print axioms Kasumi.Simplex.regular
#print axioms Kasumi.Simplex.D_add
#print axioms Kasumi.Simplex.D_sub
#print axioms Kasumi.Simplex.D_scale
#print axioms Kasumi.Simplex.D_mul
#print axioms Kasumi.Simplex.D_sum
#print axioms Kasumi.Simplex.poly_D
#print axioms Kasumi.Simplex.mixed_monomial
#print axioms Kasumi.Simplex.mixed
