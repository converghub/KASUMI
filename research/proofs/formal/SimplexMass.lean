import SimplexMeasures
import SimplexForceMoment

/-! A divergence defect enters the skew form with coefficient one half.
An exact polynomial identity and discrete positivity turn a pointwise
physical divergence tolerance into a bound in the mass norm. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {a m n : ℕ} {V : Volume I a} {v : Field I} {p q : Scalar I}

theorem integrate_nonnegative (hV : PositiveVolume V) (hp : ∀ x, Inside x → 0 ≤ p x) :
    0 ≤ integrate V p := by
  refine div_nonneg ?_ (fact_pos _).le
  by_contra! h
  let b : Scalar I := fun _ => -V.Q p
  have hb : V.Q b = -V.Q p := (volume_exact V (poly_const _ _)).trans (avg_const _)
  have he := hV (p+b) (fun x hx => add_pos_of_nonneg_of_pos (hp x hx) (neg_pos.mpr h))
  rw [map_add,hb,add_neg_cancel] at he
  exact lt_irrefl _ he

theorem graph_green [Nonempty I] (V : Volume I a) (R : Rule I m)
    (hv : ∀ i, Poly n (v i)) (ha : n-1 ≤ a) (hm : n ≤ m) :
    incidence (rate R v) = integrate V (divergence v) := by
  have h := flux_green R (fun i => poly_mono (hv i) hm)
  rw [integrate,volume_exact V (poly_mono (poly_divergence hv) ha),h]
  field_simp [fact_nonzero]

def defect (V : Volume I a) (v : Field I) (p q : Scalar I) :=
  integrate V (fun x => divergence v x * (p x * q x))

def mass (V : Volume I a) (Z p : Scalar I) :=
  integrate V (fun x => Z x * p x ^ 2)

theorem skew_defect [Nonempty I] (V : Volume I a) (R : Rule I m)
    (hv : ∀ i, Poly (Fintype.card I+1) (v i)) (hp : Poly 2 p) (hq : Poly 2 q)
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m) :
    2 * (skew V R v p q - integrate V (fun x => p x * advect v q x)) = defect V v p q := by
  rw [skew,flowTest,graph_green V R (poly_carry hv (poly_mul hp hq)) ha hm,
    carry_div hv (poly_mul hp hq),advect_product v hp hq,integrate_add,integrate_add V
      (fun x => p x * advect v q x) (fun x => q x * advect v p x),defect]
  ring

theorem two_by_two {A B D : ℝ} (h : ∀ s t : ℝ, 0 ≤ s^2*A + (2*s*t)*D + t^2*B) :
    D^2 ≤ A*B := by
  have ha := h 1 0
  norm_num at ha
  rcases ha.eq_or_lt with hz | hp
  · by_cases hd : D = 0
    · rw [← hz,hd,zero_pow (by decide),zero_mul]
    have he := h (-(B+1)/(2*D)) 1
    rw [← hz,show 2*(-(B+1)/(2*D))*1*D = -(B+1) by field_simp; ring] at he
    linarith
  · apply le_of_mul_le_mul_left _ hp
    linarith [h (-D) A]

theorem defect_kernel {Z D : ℝ} (h : |D| ≤ Z) (u v : ℝ) :
    0 ≤ Z * u^2 + 2*u*v*D + Z*v^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have h₁ := mul_nonneg (show 0 ≤ Z+D by linarith) (sq_nonneg (u+v))
  have h₂ := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (u-v))
  linarith

theorem mass_positive_form (hV : PositiveVolume V) {Z : Scalar I} {T : ℝ}
    (hd : ∀ x, Inside x → |divergence v x| ≤ T * Z x) (p q : Scalar I) (s t : ℝ) :
    0 ≤ s^2 * (T * mass V Z p) + (2*s*t)*defect V v p q + t^2 * (T * mass V Z q) := by
  unfold mass defect
  simp only [← integrate_scale,← integrate_add]
  apply integrate_nonnegative hV
  intro x hx
  linarith [defect_kernel (hd x hx) (s*p x) (t*q x)]

theorem skew_mass_bound [Nonempty I] (hV : PositiveVolume V) (R : Rule I m)
    (hv : ∀ i, Poly (Fintype.card I+1) (v i)) (hp : Poly 2 p) (hq : Poly 2 q)
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m)
    {Z : Scalar I} {T : ℝ} (hd : ∀ x, Inside x → |divergence v x| ≤ T * Z x) :
    (2 * (skew V R v p q - integrate V (fun x => p x * advect v q x)))^2 ≤
      T^2 * mass V Z p * mass V Z q := by
  rw [skew_defect V R hv hp hq ha hm]
  exact (two_by_two (mass_positive_form hV hd p q)).trans_eq (by ring)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.integrate_nonnegative
#print axioms Kasumi.Simplex.graph_green
#print axioms Kasumi.Simplex.skew_defect
#print axioms Kasumi.Simplex.two_by_two
#print axioms Kasumi.Simplex.defect_kernel
#print axioms Kasumi.Simplex.mass_positive_form
#print axioms Kasumi.Simplex.skew_mass_bound
