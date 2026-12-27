import SimplexShape

/-! Each column of a quadratic element Jacobian is reproduced by affine
interpolation at the corners. The mixed products are indexed by words in
the vertex alphabet, one choice for each reference column. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Word (I : Type) := I → Side I
def weight (w : Word I) (x : Pt I) := ∏ i, bary (w i) x

omit [DecidableEq I] in
theorem bary_nonneg {x : Pt I} (hx : Inside x) (v : Side I) : 0 ≤ bary v x := by
  cases v with
  | none => exact hx.2
  | some i => exact hx.1 i

omit [DecidableEq I] in
theorem bary_sum (x : Pt I) : ∑ v : Side I, bary v x = 1 := by
  rw [Fintype.sum_option]
  simp [bary,slack,coord]

omit [DecidableEq I] in
theorem weight_nonneg {x : Pt I} (hx : Inside x) (w : Word I) : 0 ≤ weight w x :=
  prod_nonneg (fun i _ => bary_nonneg hx (w i))

theorem weight_sum (x : Pt I) : ∑ w : Word I, weight w x = 1 := by
  have h := Fintype.prod_sum (fun (_ : I) (v : Side I) => bary v x)
  simpa only [bary_sum,prod_const_one] using h.symm

theorem affine_term (a : Power I) (ha : total a ≤ 1) (x : Pt I) :
    mon a x = ∑ v, bary v x * mon a (knot v) := by
  by_cases h : total a = 0
  · simp only [mon_zeroth a h,mul_one,bary_sum]
  have hn : ∃ i, a i ≠ 0 := by
    exact not_forall.mp (fun hz => h (by simp [total,hz]))
  obtain ⟨i,hi⟩ := hn
  have hm : total (lower a i) = 0 := by have := lower_degree a i hi; omega
  have he : mon a = coord i := by
    funext y
    have ht := euler_term a i y
    have hx : a i = 1 := by have := exp_le a i; omega
    simpa [D_mon,mon_zeroth _ hm,hx,coord] using ht.symm
  rw [he]
  simp [coord,knot,bary]

theorem affine_corner {p : Scalar I} (hp : Poly 1 p) (x : Pt I) :
    p x = ∑ v, bary v x * p (knot v) := by
  induction hp with
  | term a ha => exact affine_term _ ha _
  | add _ _ h₁ h₂ => simp only [mul_add,sum_add_distrib,h₁,h₂]
  | scale s _ ih =>
    simp only [ih,mul_left_comm _ s,mul_sum]

theorem jac_corner {F : Field I} (hF : ∀ a, Poly 2 (F a)) (a i : I) (x : Pt I) :
    jac F a i x = ∑ v, bary v x * jac F a i (knot v) :=
  affine_corner (poly_jac hF a i) x

theorem mixed_product {F : Field I} (hF : ∀ a, Poly 2 (F a)) (r : I → I) (x : Pt I) :
    ∏ i, jac F (r i) i x = ∑ w : Word I, weight w x * ∏ i, jac F (r i) i (knot (w i)) := by
  calc
    _ = ∏ i, ∑ v, bary v x * jac F (r i) i (knot v) :=
          prod_congr rfl fun i _ => jac_corner hF _ _ _
    _ = _ := by
      rw [Fintype.prod_sum (fun i v => bary v x * jac F (r i) i (knot v))]
      simp only [weight,prod_mul_distrib]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.bary_nonneg
#print axioms Kasumi.Simplex.bary_sum
#print axioms Kasumi.Simplex.weight_nonneg
#print axioms Kasumi.Simplex.weight_sum
#print axioms Kasumi.Simplex.affine_term
#print axioms Kasumi.Simplex.affine_corner
#print axioms Kasumi.Simplex.jac_corner
#print axioms Kasumi.Simplex.mixed_product
