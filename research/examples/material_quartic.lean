import material_support

/-! Support in deformation and volume for the homogeneous fourth-order
shear term. The pressure contribution is unchanged. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic

def quartic (k p : ℝ) (F : Mat) (j : ℝ) :=
  k*(contract F F * excess F j/3) + p/j^3

def quarticLinear (k p : ℝ) (F : Mat) (j : ℝ) (H : Mat) (δ : ℝ) :=
  k*((2*contract F F/3-j^2)*(2*contract F H) - 2*contract F F/(3*j)*δ) - p/j^6*δ

variable {k p j r : ℝ} {F G : Mat}

theorem quartic_pressure (p : ℝ) (hj : 0 < j) (hr : 0 < r) :
    p/r^3 - p/j^3 + p/j^6*(r^3-j^3) = p*(r^3-j^3)^2/(r^3*j^6) := by
  field_simp
  ring

/-- The scalar remainder of the quartic shear term is nonnegative on
the determinant domain. Expansion and compression use different squares. -/
theorem scalar_quartic {I L : ℝ} (hj : 0 < j) (hr : 0 < r)
    (hD : 0 ≤ I-3*j^2) (hE : 0 ≤ L-3*r^2) :
    0 ≤ L*(L-3*r^2)/3 - I*(I-3*j^2)/3 -
      ((2*I/3-j^2)*(L-I) - 2*I/(3*j)*(r^3-j^3)) := by
  rcases le_total j r with h | h
  · have hx := sub_nonneg.mpr h
    have he : L*(L-3*r^2)/3 - I*(I-3*j^2)/3 -
        ((2*I/3-j^2)*(L-I) - 2*I/(3*j)*(r^3-j^3)) =
        ((I-3*j^2)-(L-3*r^2)-3*j*(r-j))^2/3 + 2*(r-j)^3*(I-3*j^2)/(3*j)
        + 2*j*(r-j)^3 + (L-3*r^2)*(r-j)^2 := by
      field_simp
      ring
    rw [he]
    positivity
  · have hx := sub_nonneg.mpr h
    have he : L*(L-3*r^2)/3 - I*(I-3*j^2)/3 -
        ((2*I/3-j^2)*(L-I) - 2*I/(3*j)*(r^3-j^3)) =
        ((L-I)-3*(r-j)*(r+j)/2)^2/3 + (j-r)^3*(3*r+j)/4
        + (I-3*j^2)*(r-j)^2*(2*r+j)/(3*j) := by
      field_simp
      ring
    rw [he]
    positivity

/-- A one-sided support estimate retaining the full reference stiffness
and the exact pressure remainder. -/
theorem quartic_support (hk : 0 ≤ k) (hj : 0 < j) (hr : 0 < r)
    (hJ : j^3 = jac F) (hR : r^3 = jac G) :
    k*(2*contract F F/3-j^2)*contract (G-F) (G-F) + p*(r^3-j^3)^2/(r^3*j^6) ≤
    quartic k p G r - quartic k p F j - quarticLinear k p F j (G-F) (r^3-j^3) := by
  have hx := mul_nonneg hk (scalar_quartic hj hr (excess_nonneg hJ) (excess_nonneg hR))
  rw [← quartic_pressure p hj hr,← contract_remainder,quartic,quartic,quarticLinear]
  unfold excess
  linarith only [hx]

theorem quartic_lower (hk : 0 ≤ k) (hp : 0 ≤ p) (hj : 0 < j) (hr : 0 < r)
    (hJ : j^3 = jac F) (hR : r^3 = jac G) :
    k*j^2*contract (G-F) (G-F) ≤
    quartic k p G r - quartic k p F j - quarticLinear k p F j (G-F) (r^3-j^3) := by
  have hf : 0 ≤ p*(r^3-j^3)^2/(r^3*j^6) := by positivity
  apply le_trans _ (quartic_support hk hj hr hJ hR)
  refine le_trans ?_ (le_add_of_nonneg_right hf)
  apply mul_le_mul_of_nonneg_right _ (matrix_positive _)
  apply mul_le_mul_of_nonneg_left _ hk
  have hd := excess_nonneg hJ
  unfold excess at hd
  linarith only [hd]

theorem quartic_strong (hk : 0 ≤ k) (hp : 0 ≤ p) (hj : 0 < j) (hr : 0 < r)
    (hJ : j^3 = jac F) (hR : r^3 = jac G) :
    k*(r^2+j^2)*contract (G-F) (G-F) ≤
      quarticLinear k p G r (G-F) (r^3-j^3) - quarticLinear k p F j (G-F) (r^3-j^3) := by
  have ha := quartic_lower hk hp hj hr hJ hR
  have hb := quartic_lower hk hp hr hj hR hJ
  have he : quarticLinear k p G r (F-G) (j^3-r^3) =
      -quarticLinear k p G r (G-F) (r^3-j^3) := by
    have hh : contract G (F-G) = -contract G (G-F) := by
      rw [← neg_sub]
      simp only [contract,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [quarticLinear,quarticLinear,hh]
    ring
  have hh : contract (F-G) (F-G) = contract (G-F) (G-F) := by
    rw [← neg_sub]
    simp only [contract,Pi.neg_apply,neg_mul_neg]
  rw [he,hh] at hb
  linarith only [ha,hb]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.quartic_pressure
#print axioms Kasumi.FreeBoundary.Material.scalar_quartic
#print axioms Kasumi.FreeBoundary.Material.quartic_support
#print axioms Kasumi.FreeBoundary.Material.quartic_lower
#print axioms Kasumi.FreeBoundary.Material.quartic_strong
