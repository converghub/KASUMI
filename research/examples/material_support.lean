import material_volume

/-! Support estimates in deformation and volume. The last argument of
supportLinear is an independent variation of J. On a rank-one line it is
the difference of the determinants. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic

def supportLinear (k p : ℝ) (F : Mat) (j : ℝ) (H : Mat) (δ : ℝ) :=
  k * (1 + 2*excess F j/3) * (2*contract F H - 2/j*δ) - p/j^6*δ

variable {k p j r : ℝ} {F G : Mat}

theorem contract_remainder (F G : Mat) :
    contract G G - contract F F - 2*contract F (G-F) = contract (G-F) (G-F) := by
  simp only [contract,Pi.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

theorem excess_remainder (hj : 0 < j) (F G : Mat) (r : ℝ) :
    excess G r - excess F j - (2*contract F (G-F) - 2/j*(r^3-j^3)) =
      contract (G-F) (G-F) + (r-j)^2 * (2*r+j)/j := by
  have he : -3*r^2 + 3*j^2 + 2/j*(r^3-j^3) = (r-j)^2 * (2*r+j)/j := by
    field_simp
    ring
  unfold excess
  rw [← he,← contract_remainder]
  ring

theorem support_remainder (k p : ℝ) (hj : 0 < j) (hr : 0 < r) (F G : Mat) :
    lifted k p G r - lifted k p F j - supportLinear k p F j (G-F) (r^3-j^3) =
      k * ((1 + 2*excess F j/3) * (contract (G-F) (G-F) + (r-j)^2 * (2*r+j)/j)
        + (excess G r - excess F j)^2/3) + p*(r^3-j^3)^2/(r^3*j^6) := by
  have he : p/r^3 - p/j^3 + p/j^6*(r^3-j^3) = p*(r^3-j^3)^2/(r^3*j^6) := by
    field_simp
    ring
  rw [← he,← excess_remainder hj F G r,lifted,lifted,supportLinear]
  ring

theorem support (hk : 0 ≤ k) (hj : 0 < j) (hr : 0 < r) (hJ : j^3 = jac F) :
    k*contract (G-F) (G-F) + p*(r^3-j^3)^2/(r^3*j^6) ≤
    lifted k p G r - lifted k p F j - supportLinear k p F j (G-F) (r^3-j^3) := by
  rw [support_remainder k p hj hr]
  have hd := excess_nonneg hJ
  have ha := matrix_positive (G-F)
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hk
  calc
    _ ≤ contract (G-F) (G-F) + (r-j)^2 * (2*r+j)/j :=
      le_add_of_nonneg_right (by positivity)
    _ ≤ (1 + 2*excess F j/3) * (contract (G-F) (G-F) + (r-j)^2 * (2*r+j)/j) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem strong_support (hk : 0 ≤ k) (hp : 0 ≤ p) (hj : 0 < j) (hr : 0 < r)
    (hJ : j^3 = jac F) (hR : r^3 = jac G) :
    2*k*contract (G-F) (G-F) ≤
      supportLinear k p G r (G-F) (r^3-j^3) - supportLinear k p F j (G-F) (r^3-j^3) := by
  have ha := support (p := p) (G := G) hk hj hr hJ
  have hb := support (p := p) (G := F) hk hr hj hR
  have he : supportLinear k p G r (F-G) (j^3-r^3) =
      -supportLinear k p G r (G-F) (r^3-j^3) := by
    have hh : contract G (F-G) = -contract G (G-F) := by
      rw [← neg_sub]
      simp only [contract,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [supportLinear,supportLinear,hh]
    ring
  have hh : contract (F-G) (F-G) = contract (G-F) (G-F) := by
    rw [← neg_sub]
    simp only [contract,Pi.neg_apply,neg_mul_neg]
  rw [he,hh] at hb
  have hf : 0 ≤ p*(r^3-j^3)^2/(r^3*j^6) := by positivity
  have hg : 0 ≤ p*(j^3-r^3)^2/(j^3*r^6) := by positivity
  linarith only [ha,hb,hf,hg]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.contract_remainder
#print axioms Kasumi.FreeBoundary.Material.excess_remainder
#print axioms Kasumi.FreeBoundary.Material.support_remainder
#print axioms Kasumi.FreeBoundary.Material.support
#print axioms Kasumi.FreeBoundary.Material.strong_support
