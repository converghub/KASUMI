import medium_acc_field_box

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Set Wave

/-- The same polynomial shear as the numerical sample, with any |z| ≤ 1. -/
def sampleShear : Profile := fun p => (p.2*p.1+p.1^2/2)/8

def labelAt (u t r : ℝ) := t^4*r*(1-u)
def crossAt (u t r z : ℝ) := sampleShear (labelAt u t r,z)
def curlAt (u t r z : ℝ) := -4*t^2*r*((z+labelAt u t r)/8)

theorem sample_slope (v z : ℝ) :
    deriv (fun s => sampleShear (s,z)) v = (z+v)/8 := by
  have h := hasDerivAt_id' v
  refine (((h.const_mul z).add ((h.pow 2).div_const 2)).div_const 8).deriv.trans ?_
  norm_num

theorem bounded_product {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem scaling {a A t : ℝ} (ha : |a| ≤ A) (ht : |t| ≤ 1) (n : ℕ) :
    |t^n*a| ≤ A := by
  have h : |t^n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ht
  simpa only [one_mul] using bounded_product h ha

theorem sampled_errors {u t r q : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : |t| ≤ 1)
    (hd : |r-q| ≤ 7/10^10) (hs : |r+q| ≤ 5) (z : ℝ) (hz : |z| ≤ 1) :
    |t^4*(5/4)*r^2/2 - t^4*(5/4)*q^2/2| ≤ 22/10^10 ∧
    |crossAt u t r z - crossAt u t q z| ≤ 4/10^10 ∧
    |curlAt u t r z - curlAt u t q z| ≤ 21/10^10 := by
  have hw : |1-u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hsq := bounded_product hd hs
  have h1 := scaling hsq ht 4
  have h2 := bounded_product (scaling hd ht 4) hw
  have h3 := bounded_product (scaling hs ht 4) hw
  have h4 := bounded_product h1 hw
  constructor
  · rw [show t^4*(5/4)*r^2/2 - t^4*(5/4)*q^2/2 = 5/8*(t^4*((r-q)*(r+q))) by ring]
    exact (bounded_product (le_refl _) h1).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<5/8)]; norm_num)
  constructor
  · have h5 := (abs_add_le (2*z) _).trans
      (add_le_add (bounded_product (le_refl _) hz) h3)
    have h6 := bounded_product h2 h5
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at h6
    unfold crossAt sampleShear labelAt
    dsimp only
    rw [show (z*(t^4*r*(1-u))+(t^4*r*(1-u))^2/2)/8 -
        (z*(t^4*q*(1-u))+(t^4*q*(1-u))^2/2)/8 =
        (t^4*(r-q)*(1-u))*(2*z+t^4*(r+q)*(1-u))/16 by ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith only [h6]
  · have h5 := (abs_add_le (z*(r-q)) _).trans (add_le_add (bounded_product hz hd) h4)
    have h6 := scaling h5 ht 2
    unfold curlAt labelAt
    rw [show -4*t^2*r*((z+t^4*r*(1-u))/8) - -4*t^2*q*((z+t^4*q*(1-u))/8) =
        -(t^2*(z*(r-q)+t^4*((r-q)*(r+q))*(1-u)))/2 by ring,abs_div,abs_neg,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h6]

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.sample_slope
#print axioms Kasumi.FreeBoundary.Medium.Driven.bounded_product
#print axioms Kasumi.FreeBoundary.Medium.Driven.scaling
#print axioms Kasumi.FreeBoundary.Medium.Driven.sampled_errors
