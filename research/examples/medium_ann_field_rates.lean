import medium_ann_field_box
import medium_acc_field_rates

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

def spiral : Wave.Profile := fun p => (Real.cos p.2*p.1+p.1^2/2)/8

theorem periodic_shear :
    ContDiff ℝ 1 spiral ∧ ∀ x θ, spiral (x,θ+2*Real.pi) = spiral (x,θ) := by
  constructor
  · exact ((contDiff_snd.cos.mul contDiff_fst).add ((contDiff_fst.pow 2).div_const 2)).div_const 8
  · intros
    simp only [spiral,Real.cos_add_two_pi]

def sampleU (u t x r θ : ℝ) := spiral (t^6*x*r*(1-u),θ)
def sampleD (u t x r θ : ℝ) := -6*t^4*x*r*((Real.cos θ+t^6*x*r*(1-u))/8)

theorem product_box {x y r s : ℝ} (hx : |x-y| ≤ 16/10^12) (hy : |x+y| ≤ 2)
    (hr : |r-s| ≤ 52/10^12) (hs : |r+s| ≤ 5) :
    |x*r-y*s| ≤ 92/10^12 ∧ |x*r+y*s| ≤ 6 := by
  have hp := (abs_add_le _ _).trans (add_le_add (bounded_product hx hs) (bounded_product hy hr))
  have hq := (abs_add_le _ _).trans (add_le_add (bounded_product hx hr) (bounded_product hy hs))
  rw [show (x-y)*(r+s)+(x+y)*(r-s) = 2*(x*r-y*s) by ring,abs_mul] at hp
  rw [show (x-y)*(r-s)+(x+y)*(r+s) = 2*(x*r+y*s) by ring,abs_mul] at hq
  norm_num at hp hq
  constructor <;> linarith

theorem radial_errors {x y r s u t : ℝ} (θ : ℝ) (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) 1)
    (hx : |x-y| ≤ 16/10^12) (hy : |x+y| ≤ 2)
    (hr : |r-s| ≤ 52/10^12) (hs : |r+s| ≤ 5) :
    |t^4*(5/4)*r^2/2-t^4*(5/4)*s^2/2| ≤ t^4*(163/10^12) ∧
    |sampleU u t x r θ-sampleU u t y s θ| ≤ t^6*(92/10^12)*(2+t^6*6)/16 ∧
    |sampleD u t x r θ-sampleD u t y s θ| ≤ 6*t^4*(92/10^12)*(1+t^6*6)/8 := by
  obtain ⟨hp,hq⟩ := product_box hx hy hr hs
  have hw : |1-u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hc := Real.abs_cos_le_one θ
  have ht₆ : |t^6| ≤ t^6 := (abs_of_pos (by positivity)).le
  have ht₄ : |t^4| ≤ t^4 := (abs_of_pos (by positivity)).le
  have hsum := bounded_product (bounded_product ht₆ hq) hw
  rw [mul_one] at hsum
  constructor
  · rw [show t^4*(5/4)*r^2/2-t^4*(5/4)*s^2/2 = t^4*(5/8*((r-s)*(r+s))) by ring]
    exact bounded_product ht₄ ((bounded_product (le_refl _) (bounded_product hr hs)).trans
      (by rw [abs_of_pos (by norm_num : (0:ℝ) < 5/8)]; norm_num))
  constructor
  · have hdiff := bounded_product (bounded_product ht₆ hp) hw
    rw [mul_one] at hdiff
    have hcos : |2*Real.cos θ| ≤ 2 := by rw [abs_mul]; norm_num; linarith
    have he := bounded_product hdiff ((abs_add_le _ _).trans (add_le_add hcos hsum))
    rw [show sampleU u t x r θ - sampleU u t y s θ =
        t^6*(x*r-y*s)*(1-u)*(2*Real.cos θ + t^6*(x*r+y*s)*(1-u))/16 by
        unfold sampleU spiral; dsimp only; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
    exact div_le_div_of_nonneg_right he (by norm_num)
  · have h6 : |(-6:ℝ)| ≤ 6 := by norm_num
    have he := bounded_product (bounded_product (bounded_product h6 ht₄) hp)
      ((abs_add_le _ _).trans (add_le_add hc hsum))
    rw [show sampleD u t x r θ - sampleD u t y s θ =
        -6*t^4*(x*r-y*s)*(Real.cos θ + t^6*(x*r+y*s)*(1-u))/8 by
        unfold sampleD; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact div_le_div_of_nonneg_right he (by norm_num)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.periodic_shear
#print axioms Kasumi.FreeBoundary.Medium.Annulus.product_box
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_errors
