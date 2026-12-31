import ImpactArcProfileRelative

/-! Transfer arbitrary absolute errors of the two means to relative error of
the phase weights. The transfer uses the same factor for either sign of curl. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable (p : Shape) (R r k : ℝ)

def fromMeans :=
  R*(1+R*r) + R*factor p*(Real.log (den p (left R)) - Real.log (base p R) + k)

def complementMeans :=
  R*(2+R) + R*factor p*(Real.log (den p (left R)) - Real.log (den p (1/2))) -
    fromMeans p R r k

variable {R r k} (hR : 0 < R)
include hR

theorem transfer {e : ℝ} (hr : |mean root-r| ≤ e)
    (hk : |mean (kernel (alpha p R) (beta p R))-k| ≤ e) :
    |reading (lower R) (sound p)-fromMeans p R r k| ≤ R*(R+1)*e := by
  let x := mean root-r
  let y := mean (kernel (alpha p R) (beta p R))-k
  have he : reading (lower R) (sound p)-fromMeans p R r k = R*(R*x + factor p*y) := by
    rw [lower_weight p hR,lowerWeight,lowerArea,fromMeans]
    unfold x y
    ring
  rw [he,abs_mul,abs_of_pos hR,mul_assoc R (R+1)]
  apply mul_le_mul_of_nonneg_left _ hR.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hR,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hr hR.le)
    (mul_le_mul (small_factor p).le hk (abs_nonneg _) zero_le_one)

theorem transfer_relative {b : ℕ} (hr : |mean root-r| ≤ 1/(48*2^b:ℝ))
    (hk : |mean (kernel (alpha p R) (beta p R))-k| ≤ 1/(48*2^b:ℝ)) :
    Relative b (reading (lower R) (sound p)) (fromMeans p R r k) ∧
    Relative b (reading (above R) (sound p)) (complementMeans p R r k) := by
  have he := transfer p hR hr hk
  rw [mul_one_div,←div_div] at he
  obtain ⟨hl,hg⟩ := margins p hR
  have hp : 0 < R*(R+1)/48 := by positivity
  refine ⟨⟨hp.trans_le hl,he.trans (div_le_div_of_nonneg_right hl (by positivity))⟩,
    hp.trans_le hg,?_⟩
  have hh : reading (above R) (sound p)-complementMeans p R r k =
      fromMeans p R r k - reading (lower R) (sound p) := by
    rw [partition hR (smooth p).continuous,full_weight p hR,complementMeans,
      sub_sub_sub_cancel_left]
  rw [hh,abs_sub_comm]
  exact he.trans (div_le_div_of_nonneg_right hg (by positivity))

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.transfer
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.transfer_relative
