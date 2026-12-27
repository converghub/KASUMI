import BuriedSignal

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {u v p q z : ℝ}

theorem tangent (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ 1) :
    slope u ≤ secant u v ∧ secant u v ≤ slope v := by
  have h := hu.trans hv
  unfold slope secant
  constructor
  · linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hv)
      (sub_nonneg.mpr (hv.trans hw))) (show 0 ≤ 2*u+v by positivity)]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hv)
    (sub_nonneg.mpr hw)) (show 0 ≤ u+2*v by positivity)]

theorem monotone_slope (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ 1) :
    slope u ≤ slope v := (tangent hu hv hw).1.trans (tangent hu hv hw).2

def sensitivity (z : ℝ) := slope (shape z)
def offset (p w : ℝ) := probe p - w*(p-1)
def penalty (z w : ℝ) := max |w| |sensitivity z-w|

theorem lipschitz (hp : 1 ≤ p) (hq : p ≤ q) (hz : q ≤ z) (w : ℝ) :
    |offset q w-offset p w| ≤ penalty z w*|q-p| := by
  obtain ⟨hu,hh⟩ := shape_range hp
  have hv := ordered_shape hp hq
  have hw := ordered_shape (hp.trans hq) hz
  have h1 := (shape_range ((hp.trans hq).trans hz)).2.le
  have he : offset q w-offset p w = (secant (shape p) (shape q)-w)*(q-p) := by
    unfold offset
    linear_combination probe_difference hp hq
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hl : 0 ≤ slope (shape p) := by simpa [slope] using monotone_slope le_rfl hu hh.le
  have lo := (tangent hu hv (hw.trans h1)).1
  have hi := (tangent hu hv (hw.trans h1)).2.trans (monotone_slope (hu.trans hv) hw h1)
  apply abs_le.mpr
  unfold penalty sensitivity
  exact ⟨by linarith only [hl,lo,le_max_left |w| |slope (shape z)-w|,le_abs_self w],
    (sub_le_sub_right hi w).trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem sensitivity_range (hz : 1 ≤ z) : 0 ≤ sensitivity z ∧ sensitivity z ≤ 1 := by
  obtain ⟨h,k⟩ := shape_range hz
  constructor
  · simpa [sensitivity,slope] using monotone_slope le_rfl h k.le
  have ht := monotone_slope h k.le le_rfl
  norm_num [sensitivity,slope] at ht ⊢
  exact ht

theorem penalty_eq (hz : 1 ≤ z) (w : ℝ) :
    penalty z w = sensitivity z/2+|w-sensitivity z/2| := by
  have hr := radius (sensitivity z) 0 w
  simp only [worst,zero_sub,abs_neg,add_zero,sub_zero,abs_of_nonneg (sensitivity_range hz).1] at hr
  exact (max_comm _ _).trans hr

end Kasumi.Buried
#print axioms Kasumi.Buried.tangent
#print axioms Kasumi.Buried.monotone_slope
#print axioms Kasumi.Buried.lipschitz
#print axioms Kasumi.Buried.sensitivity_range
#print axioms Kasumi.Buried.penalty_eq
