import medium_vf_shock_flux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Set Filter
open scoped Topology NNReal

/-! Invert the material travel time on the entire shock-normal line. -/

def position (M κ r : ℝ) := ∫ s in (0:ℝ)..r, M * vol M κ s

variable {M κ : ℝ} (hM : 1 < M) (hκ : 0 < κ)

include hM hκ

theorem position_rate (r : ℝ) : HasDerivAt (position M κ) (M*vol M κ r) r := by
  have hc : Continuous (fun s => M * vol M κ s) := continuous_iff_continuousAt.mpr
    (fun s => ((vol_rate hM hκ s).const_mul M).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem position_gap {s r : ℝ} (hs : s ≤ r) :
    M*down M*(r-s) ≤ position M κ r - position M κ s := by
  let f := fun t => position M κ t - M*down M*t
  have hd (t) : HasDerivAt f (M*vol M κ t - M*down M*1) t :=
    (position_rate hM hκ t).sub ((hasDerivAt_id' t).const_mul (M*down M))
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => by
      rw [(hd t).deriv, mul_one]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (vol_bounds hM κ t).1.le
        (one_pos.trans hM).le))
  have hh := hm hs
  unfold f at hh
  linarith only [hh]

theorem position_bijective :
    StrictMono (position M κ) ∧ Function.Surjective (position M κ) := by
  have hp := one_pos.trans hM
  have h0 := mul_pos hp (down_pos hM)
  have hc : Continuous (position M κ) :=
    continuous_iff_continuousAt.mpr (fun t => (position_rate hM hκ t).continuousAt)
  refine ⟨strictMono_of_deriv_pos (fun t => by
    rw [(position_rate hM hκ t).deriv]
    exact mul_pos hp (vol_pos hM κ t)),?_⟩
  intro x
  let b := |x| / (M*down M)
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) h0.le
  have h1 := position_gap hM hκ (neg_nonpos.mpr hb)
  have h2 := position_gap hM hκ hb
  have he : M*down M*b = |x| := mul_div_cancel₀ _ h0.ne'
  have he0 : position M κ 0 = 0 := intervalIntegral.integral_same
  have hr : x ∈ Icc (position M κ (-b)) (position M κ b) := by
    constructor <;> linarith only [h1,h2,he,he0,neg_le_abs x,le_abs_self x]
  obtain ⟨r,_,hy⟩ := intermediate_value_Icc ((neg_nonpos.mpr hb).trans hb) hc.continuousOn hr
  exact ⟨r,hy⟩

def chart (hM : 1 < M) (hκ : 0 < κ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (position M κ)
    (position_bijective hM hκ).1 (position_bijective hM hκ).2

def travel (hM : 1 < M) (hκ : 0 < κ) : ℝ → ℝ := (chart hM hκ).symm

theorem travel_at (r : ℝ) : travel hM hκ (position M κ r) = r :=
  (chart hM hκ).symm_apply_apply r

theorem position_at (x : ℝ) : position M κ (travel hM hκ x) = x :=
  (chart hM hκ).apply_symm_apply x

theorem travel_rate (x : ℝ) :
    HasDerivAt (travel hM hκ) (M*vol M κ (travel hM hκ x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse (chart hM hκ).symm.continuous.continuousAt
    (position_rate hM hκ _) (mul_pos (one_pos.trans hM) (vol_pos hM κ _)).ne'
    (Eventually.of_forall (position_at hM hκ))

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.position_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.position_gap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.position_bijective
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.travel_at
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.position_at
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.travel_rate
