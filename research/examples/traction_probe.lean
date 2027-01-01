import free_pde

/-! Transverse tests supported in a thin strip in the current coordinates.
The positive part is squared before differentiation. This removes both
corner terms while retaining a strictly positive slope on the central strip. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic

def cap (z : ℝ) : ℝ := z * max z 0

theorem cap_rate (z : ℝ) : HasDerivAt cap (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds h] with t ht
    simp [cap,max_eq_right ((show t < 0 from ht).le)]
  · simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => max t 0) := by fun_prop
    have hg := (show ContinuousWithinAt (fun t : ℝ => max t 0) {0}ᶜ 0 from
      hc.continuousWithinAt).tendsto
    simp only [max_self] at hg
    apply hg.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp [cap,smul_eq_mul,← mul_assoc,hn]
  · have hp := (hasDerivAt_id' z).mul (hasDerivAt_id' z)
    simp only [one_mul,mul_one] at hp
    rw [max_eq_left h.le,two_mul]
    apply hp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds h] with t ht
    simp [cap,max_eq_left ((show 0 < t from ht).le)]

def bump (δ y : ℝ) : ℝ := δ * cap (9 - (y/δ - 1)^2)

variable {δ y : ℝ}

theorem bump_rate (hd : 0 < δ) (y : ℝ) :
    HasDerivAt (bump δ) (4 * max (9 - (y/δ - 1)^2) 0 * (1 - y/δ)) y := by
  have hu := (((hasDerivAt_id' y).div_const δ).sub_const 1).pow 2
  have hv := (hu.const_sub 9)
  convert ((cap_rate _).comp y hv).const_mul δ using 1
  dsimp
  field_simp
  ring

theorem smooth (hd : 0 < δ) : ContDiff ℝ 1 (bump δ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (bump_rate hd y).differentiableAt,?_⟩
  rw [show deriv (bump δ) = fun y => 4 * max (9 - (y/δ - 1)^2) 0 * (1 - y/δ)
    from funext fun y => (bump_rate hd y).deriv]
  fun_prop

theorem amplitude (hd : 0 < δ) (y : ℝ) : |bump δ y| ≤ 81 * δ := by
  have hcap (z : ℝ) (hz : z ≤ 9) : |cap z| ≤ 81 := by
    rcases le_total z 0 with hn|hp
    · simp [cap,max_eq_right hn]
    · rw [cap,max_eq_left hp,abs_of_nonneg (mul_self_nonneg _)]
      nlinarith [mul_le_mul hz hz hp (by norm_num)]
  rw [bump,abs_mul,abs_of_pos hd,mul_comm]
  exact mul_le_mul_of_nonneg_right (hcap _ (sub_le_self _ (sq_nonneg _))) hd.le

theorem outside (hd : 0 < δ) (h : 4 * δ ≤ |y|) : bump δ y = 0 := by
  have hz : 9 - (y/δ - 1)^2 ≤ 0 := by
    rcases le_abs.mp h with hp|hn
    · have hs := (le_div_iff₀ hd).mpr hp
      nlinarith
    · have hs : y/δ ≤ -4 := (div_le_iff₀ hd).mpr (by linarith)
      nlinarith
  simp [bump,cap,max_eq_right hz]

theorem left (hd : 0 < δ) (h : y ≤ δ/2) : 0 ≤ deriv (bump δ) y := by
  rw [(bump_rate hd y).deriv]
  have hs : y/δ ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sub_nonneg.mpr hs)

theorem core (hd : 0 < δ) (hl : -δ ≤ y) (hr : y ≤ δ/2) :
    1 ≤ deriv (bump δ) y := by
  rw [(bump_rate hd y).deriv]
  have ha : -1 ≤ y/δ := (le_div_iff₀ hd).mpr (by linarith)
  have hb : y/δ ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have hc : 5 ≤ max (9 - (y/δ - 1)^2) 0 :=
    le_max_of_le_left (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)])
  have he : 1/2 ≤ 1 - y/δ := by linarith
  nlinarith [mul_le_mul hc he (by norm_num) (by linarith)]

/-- A trial field supported near a level surface of a scalar function.
The tangential direction may vary along the surface. -/
def layer (H : Vec → ℝ) (v : Vec → Vec) (δ : ℝ) (y : Vec) := bump δ (H y) • v y

def outer (H : Vec → ℝ) (v : Vec → Vec) (y : Vec) : Mat :=
  fun i j => v y i * fderiv ℝ H y (Pi.single j 1)

theorem layer_pair (H : Vec → ℝ) (v : Vec → Vec) (δ : ℝ) (a y : Vec) :
    pair a (layer H v δ y) = bump δ (H y) * pair a (v y) := by
  simp only [layer,pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {H : Vec → ℝ} {v : Vec → Vec}

theorem layer_smooth (hd : 0 < δ) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (layer H v δ) :=
  ((smooth hd).comp hH).smul hv

theorem layer_gradient (hd : 0 < δ) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v)
    (y : Vec) (i j : Axis) :
    spatial (layer H v δ) y i j = bump δ (H y) * spatial v y i j +
      deriv (bump δ) (H y) * outer H v y i j := by
  have hc := ((smooth hd).differentiable le_rfl (H y)).hasDerivAt.comp_hasFDerivAt y
    (hH.differentiable le_rfl y).hasFDerivAt
  have hg := hc.smul (hv.differentiable le_rfl y).hasFDerivAt
  unfold spatial outer
  rw [show layer H v δ = fun z => (bump δ ∘ H) z • v z from rfl,hg.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  ring

theorem layer_trace (hd : 0 < δ) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v)
    (y : Vec) (ht : trace (outer H v y) = 0) :
    trace (spatial (layer H v δ) y) = bump δ (H y) * trace (spatial v y) := by
  unfold trace at ht ⊢
  simp only [layer_gradient hd hH hv,Finset.sum_add_distrib,← Finset.mul_sum,ht,mul_zero,add_zero]

theorem layer_work (hd : 0 < δ) (hH : ContDiff ℝ 1 H) (hv : ContDiff ℝ 1 v)
    (F : Mat) (y : Vec) :
    work F (spatial (layer H v δ) y) = bump δ (H y) * work F (spatial v y) +
      deriv (bump δ) (H y) * work F (outer H v y) := by
  simp only [work,contract,layer_gradient hd hH hv,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.cap_rate
#print axioms Kasumi.FreeBoundary.Traction.bump_rate
#print axioms Kasumi.FreeBoundary.Traction.smooth
#print axioms Kasumi.FreeBoundary.Traction.amplitude
#print axioms Kasumi.FreeBoundary.Traction.outside
#print axioms Kasumi.FreeBoundary.Traction.left
#print axioms Kasumi.FreeBoundary.Traction.core
#print axioms Kasumi.FreeBoundary.Traction.layer_pair
#print axioms Kasumi.FreeBoundary.Traction.layer_smooth
#print axioms Kasumi.FreeBoundary.Traction.layer_gradient
#print axioms Kasumi.FreeBoundary.Traction.layer_trace
#print axioms Kasumi.FreeBoundary.Traction.layer_work
