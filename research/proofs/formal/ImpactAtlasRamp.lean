import ImpactAtlasGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A one-sided approximate unit, identically zero on the cutting graph. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

def ramp (t : ℝ) := Real.smoothTransition (t-1)
def weight := deriv ramp

theorem ramp_smooth : ContDiff ℝ 1 ramp :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)

theorem weight_cont : Continuous weight := ramp_smooth.continuous_deriv le_rfl

theorem ramp_off {t : ℝ} (h : t ≤ 1) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem ramp_on {t : ℝ} (h : 2 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem weight_zero (x : ℝ) (h : x ∉ Icc (1 : ℝ) 2) : weight x = 0 := by
  rcases not_and_or.mp h with hl|hr
  · have he : ramp =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds (not_le.mp hl) : ∀ᶠ t in 𝓝 x, t < 1).mono fun _ ht => ramp_off ht.le
    exact he.deriv_eq.trans (deriv_const _ _)
  have he : ramp =ᶠ[𝓝 x] fun _ => 1 :=
    (lt_mem_nhds (not_le.mp hr) : ∀ᶠ t in 𝓝 x, 2 < t).mono fun _ ht => ramp_on ht.le
  exact he.deriv_eq.trans (deriv_const _ _)

theorem weight_integrable : Integrable weight volume :=
  weight_cont.integrable_of_hasCompactSupport (.intro isCompact_Icc weight_zero)

theorem weight_unit : (∫ t, weight t) = 1 := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero weight_zero,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    weight,intervalIntegral.integral_deriv_eq_sub
      (fun t _ => ramp_smooth.differentiable le_rfl t)
      (weight_cont.intervalIntegrable _ _),ramp_on le_rfl,ramp_off le_rfl,sub_zero]

def scale (n : ℕ) : ℝ := (n : ℝ) + 1
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_lim : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

variable (g : Graph) (s : ℝ) (n : ℕ)
def cut (x : X) := ramp (scale n * (s * level g x))
def kernel (x : X) := scale n * weight (scale n * (s * level g x))

theorem cut_range (x : X) : ‖cut g s n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,cut,ramp,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem cut_smooth : ContDiff ℝ 1 (cut g s n) :=
  ramp_smooth.comp (contDiff_const.mul (contDiff_const.mul (level_smooth g)))

theorem kernel_cont : Continuous (kernel g s n) :=
  continuous_const.mul (weight_cont.comp
    (continuous_const.mul (continuous_const.mul (level_smooth g).continuous)))

theorem cut_deriv (x : X) (k : Slot) :
    dx k (cut g s n) x = s * kernel g s n x * dx k (level g) x := by
  have h := ((along ((level_smooth g).differentiable le_rfl x) k).const_mul s).const_mul (scale n)
  have b := (ramp_smooth.differentiable le_rfl _).hasDerivAt.comp 0 h
  rw [(along ((cut_smooth g s n).differentiable le_rfl x) k).unique b,ray_zero]
  unfold kernel weight
  ring

theorem cut_limit (x : X) (b : ℝ) :
    Tendsto (fun n => cut g s n x * b) atTop
      (𝓝 ((side g s).indicator (fun _ => b) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : 0 < s * level g x
  · filter_upwards [(scale_lim.atTop_mul_const hx).eventually (eventually_ge_atTop 2)] with n hn
    rw [indicator_of_mem (show x ∈ side g s from hx),cut,ramp_on hn,one_mul]
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [indicator_of_not_mem (show x ∉ side g s from hx),cut,
      ramp_off ((mul_nonpos_of_nonneg_of_nonpos (scale_pos n).le (not_lt.mp hx)).trans
        zero_le_one),zero_mul]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.ramp_smooth
#print axioms Kasumi.Impact.Atlas.weight_cont
#print axioms Kasumi.Impact.Atlas.ramp_off
#print axioms Kasumi.Impact.Atlas.ramp_on
#print axioms Kasumi.Impact.Atlas.weight_zero
#print axioms Kasumi.Impact.Atlas.weight_integrable
#print axioms Kasumi.Impact.Atlas.weight_unit
#print axioms Kasumi.Impact.Atlas.scale_pos
#print axioms Kasumi.Impact.Atlas.scale_lim
#print axioms Kasumi.Impact.Atlas.cut_range
#print axioms Kasumi.Impact.Atlas.cut_smooth
#print axioms Kasumi.Impact.Atlas.kernel_cont
#print axioms Kasumi.Impact.Atlas.cut_deriv
#print axioms Kasumi.Impact.Atlas.cut_limit
