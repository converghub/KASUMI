import FanInvert

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

variable {η y : ℝ} (he : 0 ≤ η)

def capU (a : Range) (η : ℝ) := predictU a (upstream a.lo+2*η)
def widthU (a : Range) (η : ℝ) := capU a η-a.lo
def lowU (a : Range) (η y : ℝ) := predictU a (y-η)
def highU (a : Range) (η y : ℝ) := predictU a (y+η)
def midU (a : Range) (η y : ℝ) := (lowU a η y+highU a η y)/2
def feasibleU (a : Range) (η y : ℝ) := upstream a.lo ≤ y+η ∧ y-η ≤ upstream a.hi

theorem cap_valid (a : Range) (η : ℝ) : Admits a (capU a η) := predict_valid ..

theorem widthU_nonneg (a : Range) (η : ℝ) : 0 ≤ widthU a η :=
  sub_nonneg.mpr (cap_valid a η).1

include he
theorem cap_value (a : Range) :
    upstream (capU a η)=min (upstream a.hi) (upstream a.lo+2*η) := by
  rw [capU,predict_back,nearestU,max_eq_right (le_min
    (up_order (lower_admits a) (upper_admits a) a.valid) (by linarith))]

theorem cap_formula (a : Range) :
    capU a η=min a.hi (invertU (upstream a.lo+2*η)) := by
  have hv : 0 < upstream a.lo+2*η := by linarith only [rho_pre a.strong,he]
  have hk := a.strong.trans_le a.valid
  apply upstream_strict.injOn (strong (cap_valid a η))
    (lt_min hk (invertU_gt hv))
  rw [cap_value he,show upstream (min a.hi (invertU (upstream a.lo+2*η))) =
    min (upstream a.hi) (upstream (invertU (upstream a.lo+2*η))) by
      rcases le_total a.hi (invertU (upstream a.lo+2*η)) with h|h
      · rw [min_eq_left h,min_eq_left ((upstream_le_iff hk (invertU_gt hv)).mpr h)]
      rw [min_eq_right h,min_eq_right ((upstream_le_iff (invertU_gt hv) hk).mpr h)],
    invertU_exact hv]

include hp hq hle in
theorem max_widthU (hh : upstream q-upstream p ≤ 2*η) : q-p ≤ widthU a η := by
  let r := a.lo+(q-p)
  have hr : Admits a r := ⟨le_add_of_nonneg_right (sub_nonneg.mpr hle),by
    unfold r; linarith only [hp.1,hq.2]⟩
  have hc := secant_order a.strong (strong hr) hp.1 (show r ≤ q by unfold r;linarith only [hp.1])
  have hv : upstream r-upstream a.lo ≤ upstream q-upstream p := by
    rw [(secant_id a.strong (strong hr)).1,(secant_id (strong hp) (strong hq)).1,
      show r-a.lo=q-p by unfold r;ring]
    exact mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hle)
  have hs : r ≤ capU a η := by
    rw [←upstream_le_iff (strong hr) (strong (cap_valid a η)),cap_value he]
    exact le_min (up_order hr (upper_admits a) hr.2) (by linarith only [hv,hh])
  unfold r at hs
  unfold widthU
  linarith

theorem interval_order (a : Range) (y : ℝ) : lowU a η y ≤ highU a η y :=
  predict_order a (by linarith : y-η ≤ y+η)

theorem mid_valid (a : Range) (y : ℝ) : Admits a (midU a η y) := by
  unfold midU lowU highU
  have h := interval_order he a y
  unfold lowU highU at h
  constructor <;> linarith only [h,(predict_valid a (y-η)).1,(predict_valid a (y+η)).2]

theorem interval_size (a : Range) (y : ℝ) :
    highU a η y-lowU a η y ≤ widthU a η := by
  apply max_widthU (predict_valid a _) (predict_valid a _) (interval_order he a y) he
  rw [predict_back,predict_back]
  unfold nearestU
  simp only [max_def,min_def]
  split_ifs <;> linarith

end Kasumi.Fan
#print axioms Kasumi.Fan.cap_valid
#print axioms Kasumi.Fan.widthU_nonneg
#print axioms Kasumi.Fan.cap_value
#print axioms Kasumi.Fan.cap_formula
#print axioms Kasumi.Fan.max_widthU
#print axioms Kasumi.Fan.interval_order
#print axioms Kasumi.Fan.mid_valid
#print axioms Kasumi.Fan.interval_size
