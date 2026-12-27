import FanWindow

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

def fitsU (a : Range) (η y p : ℝ) := Admits a p ∧ |y-upstream p| ≤ η

theorem necessaryU (h : fitsU a η y p) :
    feasibleU a η y ∧ p ∈ Icc (lowU a η y) (highU a η y) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [h₁,up_order (lower_admits a) h.1 h.1.1]
  · linarith only [h₂,up_order h.1 (upper_admits a) h.1.2]
  · exact (predict_order a (show y-η ≤ upstream p by linarith only [h₂])).trans_eq (predict_exact h.1)
  exact (predict_exact h.1).symm.trans_le (predict_order a (by linarith only [h₁] : upstream p ≤ y+η))

theorem sufficientU (hf : feasibleU a η y) (hx : p ∈ Icc (lowU a η y) (highU a η y)) :
    fitsU a η y p := by
  have hl : Admits a (lowU a η y) := predict_valid ..
  have hu : Admits a (highU a η y) := predict_valid ..
  have hv : Admits a p := ⟨hl.1.trans hx.1,hx.2.trans hu.2⟩
  have h₁ := up_order hl hv hx.1
  have h₂ := up_order hv hu hx.2
  rw [lowU,predict_back,nearestU,min_eq_right hf.2] at h₁
  rw [highU,predict_back,nearestU] at h₂
  have hh := (le_max_right _ _).trans h₁
  have hg := h₂.trans (max_le hf.1 (min_le_right _ _))
  exact ⟨hv,abs_le.mpr ⟨by linarith only [hg],by linarith only [hh]⟩⟩

theorem fits_iff :
    fitsU a η y p ↔ feasibleU a η y ∧ p ∈ Icc (lowU a η y) (highU a η y) :=
  ⟨necessaryU,fun h => sufficientU h.1 h.2⟩

theorem center_bound (h : fitsU a η y p) :
    |p-midU a η y| ≤ (highU a η y-lowU a η y)/2 := by
  obtain ⟨hl,hu⟩ := (necessaryU h).2
  unfold midU
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

include he
theorem measurable_iff : (∃ p, fitsU a η y p) ↔ feasibleU a η y :=
  ⟨fun ⟨_,h⟩ => (necessaryU h).1,
   fun h => ⟨_,sufficientU h (left_mem_Icc.mpr (interval_order he a y))⟩⟩

theorem near_cap (h : fitsU a η y p) : |p-midU a η y| ≤ widthU a η/2 :=
  (center_bound h).trans (div_le_div_of_nonneg_right (interval_size he a y) (by norm_num))

end Kasumi.Fan
#print axioms Kasumi.Fan.necessaryU
#print axioms Kasumi.Fan.sufficientU
#print axioms Kasumi.Fan.fits_iff
#print axioms Kasumi.Fan.center_bound
#print axioms Kasumi.Fan.measurable_iff
#print axioms Kasumi.Fan.near_cap
