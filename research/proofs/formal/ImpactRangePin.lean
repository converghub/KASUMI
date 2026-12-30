import ImpactRangeUnseen

/-! Exact interpolation, retaining all observed germs. The limit supplies a strict bracket and a finite scalar adjustment reaches the requested value exactly. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}


variable (b : Gate S) (n : ℕ) {t : ℝ}

def reweight (f : Profile) (ht : -1 < t) : Profile where
  u := fun y => f.u y + t*(f.u y*mask b n y)
  smooth := f.smooth.add (contDiff_const.mul (remaining_smooth b f n))
  pos := by
    intro y
    have hp := f.pos y
    have ha : 0 ≤ mask b n y := Real.smoothTransition.nonneg _
    have hu : mask b n y ≤ 1 := Real.smoothTransition.le_one _
    rcases le_or_gt 0 t with h|h
    · exact add_pos_of_pos_of_nonneg hp (mul_nonneg h (mul_nonneg hp.le ha))
    linarith only [mul_lt_mul_of_pos_right ht hp,
      mul_le_mul_of_nonpos_left (mul_le_of_le_one_right hp.le hu) h.le]

theorem reweight_preserves (ht : -1 < t) : Preserves (closure S) f (reweight b n f ht) := by
  intro z hz
  filter_upwards [near_sample b hz n] with y hy
  simp [reweight,hy]

theorem reweight_integral (hf : Integrable f.u μ) (ht : -1 < t) :
    Integrable (reweight b n f ht).u μ ∧
      (∫ x, (reweight b n f ht).u x ∂μ) = (∫ x, f.u x ∂μ) + t*remaining b μ f n := by
  have hg := (remaining_integrable b hf n).const_mul t
  exact ⟨hf.add hg,(integral_add hf hg).trans (by rw [integral_const_mul]; rfl)⟩

theorem pin (hf : Integrable f.u μ) (hm : 0 < μ (closure S)ᶜ)
    (hh : mass μ S f < h) :
    ∃ g : Profile, Preserves (closure S) f g ∧ Integrable g.u μ ∧ (∫ x, g.u x ∂μ) = h := by
  obtain ⟨b⟩ := gate S
  let a := ∫ x, f.u x ∂μ
  let m := ∫ x in (closure S)ᶜ, f.u x ∂μ
  have he : mass μ S f + m = a := finite_mass hf
  have hp : 0 < m := by linarith only [he,show mass μ S f < a from strict_mass hf hm]
  have ht : a-h < m := by linarith only [he,hh]
  obtain ⟨N,hN⟩ := ((remaining_limit b hf).eventually (lt_mem_nhds (max_lt hp ht))).exists
  have hd := (max_lt_iff.mp hN).1
  let t := (h-a)/(remaining b μ f N)
  have hs : -1 < t := (lt_div_iff₀ hd).mpr (by linarith only [(max_lt_iff.mp hN).2])
  obtain ⟨hu,hv⟩ := reweight_integral b N hf hs
  refine ⟨_,reweight_preserves b N hs,hu,hv.trans ?_⟩
  rw [show t = _ from rfl,div_mul_cancel₀ _ hd.ne']
  exact add_sub_cancel _ _

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.reweight_preserves
#print axioms Kasumi.Impact.Atlas.Realization.reweight_integral
#print axioms Kasumi.Impact.Atlas.Realization.pin
