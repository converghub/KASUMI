import bath_piston
import bath_shape
import bath_contact

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d e : Branch} {β t : ℝ} {q p : ℝ → ℝ} {u v : Flow}

theorem shift_size (hβ : β ∈ slab) (h : Piston d β q u) (ht : t ∈ slab) :
    shift q t ∈ Icc (0:ℝ) (t^2/16) := by
  have hc : Continuous (fun s : ℝ => s/8) := continuous_id.div_const _
  have he : (∫ s in (0:ℝ)..t, s/8) = t^2/16 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s^2/16)
      _ (hc.intervalIntegrable _ _)]
    · norm_num
    intro s _
    apply (((hasDerivAt_id' s).pow 2).div_const 16).congr_deriv
    norm_num
    ring
  rw [← he]
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun _ hx =>
    (cycle_range h ⟨hx.1,hx.2.trans ht.2⟩).1),?_⟩
  apply intervalIntegral.integral_mono_on ht.1 (h.cont.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)
  intro s hs
  have ha : s ∈ slab := ⟨hs.1,hs.2.trans ht.2⟩
  exact ((piston_bounds hβ h).1 s ha).2.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hs.1 (temp_range hβ h.rays ha).2.le)
      (by norm_num))

/-- A common prediction for both admissible branches incurs positive
error even after the pressure degree of freedom is solved exactly. -/
theorem contact_uncertainty (hβ : β ∈ slab) (h : Piston d β q u) (k : Piston e β p v)
    (ht : t ∈ Ioc (0:ℝ) (min 1 (8*(contactU e-contactU d)))) (y : ℝ) :
    0 < (contactU e-contactU d)*t/4 ∧
    (contactU e-contactU d)*t/4 ≤
      max |y-axis e (shift p t) t 0| |y-axis d (shift q t) t 0| := by
  have hs : t ∈ slab := ⟨ht.1.le,ht.2.trans (min_le_left _ _)⟩
  have hm := ht.2.trans (min_le_right _ _)
  have hv : 0 < contactU e-contactU d := by linarith only [hm,ht.1]
  have hp := ht.1
  refine ⟨by positivity,le_trans ?_ (two_values y)⟩
  have hd := shift_size hβ h hs
  have he := shift_size hβ k hs
  rw [(advanced_motion e v he.1 hs).2.2,(advanced_motion d u hd.1 hs).2.2,
    contact_trace e hs,contact_trace d hs]
  linarith only [he.1,hd.2,mul_le_mul_of_nonneg_right hm hs.1]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.shift_size
#print axioms Kasumi.Bath.contact_uncertainty
