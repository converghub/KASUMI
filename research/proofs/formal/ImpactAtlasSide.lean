import ImpactAtlasKernel
import ImpactAtlasTouch

/-! Resolve the actual adjacent region by a first derivative tie-break. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable (g p : Graph) (s : ℝ)

def look (y : Vec) :=
  if level p (face g y) = 0 then s * dx g.n (level p) (face g y)
  else level p (face g y)

theorem look_meas : Measurable (look g p s) := by
  have h : Continuous (fun y => level p (face g y)) := (level_smooth p).continuous.comp (face_cont g)
  exact Measurable.ite (isClosed_eq h continuous_const).measurableSet
    (continuous_const.mul ((normal_cont p g.n).comp (face_cont g))).measurable h.measurable

theorem step (y : Vec) :
    Tendsto (fun t => offset g y (s*t)) (𝓝[>] 0) (𝓝 (face g y)) := by
  have h : Continuous (fun t => offset g y (s*t)) :=
    (offset_cont g y).comp (continuous_const.mul continuous_id)
  simpa only [mul_zero,offset_zero] using (h.continuousWithinAt
    (x := (0:ℝ)) (s := Ioi 0)).tendsto

theorem step_deriv (y : Vec) :
    HasDerivAt (fun t => level p (offset g y (s*t)))
      (s * dx g.n (level p) (face g y)) 0 := by
  have hb := (hasDerivAt_id' (0:ℝ)).const_mul s
  rw [mul_one] at hb
  have hd := along ((level_smooth p).differentiable le_rfl (face g y)) g.n
  have hd' : HasDerivAt (fun t => level p (ray g.n (face g y) t))
      (dx g.n (level p) (face g y)) (s*0) := by rwa [mul_zero]
  simp only [offset_ray]
  rw [mul_comm]
  exact hd'.comp 0 hb

theorem sign_limit {F : ℝ → ℝ} (d : ℝ) (hd : d ≠ 0)
    (hl : Tendsto F (𝓝[>] 0) (𝓝 d)) :
    ∀ᶠ t in 𝓝[>] 0, (F t ≤ 0 ↔ d ≤ 0) ∧ F t ≠ 0 := by
  rcases lt_or_gt_of_ne hd with h|h
  · exact (hl.eventually_lt_const h).mono fun _ h' => ⟨iff_of_true h'.le h.le,h'.ne⟩
  exact (hl.eventually_const_lt h).mono fun _ h' =>
    ⟨iff_of_false (not_le.mpr h') (not_le.mpr h),h'.ne'⟩

theorem side_limit (hs : Sign s) :
    ∀ᵐ y ∂volume, ∀ᶠ t in 𝓝[>] 0,
      (level p (offset g y (s*t)) ≤ 0 ↔ look g p s y ≤ 0) ∧
        level p (offset g y (s*t)) ≠ 0 := by
  filter_upwards [touch g p] with y hy
  unfold look
  by_cases he : level p (face g y) = 0
  · rw [if_pos he]
    have hn := mul_ne_zero (show s ≠ 0 from by rcases hs with rfl|rfl <;> norm_num) (hy he)
    have hd := (step_deriv g p s y).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
    simp only [mul_zero,offset_zero,he,sub_zero,zero_add,smul_eq_mul] at hd
    filter_upwards [sign_limit _ hn hd,self_mem_nhdsWithin] with t ht ht'
    have hp : 0 < t := ht'
    refine ⟨?_,fun h => ht.2 (by rw [h,mul_zero])⟩
    have hle (a : ℝ) : t⁻¹ * a ≤ 0 ↔ a ≤ 0 := by
      exact ⟨fun h => le_of_not_gt (fun k => not_le.mpr (mul_pos (inv_pos.mpr hp) k) h),
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le⟩
    exact (hle _).symm.trans ht.1
  rw [if_neg he]
  exact sign_limit _ he (((level_smooth p).continuous.tendsto _).comp (step g s y))

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.look_meas
#print axioms Kasumi.Impact.Atlas.step
#print axioms Kasumi.Impact.Atlas.step_deriv
#print axioms Kasumi.Impact.Atlas.sign_limit
#print axioms Kasumi.Impact.Atlas.side_limit
