import material_common
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A corrugation confined to the solid. All labels spaced by h see zero
displacement, yet the slope has constant nonzero magnitude almost everywhere
on the entire negative half-line. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set MeasureTheory Filter
open scoped Topology

def latticeDistance (r : ℝ) := |r - round r|

theorem lattice_lipschitz : LipschitzWith 1 latticeDistance := by
  have step (x y : ℝ) : latticeDistance x - latticeDistance y ≤ |x-y| := by
    unfold latticeDistance
    exact sub_le_iff_le_add.mpr ((round_le x (round y)).trans (abs_sub_le x y (round y)))
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rw [abs_le]
  have h := step y x
  rw [abs_sub_comm y x] at h
  exact ⟨by linarith,step x y⟩

def tent (h z : ℝ) := 4*h*latticeDistance (min z 0 / h)

theorem tent_continuous (h : ℝ) : Continuous (tent h) :=
  continuous_const.mul (lattice_lipschitz.continuous.comp
    ((continuous_id.min continuous_const).div_const h))

variable {h z : ℝ}

theorem tent_flat (h : ℝ) (hz : 0 ≤ z) : tent h z = 0 := by
  simp [tent,min_eq_right hz,latticeDistance]

theorem tent_grid (hh : 0 < h) (n : ℤ) : tent h (n*h) = 0 := by
  rcases le_total 0 ((n:ℝ)*h) with hz | hz
  · exact tent_flat h hz
  · simp [tent,min_eq_left hz,mul_div_cancel_right₀ _ hh.ne',latticeDistance]

theorem tent_bounds (hh : 0 < h) (z : ℝ) : 0 ≤ tent h z ∧ tent h z ≤ 2*h := by
  unfold tent latticeDistance
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) (by positivity : 0 ≤ 4*h)).trans_eq
    (by ring)

theorem tent_peak (hh : 0 < h) : tent h (-h/2) = 2*h := by
  have he : -h/2/h = -(2:ℝ)⁻¹ := by field_simp; ring
  rw [tent,min_eq_left (by linarith),he,latticeDistance,round_neg_two_inv]
  rw [Int.cast_zero,sub_zero,abs_neg,abs_of_pos (by positivity)]
  ring

theorem tent_branch (hh : 0 < h) (hz : z < 0) (n : ℤ)
    (hl : (n:ℝ) - 1/2 < z/h) (hr : z/h < (n:ℝ) + 1/2)
    (ho : z/h ≠ (n:ℝ)) :
    ∃ s : ℝ, HasDerivAt (tent h) s z ∧ (s = 4 ∨ s = -4) := by
  have ht : Continuous (fun y : ℝ => y/h) := continuous_id.div_const h
  have he : tent h =ᶠ[𝓝 z] fun y => 4*h*|y/h - (n:ℝ)| := by
    filter_upwards [gt_mem_nhds hz,ht.continuousAt.eventually (lt_mem_nhds hl),
      ht.continuousAt.eventually (gt_mem_nhds hr)] with y hy hy' hy''
    have hn : round (y/h) = n := by
      rw [round_eq,Int.floor_eq_iff]
      constructor <;> linarith
    rw [tent,min_eq_left hy.le,latticeDistance,hn]
  have hd := ((hasDerivAt_id' z).div_const h).sub_const (n:ℝ)
  rcases lt_or_gt_of_ne ho with h₀|h₀
  · refine ⟨-4,?_,Or.inr rfl⟩
    apply ((hd.neg.const_mul (4*h)).congr_deriv (show 4*h* -(1/h) = -4 by
      field_simp)).congr_of_eventuallyEq
    filter_upwards [he,ht.continuousAt.eventually (gt_mem_nhds h₀)] with y hy ha
    rw [hy,abs_of_neg (sub_neg.mpr ha)]
  · refine ⟨4,?_,Or.inl rfl⟩
    apply ((hd.const_mul (4*h)).congr_deriv (show 4*h*(1/h) = 4 by
      field_simp)).congr_of_eventuallyEq
    filter_upwards [he,ht.continuousAt.eventually (lt_mem_nhds h₀)] with y hy ha
    rw [hy,abs_of_pos (sub_pos.mpr ha)]

theorem tent_slopes (hh : 0 < h) :
    ∀ᵐ z : ℝ, z ≠ 0 ∧ ∃ s : ℝ, HasDerivAt (tent h) s z ∧
      (if z < 0 then s = 4 ∨ s = -4 else s = 0) := by
  have hne (a : ℝ) : ∀ᵐ z : ℝ, z ≠ a := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton (μ := volume) a)
  have hg : ∀ᵐ z : ℝ, ∀ n : ℤ, z ≠ (n:ℝ)*h := ae_all_iff.mpr fun _ => hne _
  have hm : ∀ᵐ z : ℝ, ∀ n : ℤ, z ≠ ((n:ℝ)-1/2)*h := ae_all_iff.mpr fun _ => hne _
  filter_upwards [hne 0,hg,hm] with z hz hg hm
  refine ⟨hz,?_⟩
  rcases lt_or_gt_of_ne hz with hs|hs
  · simp only [if_pos hs]
    let n := round (z/h)
    have hr : z/h < (n:ℝ) + 1/2 := by unfold n; linarith [sub_half_lt_round (z/h)]
    have hl : (n:ℝ) - 1/2 < z/h := by
      refine lt_of_le_of_ne ?_ (fun he => hm n ((div_eq_iff hh.ne').mp he.symm))
      have hc : (n:ℝ) ≤ z/h + 1/2 := round_le_add_half _
      linarith
    exact tent_branch hh hs n hl hr (fun he => hg n ((div_eq_iff hh.ne').mp he))
  · refine ⟨0,?_,by simp [hs.le]⟩
    apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with y hy using tent_flat h hy.le

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.lattice_lipschitz
#print axioms Kasumi.FreeBoundary.Material.tent_continuous
#print axioms Kasumi.FreeBoundary.Material.tent_flat
#print axioms Kasumi.FreeBoundary.Material.tent_grid
#print axioms Kasumi.FreeBoundary.Material.tent_bounds
#print axioms Kasumi.FreeBoundary.Material.tent_peak
#print axioms Kasumi.FreeBoundary.Material.tent_branch
#print axioms Kasumi.FreeBoundary.Material.tent_slopes
