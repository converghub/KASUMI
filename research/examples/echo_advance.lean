import echo_reservoir
import echo_solid

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


variable {d : Program} {w : History} {c : Release.Branch} {β s t : ℝ} {u : Flow}

theorem driven_lower (hβ : β ∈ slab) (h : Experiment d c β w u) (ht : t ∈ slab) :
    d.gain * 0.00133*t^2 ≤ boost d w t := by
  have hk := temperature hβ h ht
  have hz : w ⟨t,ht⟩ ∈ slab := ⟨(mul_nonneg (by norm_num) ht.1).trans hk.1,
    hk.2.trans (by norm_num)⟩
  rw [boost,trial,show clipAt t = ⟨t,ht⟩ from Subtype.ext (unclip ht),unclip ht,unclip hz]
  linarith only [mul_le_mul_of_nonneg_left hk.1 (mul_nonneg d.enabled.1 ht.1)]

theorem sheet_lower (hβ : β ∈ slab) (h : Experiment d c β w u) (ht : t ∈ slab) :
    d.gain * 0.00133*t^3/3 ≤ sheetIntegral d w t := by
  let f := fun x : ℝ => d.gain * 0.00133*x^2
  have hf : Continuous f := by unfold f; fun_prop
  have hi := intervalIntegral.integral_mono_on ht.1 (hf.intervalIntegrable 0 t (μ := volume))
    ((boost_cont d w).intervalIntegrable _ _) (fun x hx => driven_lower hβ h ⟨hx.1,hx.2.trans ht.2⟩)
  have he : (∫ x in (0:ℝ)..t, f x) = d.gain * 0.00133*t^3/3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => d.gain * 0.00133*x^3/3) _ (hf.intervalIntegrable _ _)]
    · norm_num
    intro x _
    apply ((((hasDerivAt_id' x).pow 3).const_mul (d.gain*0.00133)).div_const 3).congr_deriv
    unfold f
    ring
  rwa [he] at hi

theorem additional (d : Program) (w : History) (t : ℝ) :
    primitive d.base t ≤ primitive (signal d w) t := by
  rw [sheet_primitive]
  refine le_add_of_nonneg_right ?_
  rcases le_total (t-lag) 0 with ht|ht
  · rw [sheet_zero d w ht]
  exact intervalIntegral.integral_nonneg ht (fun x _ => (boost_bounds d w x).1)

theorem earlier (d : Program) (w : History) {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
    foot (signal d w) n t ≤ foot d.base n t := by
  apply (clock_strict (signal d w) hn).le_iff_le.mp
  rw [clock_foot _ hn]
  exact (clock_foot d.base hn t).symm.le.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (additional d w _) hn))

theorem advanced_back (d : Program) (w : History) (t : ℝ) :
    back d.base t ≤ back (signal d w) t := by
  have hn : (0:ℝ) ≤ 2 := by norm_num
  have hs := clock_foot d.base hn t
  have ht := clock_foot (signal d w) hn t
  unfold clock at hs ht
  unfold back
  linarith only [hs,ht,earlier d w hn t]

theorem advanced_front (hβ : β ∈ slab) (h : Experiment d c β w u) :
    d.gain*0.000000011 ≤ front (signal d w) 1 - front d.base 1 := by
  let r := foot d.base 1 1
  let p := foot (signal d w) 1 1
  have h₁ : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  have hr : r ∈ slab := foot_mem d.base zero_le_one h₁
  have hh := intervalIntegral.integral_mono_on hr.1
    (d.base.cont.intervalIntegrable 0 r (μ := volume))
    (intervalIntegrable_const (c := (3:ℝ))) (fun x _ => d.top x)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hb : r + primitive d.base r = 1 := by
    simpa only [clock,one_mul] using clock_foot d.base zero_le_one 1
  have ha : p + primitive (signal d w) p = 1 := by
    simpa only [clock,one_mul] using clock_foot (signal d w) zero_le_one 1
  have hq : 0.05 ≤ r-lag := by
    change (∫ s in (0:ℝ)..r, d.base.a s) ≤ _ at hh
    unfold primitive at hb
    unfold lag
    linarith only [hb,hh]
  have hd := sheet_lower hβ h (show r-lag ∈ slab by unfold lag at hq ⊢; constructor <;>
    linarith only [hq,hr.2])
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 0.05) hq 3) d.enabled.1
  have he := (primitive_increment (signal d w)
    (show p ≤ r from earlier d w zero_le_one 1)).2
  rw [sheet_primitive d w r] at he
  change _ ≤ primitive (signal d w) p - primitive d.base r
  linarith only [hd,hg,hb,ha,he,d.enabled.1]

theorem surface_gain (hβ : β ∈ slab) (h : Experiment d c β w u) :
    d.gain*0.00000074 ≤ move (signal d w) 1 (1/2)-move d.base 1 (1/2) ∧
    d.gain*0.000014 ≤ move (signal d w) 1 0-move d.base 1 0 := by
  have h₁ : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  have hX (a : Signal) : 1/2 ≤ front a 1 := by linarith only [(front_window a h₁).1]
  have hn (a : Signal) := front_nonnegative a zero_le_one
  constructor
  · rw [move,move,min_eq_left (hX _),min_eq_left (hX _),travel,travel,sheet_primitive]
    have hz := sheet_lower hβ h (show 1-1/2-lag ∈ slab by norm_num [lag,slab])
    unfold offset
    unfold lag at hz ⊢
    linarith only [hz,advanced_back d w (1+1/2),d.enabled.1]
  · rw [move,move,min_eq_left (hn _),min_eq_left (hn _),travel,travel,sheet_primitive]
    have hz := sheet_lower hβ h (show 1-0-lag ∈ slab by norm_num [lag,slab])
    unfold offset
    unfold lag at hz ⊢
    simp only [sub_zero,add_zero,max_self] at hz ⊢
    linarith only [hz,advanced_back d w 1,d.enabled.1]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.driven_lower
#print axioms Kasumi.Echo.sheet_lower
#print axioms Kasumi.Echo.additional
#print axioms Kasumi.Echo.earlier
#print axioms Kasumi.Echo.advanced_back
#print axioms Kasumi.Echo.advanced_front
#print axioms Kasumi.Echo.surface_gain
