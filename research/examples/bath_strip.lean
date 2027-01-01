import bath_data
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {v F : Field} {s t x y h : ℝ}

theorem ray_slice (hv : Box 0 1 1 v) (hs : s ∈ slab) (hx : x ∈ slab)
    (hs' : s+h ≤ 1) (hx' : x+h ≤ 1) :
    ContinuousOn (fun r => v (s+r) (x+r)) (Icc 0 h) :=
  hv.comp ((continuousOn_const.add continuousOn_id).prodMk
    (continuousOn_const.add continuousOn_id)) fun _ hr =>
    ⟨⟨add_nonneg hs.1 hr.1,(add_le_add_left hr.2 _).trans hs'⟩,
     ⟨add_nonneg hx.1 hr.1,(add_le_add_left hr.2 _).trans hx'⟩⟩

theorem ray_rate (hf : Box 0 1 1 F) (ha : Along v F)
    (hs : s ∈ slab) (hx : x ∈ slab) (hh : h ∈ slab) (hs' : s+h ≤ 1) (hx' : x+h ≤ 1)
    {z : ℝ} (hz : z ∈ Ioo 0 h) :
    HasDerivAt (fun r => v (s+r) (x+r)) (F (s+z) (x+z)) z := by
  have hc := ray_slice hf hs hx hs' hx'
  have he := Icc_mem_nhds hz.1 hz.2
  have hi := (hc.mono (Icc_subset_Icc_right hz.2.le)).intervalIntegrable_of_Icc
    (μ := volume) hz.1.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo z hz)
    (hc.continuousAt he)
  apply (hd.const_add (v s x)).congr_of_eventuallyEq
  filter_upwards [he] with a hₐ
  exact (sub_eq_iff_eq_add'.mp (ha s hs x hx a ⟨hₐ.1,hₐ.2.trans hh.2⟩
    ((add_le_add_left hₐ.2 _).trans hs') ((add_le_add_left hₐ.2 _).trans hx')))

theorem along_square (hv : Box 0 1 1 v) (hf : Box 0 1 1 F) (ha : Along v F) :
    Along (fun t x => (v t x)^2/2) (fun t x => v t x*F t x) := by
  intro s hs x hx h hh hs' hx'
  have hv' := ray_slice hv hs hx hs' hx'
  have hf' := ray_slice hf hs hx hs' hx'
  have he : (∫ r in (0:ℝ)..h, v (s+r) (x+r)*F (s+r) (x+r)) =
      (v (s+h) (x+h))^2/2 - (v (s+0) (x+0))^2/2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.1
      ((hv'.pow 2).div_const 2) _ ((hv'.mul hf').intervalIntegrable_of_Icc hh.1)
    intro r hr
    apply (((ray_rate hf ha hs hx hh hs' hx' hr).pow 2).div_const 2).congr_deriv
    norm_num
    ring
  simpa only [add_zero] using he.symm

/-- Source in the sheared rectangle, zero outside a characteristic's
actual residence in the unit layer. -/
def raySource (F : Field) (r y : ℝ) :=
  (Ioc (0:ℝ) 1).indicator (F r) (r+y)

theorem ray_swap (hf : Box 0 1 1 F) (ht : t ∈ slab) :
    (∫ r in (0:ℝ)..t, ∫ y in (-t)..1, raySource F r y) =
      ∫ y in (-t)..1, ∫ r in (0:ℝ)..t, raySource F r y := by
  have hl : -t ≤ 1 := by linarith only [ht.1]
  simp only [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le ht.1]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  let inside := (fun p : ℝ × ℝ => p.1+p.2) ⁻¹' Ioc 0 1
  have hm : MeasurableSet inside :=
    measurableSet_Ioc.preimage (continuous_fst.add continuous_snd).measurable
  let clamp := fun p : ℝ × ℝ => min 1 (max 0 (p.1+p.2))
  have hc : Continuous clamp :=
    continuous_const.min (continuous_const.max (continuous_fst.add continuous_snd))
  let K := Icc (0:ℝ) t ×ˢ Icc (-t) 1
  let f := fun p : ℝ × ℝ => F p.1 (clamp p)
  have hk : ContinuousOn f K :=
    hf.comp (continuousOn_fst.prodMk hc.continuousOn) fun p hp =>
      ⟨⟨hp.1.1,hp.1.2.trans ht.2⟩,le_min zero_le_one (le_max_left 0 _),min_le_left 1 _⟩
  have he : Function.uncurry (raySource F) = inside.indicator f := by
    funext p
    by_cases h : p.1+p.2 ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem (show p ∈ inside from h)]
      simp [Function.uncurry,raySource,h,f,clamp,max_eq_right h.1.le,min_eq_right h.2]
    · rw [indicator_of_not_mem (show p ∉ inside from h)]
      simp [Function.uncurry,raySource,h]
  rw [he]
  exact ((hk.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hm).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem ray_horizontal (F : Field) {r : ℝ} (hr : r ∈ Icc 0 t) :
    (∫ y in (-t)..1, raySource F r y) = ∫ x in (0:ℝ)..1, F r x := by
  unfold raySource
  have h₀ : r + -t ≤ 0 := by linarith only [hr.2]
  have h₁ : 1 ≤ r+1 := by linarith only [hr.1]
  rw [intervalIntegral.integral_comp_add_left _ r,
    intervalIntegral.integral_of_le (h₀.trans (zero_le_one.trans h₁)),
    setIntegral_indicator measurableSet_Ioc,Ioc_inter_Ioc,max_eq_right h₀,min_eq_right h₁,
    intervalIntegral.integral_of_le zero_le_one]

def enter (y : ℝ) := max 0 (-y)
def leave (t y : ℝ) := min t (1-y)

theorem residence (ht : t ∈ slab) (hy : y ∈ Icc (-t) 1) :
    enter y ∈ slab ∧ enter y + y ∈ slab ∧ leave t y ∈ slab ∧ leave t y + y ∈ slab ∧
    enter y ≤ leave t y := by
  have he : enter y ≤ leave t y :=
    max_le (le_min ht.1 (sub_nonneg.mpr hy.2))
      (le_min (by linarith only [hy.1]) (by linarith))
  have h₁ : 0 ≤ enter y := le_max_left _ _
  have h₂ : 0 ≤ enter y + y := neg_le_iff_add_nonneg.mp (le_max_right _ _)
  have h₃ : leave t y ≤ 1 := (min_le_left _ _).trans ht.2
  have h₄ : leave t y + y ≤ 1 := le_sub_iff_add_le.mp (min_le_right _ _)
  exact ⟨⟨h₁,he.trans h₃⟩,⟨h₂,(add_le_add_right he y).trans h₄⟩,
    ⟨h₁.trans he,h₃⟩,⟨h₂.trans (add_le_add_right he y),h₄⟩,he⟩

theorem ray_vertical (ha : Along v F) (ht : t ∈ slab) (hy : y ∈ Icc (-t) 1) :
    (∫ r in (0:ℝ)..t, raySource F r y) =
      v (leave t y) (leave t y+y) - v (enter y) (enter y+y) := by
  have hm : (fun r => raySource F r y) =
      (Ioc (-y) (1-y)).indicator (fun r => F r (r+y)) := by
    funext r
    have hr : r+y ∈ Ioc (0:ℝ) 1 ↔ r ∈ Ioc (-y) (1-y) := by
      simp only [mem_Ioc,le_sub_iff_add_le,neg_lt_iff_pos_add]
    simp only [raySource,indicator,hr]
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := residence ht hy
  have hf := ha _ h₁ _ h₂ (leave t y - enter y)
    ⟨sub_nonneg.mpr he,by linarith only [h₁.1,h₃.2]⟩
    (by linarith only [h₃.2]) (by linarith only [h₄.2])
  rw [show enter y + y + (leave t y - enter y) = leave t y + y by ring,
      add_sub_cancel] at hf
  rw [hm,intervalIntegral.integral_of_le ht.1,setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc,← enter,← leave,← intervalIntegral.integral_of_le he,hf]
  have hg := intervalIntegral.integral_comp_add_left
    (a := 0) (b := leave t y-enter y) (fun r => F r (r+y)) (enter y)
  rw [add_zero,add_sub_cancel] at hg
  rw [← hg]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [show enter y+r+y = enter y+y+r by ring]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.ray_slice
#print axioms Kasumi.Bath.ray_rate
#print axioms Kasumi.Bath.along_square
#print axioms Kasumi.Bath.ray_swap
#print axioms Kasumi.Bath.ray_horizontal
#print axioms Kasumi.Bath.residence
#print axioms Kasumi.Bath.ray_vertical
