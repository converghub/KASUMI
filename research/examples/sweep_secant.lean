import sweep_interval

noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {E : ι → Element} {x y : ℝ}

def tangent (E : ι → Element) (x : ℝ) := ∑ i, stress (E i) x
def secant (E : ι → Element) (x : ℝ) :=
  if x = 0 then tangent E 0 else (stored E x - stored E 0) / x

theorem patch_rate (hx : Safe E x) :
    HasDerivAt (stored E) (tangent E x) x :=
  HasDerivAt.sum (A := fun i => W (E i)) fun i _ => rate (hx i)

theorem patch_support (hx : Safe E x) (hy : Safe E y) :
    tangent E x * (y-x) ≤ stored E y - stored E x := by
  rw [tangent,stored,stored,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => support_line (hx i) (hy i)

theorem secant_work (E : ι → Element) (x : ℝ) :
    secant E x * x = stored E x - stored E 0 := by
  by_cases h : x = 0
  · simp [h]
  · rw [secant,if_neg h,div_mul_cancel₀ _ h]

theorem secant_continuous (hx : Safe E x) : ContinuousAt (secant E) x := by
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt,← nhdsNE_sup_pure]
    refine Tendsto.sup ?_ (tendsto_pure_nhds _ _)
    rw [show secant E 0 = tangent E 0 by simp [secant]]
    refine (hasDerivAt_iff_tendsto_slope.mp (patch_rate (safe_zero E))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    rw [slope_def_field,secant,if_neg hn,sub_zero]
  · have hc := ((patch_rate hx).continuousAt.sub
      (continuousAt_const (y := stored E 0))).div continuousAt_id h
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds h] with t ht
    simp only [secant,if_neg ht,Pi.div_apply,Pi.sub_apply,id_eq]

theorem secant_mono (hx : Safe E x) (hy : Safe E y) (hxy : x ≤ y) :
    secant E x ≤ secant E y := by
  have t := safe_zero E
  have work := secant_work E
  rcases hxy.eq_or_lt with rfl|h
  · exact le_rfl
  by_cases hn : x < 0
  · have ha : secant E x ≤ tangent E 0 := by
      apply le_of_mul_le_mul_right _ (neg_pos.mpr hn)
      linarith only [work x,patch_support t hx]
    rcases lt_trichotomy y 0 with hm|rfl|hp
    · have hb : tangent E y ≤ secant E y := by
        apply le_of_mul_le_mul_right _ (neg_pos.mpr hm)
        linarith only [work y,patch_support hy t]
      apply le_of_mul_le_mul_right _ (neg_pos.mpr hn)
      linarith only [work x,work y,patch_support hy hx,
        mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h.le)]
    · simpa [secant,hn.ne] using ha
    · refine ha.trans ?_
      apply le_of_mul_le_mul_right _ hp
      linarith only [work y,patch_support t hy]
  · have hb : secant E x ≤ tangent E x := by
      rcases (not_lt.mp hn).eq_or_lt with rfl|hp
      · simp [secant]
      apply le_of_mul_le_mul_right _ hp
      linarith only [work x,patch_support hx t]
    apply le_of_mul_le_mul_right _ (lt_of_le_of_lt (not_lt.mp hn) h)
    linarith only [work x,work y,patch_support hx hy,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h.le)]

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.patch_rate
#print axioms Kasumi.FreeBoundary.Material.Sweep.patch_support
#print axioms Kasumi.FreeBoundary.Material.Sweep.secant_work
#print axioms Kasumi.FreeBoundary.Material.Sweep.secant_continuous
#print axioms Kasumi.FreeBoundary.Material.Sweep.secant_mono
