import ImpactFluxSlope

/-! Both constants are sharp for each exponent separately. The upper endpoint corresponds only to limiting compression and is excluded on the physical branch. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}


def saturation (g : ℝ) := (g+1)/(g-1)

theorem saturation_gt (hg : 1 < g) : 1 < saturation g := by
  rw [saturation,one_lt_div (sub_pos.mpr hg)]
  linarith

theorem upper_value (hg : 1 < g) : normalized g (saturation g) = 3 := by
  have ht := sub_pos.mpr hg
  have hp := zero_lt_one.trans hg
  have hq : 0 < g+1 := by positivity
  have he : (g+1)-(g-1)*saturation g = 0 := by
    rw [saturation,mul_div_cancel₀ _ ht.ne',sub_self]
  rw [normalized,F,he,zero_mul,sub_zero,cubic,
    show saturation g-1 = 2/(g-1) by rw [saturation]; field_simp; ring,saturation]
  field_simp
  ring

theorem scale_continuous (g : ℝ) (hr : 1 < r) : ContinuousAt (normalized g) r := by
  have hp := zero_lt_one.trans hr
  exact continuousAt_const.mul ((first g hp).continuousAt.div (d_cubic r hp).continuousAt
    (cubic_pos r hr).ne')

theorem upper (hg : 1 < g) (hr : 1 < r) (hl : r < saturation g) : normalized g r < 3 :=
  (increasing hg hr (saturation_gt hg) hl).trans_eq (upper_value hg)

theorem range_eq (hg : 1 < g) : normalized g '' Ioo 1 (saturation g) = Ioo 1 3 := by
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨lower hg hz.1,upper hg hz.1 hz.2⟩
  intro hq
  have ha := saturation_gt hg
  have hs : ∀ᶠ a in 𝓝[>] (1:ℝ), 1 < a ∧ a < saturation g ∧ normalized g a < q := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
      (initial hg).eventually (gt_mem_nhds hq.1)] with x hx hx' h₁ using ⟨hx,hx',h₁⟩
  obtain ⟨a,ha₁,hb,hl⟩ := hs.exists
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hb.le
    (f:=normalized g) (fun x hx => (scale_continuous g (ha₁.trans_le hx.1)).continuousWithinAt)
    (show q ∈ Icc _ _ from ⟨hl.le,(upper_value hg).symm ▸ hq.2.le⟩)
  refine ⟨z,⟨ha₁.trans_le hz.1,hz.2.lt_of_ne ?_⟩,he⟩
  rintro rfl
  exact hq.2.ne (he.symm.trans (upper_value hg))

theorem bijection (hg : 1 < g) : BijOn (normalized g) (Ioo 1 (saturation g)) (Ioo 1 3) := by
  rw [←range_eq hg]
  exact ⟨mapsTo_image _ _,(increasing hg).injOn.mono Ioo_subset_Ioi_self,subset_rfl⟩

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.saturation_gt
#print axioms Kasumi.Impact.CubicFlux.upper_value
#print axioms Kasumi.Impact.CubicFlux.scale_continuous
#print axioms Kasumi.Impact.CubicFlux.upper
#print axioms Kasumi.Impact.CubicFlux.range_eq
#print axioms Kasumi.Impact.CubicFlux.bijection
