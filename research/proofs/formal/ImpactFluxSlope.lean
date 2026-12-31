import ImpactFluxCubic

/-! Two transfers of monotonicity. The curvature ratio is the product of strictly increasing positive factors. No small jump expansion is needed for the strict inequalities. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}


theorem second_ratio (hg : 1 < g) :
    StrictMonoOn (fun x => Frr g x / bend x) (Ioi 1) := by
  intro a ha b hb hab
  dsimp only
  rw [transform ha,transform hb]
  have hp := zero_lt_one.trans (show 1 < a from ha)
  have hq := hp.trans hab
  have hm := inv_anti₀ hp hab.le
  have he := pow_le_pow_left₀ (inv_pos.mpr hq).le hm 2
  exact mul_lt_mul_of_pos_left
    (div_lt_div₀ (Real.rpow_lt_rpow hp.le hab (sub_pos.mpr hg))
      (add_le_add (add_le_add le_rfl hm) he) (Real.rpow_pos_of_pos hq _).le
      (by positivity)) (by positivity)

theorem comparison (hg : 1 < g) : StrictMonoOn (fun x => F g x / cubic x) (Ioi 1) := by
  have hz : cubic 1 = 0 := by simp [cubic]
  have hz' : slope 1 = 0 := by simp [slope]
  exact transfer (Shape.one g) hz (d:=Fr g) (fun _ hz => first g hz) d_cubic cubic_pos slope_pos
    (transfer (slope_one g) hz' (d:=Frr g) (fun _ hx => second hg hx)
      d_slope slope_pos bend_pos (second_ratio hg))

theorem increasing (hg : 1 < g) : StrictMonoOn (normalized g) (Ioi 1) :=
  fun _ ha _ hb hab => mul_lt_mul_of_pos_left (comparison hg ha hb hab) (by positivity)

theorem initial (hg : 1 < g) : Tendsto (normalized g) (𝓝[>] 1) (𝓝 1) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((weak_F hg).mul hi).const_mul (6/(g+1))
  have hp : 0 < g+1 := by positivity
  rw [show 6/(g+1)*((g+1)/6*1) = 1 by field_simp] at h
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [normalized,cubic,div_div_eq_mul_div,div_mul_eq_mul_div (F g z)]

theorem lower (hg : 1 < g) (hr : 1 < r) : 1 < normalized g r := by
  obtain ⟨z,hz,hu⟩ := exists_between hr
  apply lt_of_le_of_lt _ (increasing hg hz hr hu)
  apply le_of_tendsto (initial hg)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)]
    with t ht ht'
  exact (increasing hg ht hz ht').le

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.second_ratio
#print axioms Kasumi.Impact.CubicFlux.comparison
#print axioms Kasumi.Impact.CubicFlux.increasing
#print axioms Kasumi.Impact.CubicFlux.initial
#print axioms Kasumi.Impact.CubicFlux.lower
