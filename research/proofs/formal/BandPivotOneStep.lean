import BandPivotVisibility
import BandPivotExamples

/-! A single projected Krylov step suffices on this transverse mode
at and beyond the pole, for every right-hand side and positive margin.
The row can be chosen before either the load or the margin is known. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable (ha : 0<a) (hr : 0<r) (ht : 0≤t)
open Module FullKrylov

theorem triple_dimension : finrank ℝ Tri=3 := by simp [Tri,Module.finrank_prod]

include ha hr ht in
theorem one_step (hp : pole a r≤t) :
    (model a r t).uniformSolve columns (rows a r t) (base a ones) (preimage a r t) first 1 := by
  let P := model a r t
  have hs := layer_split hr ht a
  have hb := projected_base ha
  have he := projects_constant ha
  have hu := rigid_invertible (reference_injective ha) sum3 ones
  have hl := pinned_at a r t
  have hw := constant_preimage ha hr ht
  have hm : P.m (base a ones)≠0 := by
    change sum3 _ ≠ 0
    rw [reference_sum]; positivity
  have hα : 0<P.alpha := scaled_total_pos ha hr ht
  have hk : 0<first (preimage a r t) := by rw [pin_preimage]; exact one_pos
  have hB : 0<P.mass := total_pos ha ht r
  have hd : P.d≤0 := by
    rw [show P.d=denom a r t from d_eq _ _ _,←not_lt,(signs ha hr ht).1]
    exact not_lt.mpr hp
  exact nonpositive_gain hs hb he hu hl hw hm (physical_injective ha hr ht)
    (scale_injective ha hr ht) hd hα hk hB 1 triple_dimension.le

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.triple_dimension
#print axioms Kasumi.BandPivot.Layer.one_step
