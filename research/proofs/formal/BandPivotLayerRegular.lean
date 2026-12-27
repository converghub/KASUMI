import BandPivotRegular
import BandPivotLayerSPD
import BandPivotLayerSplit
import BandPivotLayerTotals

/-! A failed scalar rule cannot be diagnosed from positive definiteness
of the original physical system. A positive margin always repairs it. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable (ha : 0<a) (hr : 0<r) (ht : 0≤t)

include ha ht in
theorem total_pos (r : ℝ) : 0<(model a r t).mass := by
  rw [mass_eq]; positivity

include ha hr ht in
theorem scaled_total_pos : 0<(model a r t).alpha := by
  have hc := scale_positive ha hr ht
  rw [alpha_eq]; positivity

include ha hr ht in
theorem shifted {γ : ℝ} (hg : 0<γ) :
    let P := model a r t
    0<P.pivot (P.shift γ) ∧ Function.Bijective (P.R columns (rows a r t) (P.shift γ)) := by
  have hB := total_pos ha ht r
  have hα := scaled_total_pos ha hr ht
  have hi := positive_shift (layer_split hr ht a) (projected_base ha)
    (projects_constant ha) (pinned_at a r t) (constant_preimage ha hr ht)
    (physical_injective ha hr ht) (scale_injective ha hr ht)
    (by rw [pin_preimage]; norm_num) hα hB hg
  exact ⟨(pivot_safe _ hα hB hg).2.2,hi,LinearMap.surjective_of_injective hi⟩

include ha hr ht in
theorem solve_shifted {γ : ℝ} (hg : 0<γ) (b : Tri) :
    let P := model a r t
    ∃ y, P.S (P.pressure columns (P.shift γ) b y)=b := by
  obtain ⟨hp,hb⟩ := shifted ha hr ht hg
  let P := model a r t
  obtain ⟨y,hy⟩ := hb.2 (P.rhs columns (rows a r t) (P.shift γ) b)
  refine ⟨y,solve_reduced (layer_split hr ht a) (projected_base ha) (projects_constant ha) hp.ne' ?_⟩
  rw [←sub_eq_zero,affine,hy,sub_self]

include ha hr in
theorem failed (hp : 0<t) (hd : denom a r t=0) :
    let P := model a r t
    P.m testLoad=0 ∧ ¬∃ c : ℝ,
      P.equilibrium testLoad c (state P.H columns testLoad 0-c•P.aux 0) := by
  have hz := (pivot_zero_shift a r t).trans hd
  refine ⟨test_balanced a r t,?_⟩
  rintro ⟨c,h⟩
  rw [obstruction hz,state,map_zero,sub_zero,test_balanced,test_output] at h
  have hneg : t*(r*ratio a r t)*(-3/(3+a))<0 :=
    mul_neg_of_pos_of_neg (mul_pos hp (scale_positive ha hr hp.le))
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact hneg.ne h.symm

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.total_pos
#print axioms Kasumi.BandPivot.Layer.scaled_total_pos
#print axioms Kasumi.BandPivot.Layer.shifted
#print axioms Kasumi.BandPivot.Layer.solve_shifted
#print axioms Kasumi.BandPivot.Layer.failed
