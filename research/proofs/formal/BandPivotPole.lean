import BandPivotLayerTotals

/-! At each positive reference storage and density ratio there is
exactly one positive central storage at which elimination fails. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable (ha : 0<a) (hr : 0<r) (ht : 0≤t)

def slope (a r : ℝ) := 6*(3+a)+3*r*a*(4+a)
def intercept (a : ℝ) := 12*a*(3+a)
def discriminant (a r : ℝ) := (slope a r)^2+12*r*intercept a
def pole (a r : ℝ) := (slope a r+Real.sqrt (discriminant a r))/(6*r)
def numerator (a r t : ℝ) := -3*r*t^2+slope a r*t+intercept a

include ha hr ht in
theorem clear :
    denom a r t=numerator a r t/((3+a)*(6+r*t)) := by
  rw [denom,ratio,numerator,slope,intercept]
  field_simp
  ring

include ha in
theorem intercept_pos : 0 < intercept a := by
  rw [intercept]; positivity

include ha hr in
theorem pole_pos : 0<pole a r := by
  rw [pole,slope]; positivity

include ha hr in
theorem root :
    numerator a r (pole a r)=0 := by
  have hp : 0≤discriminant a r := by rw [discriminant,intercept]; positivity
  have he := Real.sq_sqrt hp
  rw [discriminant] at he
  rw [numerator,pole,discriminant]
  field_simp
  nlinarith only [he]

include ha hr ht in
theorem factorized :
    denom a r t=(pole a r-t)*
      ((3*r*t+intercept a/pole a r)/((3+a)*(6+r*t))) := by
  have hp := pole_pos ha hr
  have he := root ha hr
  rw [numerator] at he
  rw [clear ha hr ht,numerator,←mul_div_assoc]
  congr 1
  field_simp
  linear_combination t*he

include ha hr ht in
theorem multiplier :
    0<(3*r*t+intercept a/pole a r)/((3+a)*(6+r*t)) := by
  have hp := pole_pos ha hr
  have hq := intercept_pos ha
  positivity

include ha hr ht in
theorem signs : (0<denom a r t ↔ t<pole a r) ∧
    (denom a r t=0 ↔ t=pole a r) ∧ (denom a r t<0 ↔ pole a r<t) := by
  have hm := multiplier ha hr ht
  have negative {x y : ℝ} (hy : 0<y) : x*y<0 ↔ x<0 := by
    exact ⟨fun h => lt_of_not_ge fun hx => (not_le.mpr h) (mul_nonneg hx hy.le),
      fun h => mul_neg_of_neg_of_pos h hy⟩
  rw [factorized ha hr ht,mul_pos_iff_of_pos_right hm,mul_eq_zero,negative hm,
    sub_pos,sub_neg,sub_eq_zero]
  simp [hm.ne',eq_comm]

include ha hr in
theorem beyond_reference : a<pole a r := by
  apply (signs ha hr ha.le).1.mp
  rw [denom,sub_self,zero_div,mul_zero,sub_zero]
  positivity

include ha hr in
theorem unique_pole :
    ∃! t : ℝ, 0≤t ∧ (model a r t).pivot 0=0 := by
  have hp := (pole_pos ha hr).le
  refine ⟨pole a r,⟨hp,?_⟩,fun t h => ?_⟩
  · rw [pivot_zero_shift,(signs ha hr hp).2.1]
  exact (signs ha hr h.1).2.1.mp ((pivot_zero_shift a r t).symm.trans h.2)

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.clear
#print axioms Kasumi.BandPivot.Layer.intercept_pos
#print axioms Kasumi.BandPivot.Layer.pole_pos
#print axioms Kasumi.BandPivot.Layer.root
#print axioms Kasumi.BandPivot.Layer.factorized
#print axioms Kasumi.BandPivot.Layer.multiplier
#print axioms Kasumi.BandPivot.Layer.signs
#print axioms Kasumi.BandPivot.Layer.beyond_reference
#print axioms Kasumi.BandPivot.Layer.unique_pole
