import BandPivotLayer

/-! Direct check of the end-matched interface split. The pin is
computed from the two differences against the first layer. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable (ha : 0<a) (hr : 0<r) (ht : 0≤t)

theorem reference_sum (a : ℝ) : sum3 (base a ones)=3*a := by
  rw [base,constant]
  simp [sum3]; ring

include ha in
theorem reference_inverse (x : Tri) :
    base a (inversePin a x)=x-((x.1+(inversePin a x).2.1)/a)•base a ones := by
  rw [base,constant]
  have h₁ : 1+a≠0 := by positivity
  have h₃ : 3+a≠0 := by positivity
  ext <;> simp [path,inversePin] <;> field_simp <;> ring

include ha in
theorem projected_base :
    Base (base a) (inversePin a) sum3 (base a ones) := by
  intro x
  rw [reference_inverse ha,annihilate (show sum3 (base a ones)≠0 by rw [reference_sum]; positivity)]

include ha in
theorem projects_constant : project sum3 (base a ones) (base a ones)=0 :=
  project_zero (by rw [reference_sum]; positivity)

include hr ht in
theorem layer_split (a : ℝ) :
    Split (model a r t).S (model a r t).C (base a) columns (rows a r t) := by
  intro x
  have h₁ : 1+r≠0 := by positivity
  have h₆ : 6+r*t≠0 := by positivity
  ext <;> simp [model,op,path,base,diag,columns,rows,ratio,add_comm r (1:ℝ)] <;>
    field_simp <;> ring

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.reference_sum
#print axioms Kasumi.BandPivot.Layer.reference_inverse
#print axioms Kasumi.BandPivot.Layer.projected_base
#print axioms Kasumi.BandPivot.Layer.projects_constant
#print axioms Kasumi.BandPivot.Layer.layer_split
