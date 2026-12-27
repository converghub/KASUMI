import BandPivotMach

/-! A sharp storage-ratio-only floor, uniform over all positive
reference Mach numbers and all positive density ratios. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable {k M : ℝ} (ha : 0<a) (hr : 0<r) (hk : 0<k)

def relative (r k a : ℝ) := denom a r (k*a)/(2*a+k*a)
def floorRatio (k : ℝ) := (4-k)/(k+2)
def witnessDensity (k a : ℝ) := 6/(k*a^2)

include ha hr hk in
theorem relative_exact : relative r k a =
    1-((k-1)/(k+2))*(r*k*a*(6+a)/((3+a)*(6+r*k*a))) := by
  rw [relative,denom,ratio]
  field_simp
  ring

include ha hr hk in
theorem excess : relative r k a-floorRatio k =
    ((k-1)/(k+2))*((12*(3+a)+r*k*a^2)/((3+a)*(6+r*k*a))) := by
  rw [relative_exact ha hr hk,floorRatio]
  field_simp
  ring

include ha hr hk in
theorem flat_side (h : k≤1) : 1≤relative r k a := by
  rw [relative_exact ha hr hk,le_sub_self_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (by positivity)) (by positivity)

include ha hr in
theorem sharp_side (h : 1<k) : floorRatio k<relative r k a := by
  have hk' : 0<k := by linarith
  rw [←sub_pos,excess ha hr hk']
  have hh := sub_pos.mpr h
  positivity

include ha hk in
theorem witness_pos : 0<witnessDensity k a := by rw [witnessDensity]; positivity

include ha hk in
theorem witness_exact : relative (witnessDensity k a) k a-floorRatio k =
    ((k-1)/(k+2))*(a*(7+2*a)/((3+a)*(1+a))) := by
  rw [excess ha (witness_pos ha hk) hk,witnessDensity]
  field_simp
  ring

include ha hk in
theorem witness_upper :
    relative (witnessDensity k a) k a-floorRatio k < 3*a := by
  have h₁ : (k-1)/(k+2)<1 := by
    rw [div_lt_iff₀ (by positivity : 0<k+2)]; linarith
  have h₂ : a*(7+2*a)/((3+a)*(1+a)) < 3*a := by
    rw [div_lt_iff₀ (by positivity : 0<(3+a)*(1+a))]
    apply sub_pos.mp
    ring_nf
    positivity
  rw [witness_exact ha hk]
  exact lt_trans (mul_lt_of_lt_one_left (by positivity) h₁) h₂

include hk in
theorem approach_floor {ε : ℝ} (hε : 0<ε) :
    ∃ r a : ℝ, 0<r ∧ 0<a ∧ relative r k a < floorRatio k + ε := by
  have ha' : 0<ε/3 := by positivity
  exact ⟨_,_,witness_pos ha' hk,ha',by linarith only [witness_upper ha' hk]⟩

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.relative_exact
#print axioms Kasumi.BandPivot.Layer.excess
#print axioms Kasumi.BandPivot.Layer.flat_side
#print axioms Kasumi.BandPivot.Layer.sharp_side
#print axioms Kasumi.BandPivot.Layer.witness_pos
#print axioms Kasumi.BandPivot.Layer.witness_exact
#print axioms Kasumi.BandPivot.Layer.witness_upper
#print axioms Kasumi.BandPivot.Layer.approach_floor
