import BandPivotTransition

/-! Critical density ratio. The density threshold depends only on
the material ratio k, independently of the Mach scale. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable {k M : ℝ} (ha : 0<a) (hr : 0<r) (hk : 0<k)
variable (hk₄ : 4<k)

def separation (k : ℝ) := Real.sqrt (k-1)-Real.sqrt 3
def critical (k : ℝ) := 2*(k+2)/(k*(separation k)^2)

include hk₄ in
theorem sep_positive : 0<separation k := by
  rw [separation,sub_pos]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

include hk₄ in
theorem critical_positive : 0<critical k := by
  have hp := sep_positive hk₄
  have hx : 0<k := by linarith
  rw [critical]; positivity

include hr hk₄ in
theorem transition_factor :
    transition r k=(Real.sqrt (lambda r k)-separation k)*
      (Real.sqrt (lambda r k)+Real.sqrt 3+Real.sqrt (k-1)) := by
  have hk' : 0<k := by linarith
  have h₁ := Real.sq_sqrt (lambda_pos hr hk').le
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h₃ := Real.sq_sqrt (by linarith : 0≤k-1)
  rw [transition,centerCoeff,separation,Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
  linear_combination -h₁-h₂+h₃

include hr hk₄ in
theorem phase_diagram :
    (0<transition r k ↔ r<critical k) ∧
    (transition r k=0 ↔ r=critical k) ∧ (transition r k<0 ↔ critical k<r) := by
  have hk' : 0<k := by linarith
  have hp := sep_positive hk₄
  have hq := lambda_pos hr hk'
  have hm : 0<Real.sqrt (lambda r k)+Real.sqrt 3+Real.sqrt (k-1) := by positivity
  have hn {x y : ℝ} (hy : 0<y) : x*y<0 ↔ x<0 :=
    ⟨fun h => lt_of_not_ge fun hx => (not_le.mpr h) (mul_nonneg hx hy.le),
      fun h => mul_neg_of_neg_of_pos h hy⟩
  rw [transition_factor hr hk₄,mul_pos_iff_of_pos_right hm,mul_eq_zero,or_iff_left hm.ne',
    hn hm,sub_pos,sub_eq_zero,sub_neg]
  have he : Real.sqrt (lambda r k)=separation k ↔ lambda r k=(separation k)^2 := by
    conv_lhs => rhs; rw [←Real.sqrt_sq hp.le]
    exact Real.sqrt_inj hq.le (sq_nonneg _)
  have hlt : Real.sqrt (lambda r k)<separation k ↔ lambda r k<(separation k)^2 := by
    conv_lhs => rhs; rw [←Real.sqrt_sq hp.le]
    exact Real.sqrt_lt_sqrt_iff hq.le
  rw [Real.lt_sqrt hp.le,he,hlt,critical,lambda,
    lt_div_iff₀ (mul_pos hr hk'),lt_div_iff₀ (by positivity : 0<k*(separation k)^2),
    div_eq_iff (mul_pos hr hk').ne',eq_div_iff (by positivity : k*(separation k)^2≠0),
    div_lt_iff₀ (mul_pos hr hk'),div_lt_iff₀ (by positivity : 0<k*(separation k)^2)]
  rw [show separation k ^ 2 * (r*k)=r*(k*separation k^2) by ring,eq_comm (a:=2*(k+2))]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.sep_positive
#print axioms Kasumi.BandPivot.Layer.critical_positive
#print axioms Kasumi.BandPivot.Layer.transition_factor
#print axioms Kasumi.BandPivot.Layer.phase_diagram
