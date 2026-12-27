import BandPivotPole

/-! On a fixed acoustic material ray t=k a, the former scalar pole
can be crossed twice as the reference Mach number varies. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}
variable {k M : ℝ} (ha : 0<a) (hr : 0<r) (hk : 0<k)

def lambda (r k : ℝ) := 2*(k+2)/(r*k)
def centerCoeff (r k : ℝ) := k-4-lambda r k
def transition (r k : ℝ) := 2*Real.sqrt (3*lambda r k)-centerCoeff r k
def quadratic (r k a : ℝ) := a^2-centerCoeff r k*a+3*lambda r k
def prefactor (r k a : ℝ) := 3*r*k*a/((3+a)*(6+r*(k*a)))
def acoustic (r k M : ℝ) := denom (M^2) r (k*M^2)

include hr hk in
theorem lambda_pos : 0<lambda r k := by
  rw [lambda]; positivity

include ha hr hk in
theorem prefactor_pos : 0<prefactor r k a := by
  rw [prefactor]; positivity

include hr hk in
theorem ray_numerator (a : ℝ) :
    numerator a r (k*a)=3*r*k*a*quadratic r k a := by
  rw [numerator,slope,intercept,quadratic,centerCoeff,lambda]
  field_simp
  ring

include ha hr hk in
theorem ray : denom a r (k*a)=prefactor r k a*quadratic r k a := by
  rw [clear ha hr (mul_pos hk ha).le,ray_numerator hr hk,prefactor,div_mul_eq_mul_div]

include ha hr hk in
theorem crossing : denom a r (k*a)=0 ↔ quadratic r k a=0 := by
  rw [ray ha hr hk,mul_eq_zero]
  exact or_iff_right (prefactor_pos ha hr hk).ne'

include hr hk in
theorem square (a : ℝ) :
    quadratic r k a=(a-Real.sqrt (3*lambda r k))^2+a*transition r k := by
  have h := Real.sq_sqrt (mul_pos (by norm_num : (0:ℝ)<3) (lambda_pos hr hk)).le
  rw [quadratic,transition]
  linear_combination -h

include ha hr hk in
theorem safe_ray (h : 0<transition r k) : 0<denom a r (k*a) := by
  rw [ray ha hr hk,square hr hk]
  exact mul_pos (prefactor_pos ha hr hk) (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha h))

include ha hr hk in
theorem uniform_ray (h : k≤4) : 0<denom a r (k*a) := by
  apply safe_ray ha hr hk
  have hp := lambda_pos hr hk
  rw [transition,centerCoeff]
  linarith only [Real.sqrt_nonneg (3*lambda r k),hp,h]

include ha hr hk in
theorem tangent_ray (h : transition r k=0) :
    0≤denom a r (k*a) ∧ (denom a r (k*a)=0 ↔ a=Real.sqrt (3*lambda r k)) := by
  rw [crossing ha hr hk,ray ha hr hk,square hr hk,h,mul_zero,add_zero,
    sq_eq_zero_iff,sub_eq_zero]
  exact ⟨mul_nonneg (prefactor_pos ha hr hk).le (sq_nonneg _),Iff.rfl⟩

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.lambda_pos
#print axioms Kasumi.BandPivot.Layer.prefactor_pos
#print axioms Kasumi.BandPivot.Layer.ray_numerator
#print axioms Kasumi.BandPivot.Layer.ray
#print axioms Kasumi.BandPivot.Layer.crossing
#print axioms Kasumi.BandPivot.Layer.square
#print axioms Kasumi.BandPivot.Layer.safe_ray
#print axioms Kasumi.BandPivot.Layer.uniform_ray
#print axioms Kasumi.BandPivot.Layer.tangent_ray
