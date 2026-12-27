import BandPivotLayer

/-! Closed expressions for the two different scalar means and for the
cancellation denominator. The chosen load has zero sum. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}

def testLoad : Tri := (1,-2,1)
def denom (a r t : ℝ) := 2*a+t-t*(r*ratio a r t)*((t-a)/(3+a))

theorem chi_eq (a r t : ℝ) : (model a r t).chi=(a,t,a) := constant _ _ _

theorem h_eq (a r t : ℝ) : (model a r t).h=(0,(t-a)/(3+a),0) := by
  rw [Scheme.h,chi_eq]
  simp [model,inversePin]

theorem mass_eq (a r t : ℝ) : (model a r t).mass=2*a+t := by
  rw [Scheme.mass,chi_eq]
  simp [model,sum3]; ring

theorem eta_eq (a r t : ℝ) (x : Tri) :
    (model a r t).eta x=a*x.1+t*(r*ratio a r t)*x.2.1+a*x.2.2 := by
  change sum3 (path a t (2/(1+r)) (diag a r t x))=_
  rw [sum_path]; simp [diag]; ring

theorem alpha_eq (a r t : ℝ) : (model a r t).alpha=2*a+t*(r*ratio a r t) := by
  rw [Scheme.alpha,eta_eq]
  simp [model,ones]; ring

theorem d_eq (a r t : ℝ) : (model a r t).d=denom a r t := by
  rw [Scheme.d,mass_eq,h_eq,eta_eq]
  simp [denom]

theorem pivot_zero_shift (a r t : ℝ) : (model a r t).pivot 0=denom a r t := by
  rw [Scheme.pivot,mul_zero,add_zero,d_eq]

theorem test_balanced (a r t : ℝ) : (model a r t).m testLoad=0 := by
  norm_num [testLoad,model,sum3]

theorem test_response (a r t : ℝ) :
    (model a r t).H testLoad=(0,-3/(3+a),0) := by
  norm_num [testLoad,model,inversePin]

theorem test_output (a r t : ℝ) :
    (model a r t).eta ((model a r t).H testLoad) =
      t*(r*ratio a r t)*(-3/(3+a)) := by
  rw [test_response,eta_eq]
  simp

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.chi_eq
#print axioms Kasumi.BandPivot.Layer.h_eq
#print axioms Kasumi.BandPivot.Layer.mass_eq
#print axioms Kasumi.BandPivot.Layer.eta_eq
#print axioms Kasumi.BandPivot.Layer.alpha_eq
#print axioms Kasumi.BandPivot.Layer.d_eq
#print axioms Kasumi.BandPivot.Layer.pivot_zero_shift
#print axioms Kasumi.BandPivot.Layer.test_balanced
#print axioms Kasumi.BandPivot.Layer.test_response
#print axioms Kasumi.BandPivot.Layer.test_output
