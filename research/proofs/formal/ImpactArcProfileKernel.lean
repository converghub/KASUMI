import ImpactArcProfileProduct
import ImpactArcProfileRoot

/-! Identify the two exact series with the functions used in the circular-strip
integrals. In the analytic disk the logarithm stays away from its singularity. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {v : ℝ} (hv : v ∈ ball)
variable {a b : ℝ} (hc : Budget (coeff a b))
include hv hc

theorem loss_series : value (coeff a b) v = loss a b v := by
  rw [loss,←root_series hv,value,value,
    (values (budget_unit hc) hv).tsum_eq_zero_add,(values h_bounds hv).tsum_eq_zero_add, mul_add]
  rw [←tsum_mul_left]
  simp only [coeff,if_true,Nat.succ_ne_zero,if_false,zero_add,pow_one,add_mul,mul_assoc,add_assoc]

theorem loss_ne : 0 < 1-loss a b v := by
  rw [←loss_series hv hc]
  exact one_sub_value_pos (budget_unit hc) hv

theorem kernel_series : value (logCoeff (coeff a b)) v = kernel a b v := by
  rw [log_series hv hc,loss_series hv hc,kernel]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.loss_series
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.loss_ne
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.kernel_series
