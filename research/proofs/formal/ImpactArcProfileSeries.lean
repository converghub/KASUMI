import ImpactArcProfileWeight
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Series indexed by n = degree minus one. The open interval covers the whole
closed range of squared section coordinates and the common zero. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def UnitCoeffs (c : ℕ → ℝ) := ∀ n, c n ∈ Icc (0:ℝ) 1
def ball := Ioo (-(1/2:ℝ)) (1/2)
def value (c : ℕ → ℝ) (v : ℝ) := ∑' n, c n * v^(n+1)
def dc (c : ℕ → ℝ) (n : ℕ) := (n+1:ℝ) * c n
def ds (c : ℕ → ℝ) (v : ℝ) := ∑' n, dc c n * v^n

variable {c : ℕ → ℝ} (hc : UnitCoeffs c) {v : ℝ} (hv : v ∈ ball)

theorem zero_mem : (0:ℝ) ∈ ball := by constructor <;> norm_num

theorem square_mem {u : ℝ} (hu : |u| ≤ 1/2) : u^2 ∈ ball := by
  have hw := sq_le_sq.mpr (show |u| ≤ |(1:ℝ)/2| from hu.trans (le_abs_self _))
  constructor <;> nlinarith [sq_nonneg u]

theorem value_zero (c : ℕ → ℝ) : value c 0 = 0 := by simp [value]

theorem abs_bound (hv : v ∈ ball) : |v| < 1/2 := abs_lt.mpr hv

theorem radius (hv : v ∈ ball) : ‖v‖ < 1 := by
  rw [Real.norm_eq_abs]
  exact (abs_bound hv).trans (by norm_num)

theorem geometric :
    Summable fun n : ℕ => (n+1:ℝ)*(1/2:ℝ)^n := by
  have hn : ‖(1/2:ℝ)‖ < 1 := by norm_num
  simpa only [add_mul,one_mul,pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hn).add (summable_geometric_of_norm_lt_one hn)

include hc hv

theorem weights : Summable fun n => c n * v^n := by
  apply Summable.of_norm_bounded _ (summable_geometric_of_norm_lt_one
    (show ‖|v|‖ < 1 by simpa [Real.norm_eq_abs] using radius hv))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (hc n).1]
  exact mul_le_of_le_one_left (by positivity) (hc n).2

theorem values : Summable fun n => c n * v^(n+1) := by
  simpa only [pow_succ,mul_assoc] using (weights hc hv).mul_right v

theorem derivatives (n : ℕ) : ‖dc c n * v^n‖ ≤ (n+1:ℝ)*(1/2:ℝ)^n := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,dc,abs_of_nonneg (mul_nonneg (by positivity) (hc n).1)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (hc n).2)
    (pow_le_pow_left₀ (abs_nonneg v) (abs_bound hv).le _) (by positivity) (by positivity)

theorem slopes : Summable fun n => dc c n * v^n :=
  Summable.of_norm_bounded _ geometric (derivatives hc hv)

theorem differential : HasDerivAt (value c) (ds c v) v := by
  apply hasDerivAt_tsum_of_isPreconnected (g := fun n y => c n * y^(n+1))
    (g' := fun n y => dc c n * y^n) geometric isOpen_Ioo isPreconnected_Ioo _
    (fun n _ h => derivatives hc h n) zero_mem (values hc zero_mem) hv
  intro n y _
  apply (((hasDerivAt_id' y).pow (n+1)).const_mul (c n)).congr_deriv
  simp only [dc,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
  ring

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.zero_mem
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.square_mem
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.value_zero
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.abs_bound
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.radius
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.geometric
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.weights
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.values
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.derivatives
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.slopes
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.differential
