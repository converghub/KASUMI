import ImpactArcProfileMonomial
import ImpactArcProfileKernel

/-! Integrating the one-sided geometric majorant gives 1/(3(2n+3)4^n),
uniform in the radius, Mach number, and curl. This is the implemented tail. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

variable {c : ℕ → ℝ} (hc : UnitCoeffs c) (n : ℕ)

include hc
theorem point_tail {u : ℝ} (hu : |u| ≤ 1/2) :
    value c (u^2) - momentPoly c n u ∈ Icc (0:ℝ) (4/3 * (u^2)^(n+1)) := by
  let v := u^2
  have hv := square_mem hu
  have hp : 0 ≤ v := sq_nonneg u
  have hs : v ≤ 1/4 := by
    have he := sq_le_sq.mpr (show |u| ≤ |(1:ℝ)/2| from hu.trans (le_abs_self _))
    unfold v
    linarith
  have ht : v < 1 := hs.trans_lt (by norm_num)
  have h : value c (u^2) - momentPoly c n u =
      ∑' j, c (j+n) * v^(j+n+1) := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact ((values hc hv).sum_add_tsum_nat_add n).symm
  rw [h]
  constructor
  · exact tsum_nonneg (fun j => mul_nonneg (hc _).1 (pow_nonneg hp _))
  have hg := summable_geometric_of_lt_one hp ht
  calc
    _ ≤ ∑' j : ℕ, v^j * v^(n+1) := by
      apply Summable.tsum_le_tsum _ ((summable_nat_add_iff n).mpr (values hc hv))
        (hg.mul_right _)
      intro j
      rw [←pow_add,←Nat.add_assoc]
      exact mul_le_of_le_one_left (pow_nonneg hp _) (hc _).2
    _ ≤ _ := by
      rw [tsum_mul_right,tsum_geometric_of_lt_one hp ht]
      have hw : (1-v)⁻¹ ≤ 4/3 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-v)]
        linarith
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg hp _)

theorem remainder {g : ℝ → ℝ} (hg : ∀ v ∈ ball, value c v = g v)
    (hi : IntervalIntegrable (fun u : ℝ => g (u^2)) volume (-(1/2)) (1/2)) :
    mean g ∈ Icc (moments c n) (moments c n+tail n) := by
  have hq : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have hm := (moment_cont n c).intervalIntegrable (μ := volume) (-(1/2)) (1/2)
  have hb : IntervalIntegrable (fun u : ℝ => 4/3 * (u^2)^(n+1)) volume (-(1/2)) (1/2) :=
    (((continuous_id.pow 2).pow (n+1)).intervalIntegrable _ _).const_mul _
  have hl (u : ℝ) (hu : u ∈ Icc (-(1/2)) (1/2)) :
      g (u^2) - momentPoly c n u ∈ Icc (0:ℝ) (4/3 * (u^2)^(n+1)) := by
    rw [←hg _ (square_mem (abs_le.mpr hu))]
    exact point_tail hc n (abs_le.mpr hu)
  have ht := intervalIntegral.integral_mono_on hq (hi.sub hm) hb (fun u hu => (hl u hu).2)
  rw [intervalIntegral.integral_sub hi hm,polynomial,intervalIntegral.integral_const_mul,
    monomial,scale_weight] at ht
  exact ⟨(polynomial n c).symm.le.trans
    (intervalIntegral.integral_mono_on hq hm hi (fun u hu => sub_nonneg.mp (hl u hu).1)),
    (sub_le_iff_le_add'.mp ht)⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_tail
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.remainder
