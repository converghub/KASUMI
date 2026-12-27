import BuriedInterval
import BuriedQuadrature

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable (a : Range) (N : ℕ) (φ : ℝ) (hN : 0 < N)

include hN
theorem root_bound : 0 ≤ root a ^ N ∧ root a ^ N < 1 :=
  ⟨pow_nonneg (root_range a).1 _,pow_lt_one₀ (root_range a).1 (root_range a).2 hN.ne'⟩

theorem reciprocal_quadrature (hφ : sin φ = 0) :
    testSum (ringTrain a N φ).points invPressure =
      N * (1+root a ^ N*cos φ)/(scale a*(1-root a ^ N*cos φ)) := by
  have hr := root_bound a N hN
  have hh : 0 < 1-root a ^ N*cos φ := sub_pos.mpr
    ((mul_le_of_le_one_right hr.1 (cos_le_one φ)).trans_lt hr.2)
  have hs := mul_pos (scale_pos a) hh
  apply (eq_div_iff hs.ne').mpr
  rw [ringTrain,grid_sum,sum_mul,←exact_quadrature N φ (root a) hN]
  refine sum_congr rfl fun j _ => ?_
  let u := cos (theta N φ j)
  have ht := on_grid a u (neg_one_le_cos _) (cos_le_one _)
  have hx : 0 < midpoint a + -span a*u+3 := by linarith only [positive ht]
  rw [invPressure,div_mul_eq_mul_div,one_mul]
  apply (div_eq_iff hx.ne').mpr
  rw [chart,scale]
  linear_combination -weight a * boundary (root a) N φ hN hφ j

def splitRate (a : Range) (N : ℕ) :=
  4*N*root a ^ N/(scale a*(1-(root a ^ N)^2))

theorem split_positive (ha : a.lo < a.hi) : 0 < splitRate a N := by
  have hu := root_pos a ha
  have hr := root_bound a N hN
  have ht : 0 < 1-(root a ^ N)^2 := sub_pos.mpr (pow_lt_one₀ hr.1 hr.2 (by decide))
  have hs := scale_pos a
  unfold splitRate
  positivity

theorem separated_sums :
    testSum (ringTrain a N 0).points invPressure -
      testSum (ringTrain a N π).points invPressure = splitRate a N := by
  have hr := root_bound a N hN
  have hu := scale_pos a
  have hh : 0 < 1+root a^N := by linarith only [hr]
  have hv := sub_pos.mpr hr.2
  rw [reciprocal_quadrature a N 0 hN sin_zero,reciprocal_quadrature a N π hN sin_pi,
    cos_zero,cos_pi,mul_one,mul_neg_one,sub_neg_eq_add,←sub_eq_add_neg,splitRate,
    show 1-(root a^N)^2 = (1-root a^N)*(1+root a^N) by ring]
  field_simp
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.root_bound
#print axioms Kasumi.Buried.reciprocal_quadrature
#print axioms Kasumi.Buried.split_positive
#print axioms Kasumi.Buried.separated_sums
