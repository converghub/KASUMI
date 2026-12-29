import ImpactArcProfileSeries

/-! The transverse averaging weights are exact polynomial moments. The
geometric remainder can therefore be integrated before rounding. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def weight (n : ℕ) := 1 / ((2*(n+1:ℝ)+1)*4^(n+1))
def tail (n : ℕ) := 1 / (3*(2*(n:ℝ)+3)*4^n)
def momentPoly (c : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  ∑ k ∈ Finset.range n, c k * (u^2)^(k+1)
def moments (c : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, c k * weight k

variable (n : ℕ) (c : ℕ → ℝ)

theorem moment_cont : Continuous (momentPoly c n) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul ((continuous_id.pow 2).pow _)

theorem weight_pos : 0 < weight n := by unfold weight; positivity

theorem scale_weight : (4/3:ℝ)*weight n = tail n := by
  rw [tail,weight,pow_succ]
  field_simp
  ring

theorem monomial :
    (∫ u in -(1/2:ℝ)..1/2, (u^2)^(n+1)) = weight n := by
  let q := 2*(n+1)
  let m := (2*(n+1:ℝ)+1)
  have hm : m ≠ 0 := by unfold m; positivity
  have hd (u : ℝ) : HasDerivAt (fun x => x^(q+1)/m) ((u^2)^(n+1)) u := by
    apply (((hasDerivAt_id' u).pow (q+1)).div_const m).congr_deriv
    rw [Nat.add_sub_cancel,mul_one,←pow_mul,show ((q+1:ℕ):ℝ) = m by
      unfold q m;push_cast;rfl]
    exact mul_div_cancel_left₀ _ hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (((continuous_id.pow 2).pow (n+1)).intervalIntegrable _ _)]
  have hq (x : ℝ) : x^(q+1) = (x^2)^(n+1)*x := by rw [pow_succ,←pow_mul]
  rw [hq,hq,neg_sq,show ((1/2:ℝ)^2) = 1/4 by norm_num,one_div,inv_pow,weight]
  change _ = 1 / (m * 4^(n+1))
  field_simp
  ring

theorem polynomial :
    (∫ u in -(1/2:ℝ)..1/2, momentPoly c n u) = moments c n := by
  have hh (k : ℕ) : IntervalIntegrable (fun u : ℝ => c k * (u^2)^(k+1))
      volume (-(1/2)) (1/2) :=
    (((continuous_id.pow 2).pow (k+1)).intervalIntegrable _ _).const_mul _
  unfold momentPoly
  rw [intervalIntegral.integral_finset_sum (fun k _ => hh k),moments]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul,monomial]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.moment_cont
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.weight_pos
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.scale_weight
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.monomial
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.polynomial
