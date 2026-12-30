import ImpactArcProfileMajorant
import ImpactArcProfileCoefficients

/-! The coefficients of P are nonnegative and every prefix has mass at most one.
These facts alone give finite, recursive bounds for all logarithm coefficients. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

structure Budget (c : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ c n
  mass : ∀ n, (∑ j ∈ Finset.range n, c j) ≤ 1

theorem budget_unit {c : ℕ → ℝ} (hc : Budget c) : UnitCoeffs c := by
  intro n
  refine ⟨hc.nonneg n,?_⟩
  exact (Finset.single_le_sum (f := c) (fun i _ => hc.nonneg i)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hc.mass (n+1))

def coeff (a b : ℝ) (n : ℕ) := (if n = 0 then a else 0) + b * h n

theorem coeff_budget {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ 1) :
    Budget (coeff a b) := by
  constructor
  · intro n
    unfold coeff
    exact add_nonneg (by split <;> first | exact ha | exact le_rfl) (mul_nonneg hb (h_pos _).le)
  · intro n
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [coeff,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,
        Nat.succ_pos,if_true,←Finset.mul_sum]
      exact (add_le_add le_rfl (mul_le_of_le_one_right hb (h_sum_lt _).le)).trans ht

theorem coeff_admissible (p : Shape) {R : ℝ} (hR : 0 < R) :
    Budget (coeff (alpha p R) (beta p R)) := by
  obtain ⟨ha,hb,ht⟩ := simplex p hR
  exact coeff_budget ha.le hb.le ht.le

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.budget_unit
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.coeff_budget
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.coeff_admissible
