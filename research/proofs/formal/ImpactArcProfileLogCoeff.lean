import ImpactArcProfileLoss

/-! A triangular recurrence determines each logarithm coefficient from earlier
ones. Its normalized form avoids singular divisions at the constant term. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def logCoeff (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  c n + (∑ j : Fin n, ((j.val : ℝ)+1) * logCoeff c j.val * c (n-1-j.val)) / (n+1:ℝ)
termination_by n
decreasing_by exact j.isLt

def cross (g c : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, dc g j * c (n-1-j)

variable (c : ℕ → ℝ) (n : ℕ)

theorem triangular :
    logCoeff c n = c n + cross (logCoeff c) c n / (n+1:ℝ) := by
  rw [logCoeff,cross,←Fin.sum_univ_eq_sum_range]
  rfl

theorem recurrence :
    dc (logCoeff c) n = dc c n + cross (logCoeff c) c n := by
  rw [dc,dc,triangular,mul_add,mul_div_cancel₀ _ (by positivity)]

theorem log_unit (hb : Budget c) : UnitCoeffs (logCoeff c) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hl : 0 ≤ cross (logCoeff c) c i := by
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (mul_nonneg (by positivity)
        (ih j (Finset.mem_range.mp hj)).1) (hb.nonneg _)
    have hu : cross (logCoeff c) c i ≤ (i+1:ℝ) * ∑ j ∈ Finset.range i, c j := by
      rw [←Finset.sum_range_reflect c i,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have ht : dc (logCoeff c) j ≤ i+1 :=
        (mul_le_of_le_one_right (by positivity) (ih j hj').2).trans
          (by exact_mod_cast Nat.add_le_add_right hj'.le 1)
      exact mul_le_mul_of_nonneg_right ht (hb.nonneg _)
    rw [triangular]
    refine ⟨add_nonneg (hb.nonneg _) (div_nonneg hl (by positivity)),?_⟩
    have hs := hb.mass (i+1)
    rw [Finset.sum_range_succ,add_comm] at hs
    exact (add_le_add le_rfl ((div_le_iff₀' (by positivity)).mpr hu)).trans hs

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.triangular
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.recurrence
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.log_unit
