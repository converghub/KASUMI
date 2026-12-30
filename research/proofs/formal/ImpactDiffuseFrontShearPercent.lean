import ImpactDiffuseFrontShearBandCount

/-!
Numerical corollaries in exact real arithmetic. The same table suffices at every point and in
every band. A fixed error measured relative to the known temperature jump is allowed. The
counts are sufficient upper bounds, with no claim of optimality.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real Calorimetry

theorem log_upper : log 2 < 52/75 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 52/75) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem percent_counts :
    bandCount 0 (1/100) ≤ 466 ∧
    (4*log 4*(1/1000) < 1/100 ∧ bandCount (1/1000) (1/100) ≤ 1047) := by
  have h₄ : log 4 = log 2 + log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  have he : 4*log 4*(1/1000) < 1/100 := by linarith only [log_upper,h₄]
  refine ⟨?_,he,?_⟩
  · rw [bandCount,Nat.ceil_le,div_le_iff₀ (by norm_num)]
    push_cast
    linarith only [log_upper,h₄]
  rw [bandCount,Nat.ceil_le,div_le_iff₀ (sub_pos.mpr he)]
  push_cast
  linarith only [log_upper,h₄]

variable {n : ℕ} (D : Regime) (G : Plane → ℝ) (q : Fin n → ℝ)

def OnePercent :=
  (∀ y, |tableHeat D q y - frontHeat D G y| < 1/100 * frontHeat D G y) ∧
  ∀ (P : Waves) (a b : ℝ), a < b →
    let H := Calorimetry.shock (experiment D P) G (sensor D P a b).φ
    |bandEstimate a b n D q - H| < 1/100 * H

theorem one_percent_exact (hg : Common D.toMedium G) :
    OnePercent D G (readings D G 466) := by
  have h := table_all 0 (1/100) (by norm_num) _ percent_counts.1 le_rfl D G _
    hg (table_exact D G)
  exact ⟨h.1,fun P a b ha => (h.2 P a b ha).1⟩

theorem one_percent_noisy (hg : Common D.toMedium G) (p : Fin 1047 → ℝ)
    (hp : ∀ i, |p i-tval G (siteAt D 1047 i)| ≤ D.gain*(1/1000)) :
    OnePercent D G (fun i => p i / D.gain) := by
  have h := table_all _ _ percent_counts.2.1 _ percent_counts.2.2 (by norm_num) D G _
    hg (table_units D G p _ hp)
  exact ⟨h.1,fun P a b ha => (h.2 P a b ha).1⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.log_upper
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.percent_counts
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.one_percent_exact
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.one_percent_noisy
