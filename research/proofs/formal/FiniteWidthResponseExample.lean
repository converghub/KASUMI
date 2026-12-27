import FiniteWidthResponseWitness

/-! The cubic band example saves exactly one dyadic level relative to the optimal direct evaluation class. Its coarser exclusion allows arbitrary responses of the entire raw list. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Kasumi.BuriedFV

theorem centered_sample_eligible : Eligible 2 (2*(1/16)) :=
  basic_width (by decide) (by norm_num) (by norm_num)

theorem centered_sample_cost :
    radius 2 (1/16:ℝ)=147/8192 ∧ adjustment 2 (1/16:ℝ)≤Lobe.budget 3 (5/6) ∧
    Lobe.budget 3 (5/6)<effective 2 (1/16:ℝ) ∧ effective 2 (1/32:ℝ)≤Lobe.budget 3 (5/6) ∧
    Lobe.budget 3 (5/6)<adjustment 2 (1/8:ℝ) := by
  norm_num [radius,amount,Lobe.lip,effective,adjustment,Lobe.budget]

theorem centered_sample_polynomial (x : ℝ) :
    (design 2 (2*(1/16))).eval x=x^3-3*x^2/2+235*x/512 := by
  rw [cubic_design centered_sample_eligible.1];ring

theorem centered_sample_target : rateGoal band 3 (1/128) (26/3)=1/280 := by
  have hv : Admits band (26/3) := by constructor <;> norm_num [band]
  rw [rateGoal,axis,cutoff_value (by decide) hv]
  norm_num [band,Transfer.base,Transfer.heatGap,Transfer.state]

theorem centered_sample_six (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ)
    (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    Lobe.solves D₀ g₀ y₀ α L hL band 2 [1/128] (1/16) (1/280) := by
  have hv : Admits band (26/3) := by constructor <;> norm_num [band]
  have hu : adjustment 2 (1/16:ℝ)≤Lobe.budget 3 (percent band (26/3)) := by
    rw [show percent band (26/3)=5/6 by norm_num [percent,band]]
    exact centered_sample_cost.2.1
  rw [←centered_sample_target]
  simpa only [List.sum_cons,List.sum_nil,add_zero] using
    centered_reference_free D₀ g₀ y₀ α L hL (by decide) sample_steps (by norm_num) hv
      (by norm_num [band]) centered_sample_eligible hu

theorem centered_sample_step (hm : 0<m) :
    CanRead 2 m (5/6) (1/32) ∧ ¬ CanRead 2 m (5/6) (1/16) ∧
    CanRespond 2 m (5/6) (1/16) := by
  have he : Eligible 2 (1/32) := basic_width (by decide) (by norm_num) (by norm_num)
  exact ⟨(readout_target (by decide) hm he _).mpr centered_sample_cost.2.2.2.1,
    fun h => (not_le_of_gt centered_sample_cost.2.2.1)
      ((readout_target (by decide) hm sample_eligible _).mp h),
    (response_target (by decide) hm centered_sample_eligible _).mpr centered_sample_cost.2.1⟩

theorem centered_sample_coarser (hm : 0<m) (hd : 1/8≤d) : ¬CanRespond 2 m (5/6) d := by
  intro h
  have hs := subwindow_forces (by decide) hm h (by constructor <;> norm_num) hd
  rw [radius_exact,Lobe.divider] at hs
  exact not_le_of_gt centered_sample_cost.2.2.2.2 hs

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_eligible
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_cost
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_polynomial
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_target
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_six
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_step
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_sample_coarser
