import FiniteWidthCubic
import FiniteWidthWitness

/-! An exact cubic example. The gain of one dyadic level is sharp for the monic scalar readout. The physical output statement is a sufficient bound. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Kasumi.BuriedFV

def band : Range := ⟨2,10,by norm_num,by norm_num⟩

theorem cubic_reentry : 0<(threshold 2).eval (ratio (9/10:ℝ)) ∧
    ¬Offered 2 (9/10) (amount 2 (9/10:ℝ)) := by
  rw [cubic_chi,attainable (by decide) (show (9:ℝ)/10∈Ioo (0:ℝ) 1 by constructor <;> norm_num)]
  norm_num [Eligible,Active,ratio]

theorem sample_eligible : Eligible 2 (1/16) :=
  basic_width (by decide) (by norm_num) (by norm_num)

theorem sample_cost :
    amount 2 (1/16:ℝ)=675/32768 ∧ effective 2 (1/16:ℝ)≤Lobe.budget 3 (7/8) ∧
    Lobe.budget 3 (7/8)<1/16 ∧ Lobe.budget 3 (7/8)<effective 2 (1/8:ℝ) := by
  norm_num [amount,Lobe.lip,effective,Lobe.budget]

theorem sample_polynomial (x : ℝ) :
    (design 2 (1/16)).eval x=x^3-3*x^2/2+859*x/2048 := by
  rw [cubic_design sample_eligible.1];ring

theorem sample_steps : Schedule band [1/128] := by
  constructor
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    norm_num
  norm_num [window,band,speed]

theorem sample_target : rateGoal band 3 (1/128) 9=343/88560 := by
  have hv : Admits band 9 := by constructor <;> norm_num [band]
  rw [rateGoal,axis,cutoff_value (by decide) hv]
  norm_num [band,Transfer.base,Transfer.heatGap,Transfer.state]

theorem sample_six (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ)
    (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    Lobe.solves D₀ g₀ y₀ α L hL band 2 [1/128] (1/16) (343/88560) := by
  have hv : Admits band 9 := by constructor <;> norm_num [band]
  have hu : effective 2 (1/16:ℝ)≤Lobe.budget 3 (percent band 9) := by
    rw [show percent band 9=7/8 by norm_num [percent,band]]
    exact sample_cost.2.1
  rw [←sample_target]
  simpa only [List.sum_cons,List.sum_nil,add_zero] using
    reference_free D₀ g₀ y₀ α L hL (by decide) sample_steps (by norm_num) hv
      (by norm_num [band]) sample_eligible hu

theorem sample_coarser (m : ℕ) (hm : 0<m) (hd : 1/8≤d) : ¬CanRead 2 m (7/8) d := by
  intro h
  have hh := narrower_wins hm h hd
  have hb : Eligible 2 (1/8) := basic_width (by decide) (by norm_num) (by norm_num)
  exact (not_le_of_gt sample_cost.2.2.2) ((readout_target (by decide) hm hb (7/8)).mp hh)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_reentry
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_eligible
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_cost
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_polynomial
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_steps
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_target
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_six
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sample_coarser
