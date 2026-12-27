import MedianPacket
import MedianSeparation

/-! The nonlinear rule saves one dyadic level over every fixed linear correction in this pressure band. The matching triples saturate its bound on both sides. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

open Kasumi.BuriedFV Transfer
open FiniteWidth (band sample_steps)

def sample : ℚ := 11/12
def allowance : ℚ := FiniteWidth.CubicWindow.target sample

theorem sample_data : allowance=1331/55296 ∧ radius (1/8:ℚ)=3/128 ∧
    radius (1/4:ℚ)=1/32 ∧ 3/128<allowance ∧ allowance<27/1024 := by
  norm_num [sample,allowance,FiniteWidth.CubicWindow.target,radius,amount,reach,min_def]

theorem sample_pos : 0<allowance := by rw [sample_data.1];norm_num

theorem sample_reading :
    middle (1/16:ℚ) (1/2) (15/16)=1/2 ∧
    recover (3/2:ℚ) (37/32) (1/8) (1/2)=21/64 ∧
    powers (first (1/4)) 3/3=39/128 ∧ powers (second (1/4)) 3/3=45/128 ∧
    powers (first (1/4)) 1=3/2 ∧ powers (first (1/4)) 2=37/32 := by
  norm_num [middle,recover,gradient,pairSum,upperRule,offset,floorEnd,value,radius,amount,reach,
    first,second,powers,testSum,min_def,max_def]

theorem sample_exponent : exponent allowance sample_pos=3 := by
  have h₁ := exponent_exact sample_pos 3
  have h₂ := exponent_exact sample_pos 2
  have ha : accepts (quantum 3) allowance=true := by
    norm_num [Optic.quantum,accepts,sample_data.1,radius,amount,reach,min_def]
  have hb : accepts (quantum 2) allowance=false := by
    norm_num [Optic.quantum,accepts,sample_data.1,radius,amount,reach,min_def]
  rw [ha] at h₁
  rw [hb] at h₂
  simp at h₁ h₂
  omega

theorem earlier_trials (mode : Bool) :
    FiniteWidth.CubicWindow.accepts mode (1/16) allowance=true ∧
    FiniteWidth.CubicWindow.accepts mode (1/8) allowance=false := by
  cases mode <;> norm_num [FiniteWidth.CubicWindow.accepts,FiniteWidth.CubicWindow.spanBy,
    FiniteWidth.CubicWindow.decideFull,FiniteWidth.CubicWindow.localTest,FiniteWidth.CubicWindow.curve,
    FiniteWidth.CubicWindow.choiceD,FiniteWidth.CubicWindow.shift,FiniteWidth.CubicWindow.radicand,
    sample_data.1]

theorem earlier_exponent (mode : Bool) :
    FiniteWidth.CubicWindow.exponent mode allowance sample_pos=4 := by
  have h₁ := FiniteWidth.CubicWindow.exponent_exact mode sample_pos 4
  have h₂ := FiniteWidth.CubicWindow.exponent_exact mode sample_pos 3
  rw [show quantum 4=1/16 by norm_num [quantum],(earlier_trials mode).1] at h₁
  rw [show quantum 3=1/8 by norm_num [quantum],(earlier_trials mode).2] at h₂
  simp at h₁ h₂
  omega

theorem sample_goal : rateGoal band 3 (1/128) (28/3)=1331/318570 := by
  have hv : Admits band (28/3) := by constructor <;> norm_num [band]
  rw [rateGoal,axis,cutoff_value (by decide) hv]
  norm_num [band,Transfer.base,Transfer.heatGap,Transfer.state]

theorem sample_six (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
    (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    sixMedian D g y₀ α L hL band [1/128] (1/8) (1331/318570) := by
  have hv : Admits band (28/3) := by constructor <;> norm_num [band]
  rw [←sample_goal]
  have hc : radius (1/8:ℝ)≤FiniteWidth.CubicWindow.target (percent band (28/3)) := by
    rw [cost_narrow (by norm_num)]
    norm_num [FiniteWidth.CubicWindow.target,percent,band]
  simpa only [List.sum_cons,List.sum_nil,add_zero] using
    six D g y₀ α L hL sample_steps (by norm_num) hv (by norm_num [band]) (by norm_num) hc

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.sample_data
#print axioms Kasumi.Buried.Moment.Higher.Median.sample_pos
#print axioms Kasumi.Buried.Moment.Higher.Median.sample_reading
#print axioms Kasumi.Buried.Moment.Higher.Median.sample_exponent
#print axioms Kasumi.Buried.Moment.Higher.Median.earlier_trials
#print axioms Kasumi.Buried.Moment.Higher.Median.earlier_exponent
#print axioms Kasumi.Buried.Moment.Higher.Median.sample_goal
#print axioms Kasumi.Buried.Moment.Higher.Median.sample_six
