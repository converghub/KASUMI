import CubicWindowPacket

/-! The full-width theorem resolves a cubic pressure case where the previous explicit rule stopped. Even the new polynomial fails if one naively averages its two endpoint values. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Kasumi.BuriedFV

def sample : ℚ := 18/19

theorem example_data : target sample=(729/27436:ℚ) ∧
    tune true (1/8) (target sample)=(100171/438976:ℚ) ∧
    3/4 - tune true (1/8) (target sample)=(229061/438976:ℚ) := by
  norm_num [sample,target,tune,spanBy,parameter,choiceD]

theorem example_trials :
    accepts true (1/8) (target sample)=true ∧ accepts true (1/4) (target sample)=false ∧
    accepts false (1/16) (target sample)=true ∧ accepts false (1/8) (target sample)=false := by
  norm_num [accepts,spanBy,decideFull,localTest,curve,choiceD,shift,radicand,sample,target]

theorem example_earlier :
    admissibleQ 2 (1/8)=false ∧ (FiniteWidth.radius 2 (1/8:ℚ))<target sample := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    have hv := (centered_test (n:=2) (by decide) _).mp h
    have he : transition<2*((1/8:ℚ):ℝ) := by
      convert transition_bounds.2 using 1
      norm_num
    exact after he (by norm_num) hv
  norm_num [FiniteWidth.radius,amount,effective,Lobe.lip,sample,target]

theorem example_endpoint :
    let D := tune true (1/8:ℚ) (target sample)
    let r := (curve D 0+curve D (1/4))/2
    curve D (2/9)-r-target sample=314191/2560108032 ∧
    raw true (1/8) (target sample) (1/8)=target sample := by
  norm_num [raw,tune,answer,oneSide,leftEnd,rightEnd,parameter,spanBy,curve,
    choiceD,sample,target,max_def,min_def]

theorem sample_pos : 0<target sample := by norm_num [target,sample]

theorem example_levels :
    exponent false (target sample) sample_pos=4 ∧ exponent true (target sample) sample_pos=3 := by
  have h₁ := exponent_exact false sample_pos 4
  have h₂ := exponent_exact false sample_pos 3
  have h₃ := exponent_exact true sample_pos 3
  have h₄ := exponent_exact true sample_pos 2
  have ht : quantum 4=1/16 := by norm_num [quantum]
  have hu : quantum 3=1/8 := by norm_num [quantum]
  have hv : quantum 2=1/4 := by norm_num [quantum]
  rw [ht,example_trials.2.2.1] at h₁
  rw [hu,example_trials.2.2.2] at h₂
  rw [hu,example_trials.1] at h₃
  rw [hv,example_trials.2.1] at h₄
  simp at h₁ h₂ h₃ h₄
  omega

theorem example_goal : rateGoal band 3 (1/128) (182/19)=139968/31778635 := by
  have hv : Admits band (182/19) := by constructor <;> norm_num [band]
  rw [rateGoal,axis,cutoff_value (by decide) hv]
  norm_num [band,Transfer.base,Transfer.heatGap,Transfer.state]

theorem example_six (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ)
    (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    Lobe.solves D₀ g₀ y₀ α L hL band 2 [1/128] (1/8) (139968/31778635) := by
  have hv : Admits band (182/19) := by constructor <;> norm_num [band]
  have hc := ((accepts_exact ..).mp example_trials.1).2
  rw [target_cast,show (sample:ℝ)=percent band (182/19) by norm_num [sample,percent,band],
    show ((1/8:ℚ):ℝ)=1/8 by norm_num] at hc
  rw [←example_goal]
  simpa only [List.sum_cons,List.sum_nil,add_zero] using
    six D₀ g₀ y₀ α L hL sample_steps (by norm_num) hv (by norm_num [band]) (by norm_num) hc

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_data
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_trials
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_earlier
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_endpoint
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.sample_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_levels
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_goal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.example_six
