import MedianHeatDiameter

/-! The two extreme triples share both lower moments and a common vector of bounded readings. Their observed reciprocal gap is the peak. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def high {K : Type} [_root_.Field K] (q b : K) := [0,q+b*(1-q),1-b*q]
def low {K : Type} [_root_.Field K] (q b : K) := [(1-b)*q,b*(1-q),1]
def reports {K : Type} [_root_.Field K] (q b : K) := [(1-b)*q/2,b*(1-q)+q/2,1-b*q/2]

theorem high_valid (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    ∀ x∈high q b, x∈Icc (0:ℝ) 1 := by
  have h₁ := mul_nonneg hb.1 hq.1
  have h₂ := mul_nonneg hb.1 (sub_nonneg.mpr hq.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr hb.2) hq.1
  have h₄ := mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hq.2)
  simp [high]
  repeat' apply And.intro
  all_goals linarith only [hq.1,hq.2,h₁,h₂,h₃,h₄]

theorem low_valid (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    ∀ x∈low q b, x∈Icc (0:ℝ) 1 := by
  have h₁ := mul_nonneg hb.1 hq.1
  have h₂ := mul_nonneg hb.1 (sub_nonneg.mpr hq.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr hb.2) hq.1
  have h₄ := mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hq.2)
  simp [low]
  repeat' apply And.intro
  all_goals linarith only [hq.1,hq.2,h₁,h₂,h₃,h₄]

theorem common_reports (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) (hd : q≤2*d) :
    Lobe.measured d (high q b) (reports q b) ∧ Lobe.measured d (low q b) (reports q b) := by
  have h₁ := mul_nonneg hb.1 hq.1
  have h₂ := mul_nonneg hb.1 (sub_nonneg.mpr hq.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr hb.2) hq.1
  have h₄ := mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hq.2)
  simp [Lobe.measured,high,low,reports,abs_le]
  repeat' apply And.intro
  all_goals linarith only [hd,hq.1,hq.2,h₁,h₂,h₃,h₄]

theorem witness_powers (q b : ℝ) :
    powers (high q b) 1=powers (low q b) 1 ∧ powers (high q b) 2=powers (low q b) 2 := by
  simp [high,low,powers,testSum]
  constructor <;> ring

theorem witness_gap (c q b : ℝ) : total c (high q b)-total c (low q b)=span c q b := by
  have h := parameter_gap c 0 q b (1-q)
  simp only [add_zero,zero_add,show (1-b)*q+(1-q)=1-b*q by ring,
    show q+(1-q)=1 by ring] at h
  exact h.symm

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.high_valid
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.low_valid
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.common_reports
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.witness_powers
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.witness_gap
