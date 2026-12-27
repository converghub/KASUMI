import MedianHeatFamily

/-! A six-level improvement for the calibration example. The third-moment extremizers at the first failing width would miss the violation of the heat target. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Transfer.Compact.Packet
def sampleInput : Input 0 := ⟨1,2,130,1/128,fun i => Fin.elim0 i⟩

theorem sample_valid : sampleInput.ok=true := by
  rw [Input.ok,decide_eq_true_eq]
  norm_num [sampleInput,Input.clock]

theorem sample_time : 0<sampleInput.time := by norm_num [sampleInput]

theorem sample_goal : need sampleInput (1/16)=24/5005 := by
  norm_num [need,sampleInput,Input.B,Input.D,Transfer.heatGap,Transfer.state]

theorem sample_risk (d : ℝ) :
    risk 2 130 (1/128) d=peak (5/128) (reach d)/512 := by
  rw [risk,error,show ratio (2:ℝ) 130=5/128 by norm_num [ratio]]
  norm_num [amplitude]
  ring

theorem sample_pass : risk 2 130 (1/128) (1/512)≤1/220 := by
  have h := ceiling (by norm_num : (0:ℝ)<5/128)
    (by norm_num : (1:ℝ)/256∈Icc (0:ℝ) (1/2))
  rw [sample_risk,show reach (1/512:ℝ)=1/256 by norm_num [reach]]
  norm_num [fall,pole] at h
  linarith only [h]

theorem sample_split : span (5/128:ℝ) (1/128) (1/2)/512=6644640/1476575177 ∧
    span (5/128:ℝ) (1/128) (1/8)/512=191450976/27742094275 ∧
    (6644640:ℝ)/1476575177<24/5005 ∧ (24:ℝ)/5005<191450976/27742094275 := by
  norm_num [span,gap,fall,pole]

theorem sample_fail : 24/5005<risk 2 130 (1/128) (1/256) := by
  have h := fixed_optimum (by norm_num : (0:ℝ)<5/128)
    (by norm_num : (1:ℝ)/128∈Icc (0:ℝ) (1/2)) (by norm_num : (1:ℝ)/8∈Icc (0:ℝ) 1)
  rw [sample_risk,show reach (1/256:ℝ)=1/128 by norm_num [reach]]
  linarith only [h,sample_split.2.1,sample_split.2.2.2]

theorem sample_minimum :
    exponent sampleInput sample_valid sample_time (24/5005) (by norm_num)=9 := by
  have h := exponent_exact sampleInput sample_valid sample_time
    (by norm_num : (0:ℚ)<24/5005)
  have he (j : ℕ) :
      risk 2 130 (1/128) (quantum j)≤24/5005 ↔
      exponent sampleInput sample_valid sample_time (24/5005) (by norm_num)≤j := by
    have ht := h j
    rw [pass_spec sampleInput sample_valid sample_time (quantum_pos j).le,allowance] at ht
    simpa only [show sampleInput.lo=2 by rfl,show sampleInput.hi=130 by rfl,
      show sampleInput.time=1/128 by rfl,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using ht
  have ha := he 9
  have hb := he 8
  rw [show (quantum 9:ℝ)=1/512 by norm_num [quantum]] at ha
  rw [show (quantum 8:ℝ)=1/256 by norm_num [quantum]] at hb
  exact le_antisymm (ha.mp (sample_pass.trans (by norm_num)))
    (Nat.succ_le_of_lt (lt_of_not_ge (hb.not.mp (not_le.mpr sample_fail))))

theorem sample_old :
    Median.exponent (1/131072) (by norm_num)=15 ∧
    FiniteWidth.CubicWindow.target (1/16:ℚ)=1/131072 := by
  have ha := Median.exponent_exact (by norm_num : (0:ℚ)<1/131072) 15
  have hb := Median.exponent_exact (by norm_num : (0:ℚ)<1/131072) 14
  have hp : Median.accepts (quantum 15) (1/131072)=true := by
    norm_num [quantum,Median.accepts,Median.radius,amount,reach,min_def]
  have hf : Median.accepts (quantum 14) (1/131072)=false := by
    norm_num [quantum,Median.accepts,Median.radius,amount,reach,min_def]
  have hh := hb.not.mp (by rw [hf];decide)
  exact ⟨le_antisymm (ha.mp hp) (Nat.succ_le_of_lt (lt_of_not_ge hh)),
    by norm_num [FiniteWidth.CubicWindow.target]⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_valid
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_time
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_goal
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_risk
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_pass
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_split
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_fail
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_minimum
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.sample_old
