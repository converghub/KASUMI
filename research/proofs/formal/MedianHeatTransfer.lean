import MedianHeatThreshold

/-! The previous six-component target is a difference of reciprocal sums on a shortened band. At full length it equals saturation. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {A : Range}

def baseline (c x : ℝ) := pole c+2*pole (c+3*x/4)-2*pole (c+x/4)-pole (c+x)

theorem baseline_gap (c x : ℝ) : baseline c x=gap c (x/2) (1/2) (x/2) := by
  unfold baseline gap fall
  rw [show c+(1-1/2)*(x/2)=c+x/4 by ring,
    show c+1/2*(x/2)=c+x/4 by ring,
    show c+x/4+x/2=c+3*x/4 by ring,
    show c+3*x/4+1/2*(x/2)=c+x by ring]
  ring

theorem third_state (b d : ℝ) : (Transfer.state b d 3).1=(b+d)*(b+3*d) := by
  norm_num [Transfer.state]
  ring

theorem third_value (hb : 0<b) (hd : 0≤d) :
    Transfer.heatGap 3 b d=pole b+2*pole (b+3*d)-2*pole (b+d)-pole (b+4*d) := by
  rw [Transfer.heatGap,third_state]
  have h₁ : 0<b+3*d := by positivity
  have h₂ : 0<b+d := by positivity
  have h₃ : 0<b+4*d := by positivity
  unfold pole
  norm_num
  field_simp
  ring

theorem scale_pole (b s z : ℝ) (hs : 0<s) : s*pole (b+s*z)=pole (b/s+z) := by
  rw [pole,pole]
  rw [show b/s+z=(b+s*z)/s by field_simp;ring]
  rw [div_div_eq_mul_div,one_mul,mul_div_assoc',mul_one]

theorem scaled_baseline (hb : 0<b) (hs : 0<s) (hx : 0≤x) :
    s*Transfer.heatGap 3 b (s*x/4)=baseline (b/s) x := by
  rw [third_value hb (show 0≤s*x/4 by positivity),baseline]
  rw [show b+3*(s*x/4)=b+s*(3*x/4) by ring,
    show b+s*x/4=b+s*(x/4) by ring,
    show b+4*(s*x/4)=b+s*x by ring,
    ←scale_pole b s _ hs,←scale_pole b s _ hs,←scale_pole b s _ hs]
  rw [show pole (b/s)=s*pole b by simpa using (scale_pole b s 0 hs).symm]
  ring

theorem goal_formula (ha : A.lo<A.hi) (hx : x∈Icc (0:ℝ) 1) (t : ℝ) :
    rateGoal A 3 t (inflate A x)=amplitude A.lo A.hi t*(baseline (ratio A.lo A.hi) x/2) := by
  have hb : 0<A.lo+3 := by linarith only [A.strong]
  have hs := sub_pos.mpr ha
  rw [rateGoal,Transfer.axis,Transfer.cutoff_value (by decide) (inflate_admits A hx),
    Transfer.base,inflate,add_sub_cancel_left,ratio,←scaled_baseline hb hs hx.1,amplitude]
  field_simp
  ring

theorem saturated_goal (ha : A.lo<A.hi) (h : 1/4≤d) (t : ℝ) :
    risk A.lo A.hi t d=rateGoal A 3 t A.hi := by
  have hh := goal_formula ha (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) t
  rw [show inflate A 1=A.hi by unfold inflate;ring,baseline_gap] at hh
  rw [hh,risk_saturated ha h,span,show (1:ℝ)-1/2=1/2 by norm_num,mul_div_assoc]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.baseline_gap
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.third_state
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.third_value
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scale_pole
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scaled_baseline
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.goal_formula
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.saturated_goal
