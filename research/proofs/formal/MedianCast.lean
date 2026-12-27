import MedianList

/-! All branches of the scalar rule commute with the exact embedding of rational inputs in the reals. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

variable {α β : ℚ}

theorem cost_cast (δ : ℚ) : ((radius δ:ℚ):ℝ)=radius (δ:ℝ) := by
  simp [radius,amount,reach]

theorem value_cast (α β ξ : ℚ) : ((value α β ξ:ℚ):ℝ)=value (α:ℝ) (β:ℝ) (ξ:ℝ) := by
  simp [value,pairSum]

theorem gradient_cast (α β ξ : ℚ) :
    ((gradient α β ξ:ℚ):ℝ)=gradient (α:ℝ) (β:ℝ) (ξ:ℝ) := by
  simp [gradient,pairSum]

theorem offset_cast (α β : ℚ) : ((offset α β:ℚ):ℝ)=offset (α:ℝ) (β:ℝ) := by
  simp [offset,pairSum]

theorem upper_cast (α β δ ξ : ℚ) :
    ((upperRule α β δ ξ:ℚ):ℝ)=upperRule (α:ℝ) (β:ℝ) (δ:ℝ) (ξ:ℝ) := by
  simp [upperRule,floorEnd,value_cast,offset_cast,cost_cast]

theorem lower_cast (α β δ ξ : ℚ) :
    ((lowerRule α β δ ξ:ℚ):ℝ)=lowerRule (α:ℝ) (β:ℝ) (δ:ℝ) (ξ:ℝ) := by
  simp [lowerRule,upper_cast]

theorem recover_cast (α β δ ξ : ℚ) :
    ((recover α β δ ξ:ℚ):ℝ)=recover (α:ℝ) (β:ℝ) (δ:ℝ) (ξ:ℝ) := by
  have hd : 1/4≤δ ↔ (1:ℝ)/4≤δ := by
    rw [←Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  have hu : gradient α β (ξ+δ)≤0 ↔ gradient (α:ℝ) (β:ℝ) ((ξ:ℝ)+δ)≤0 := by
    rw [←Rat.cast_nonpos (K:=ℝ),gradient_cast,Rat.cast_add]
  have hl : gradient α β (ξ-δ)≤0 ↔ gradient (α:ℝ) (β:ℝ) ((ξ:ℝ)-δ)≤0 := by
    rw [←Rat.cast_nonpos (K:=ℝ),gradient_cast,Rat.cast_sub]
  simp only [recover,←hd,←hu,←hl]
  split
  · simp [plateau]
  split
  · exact upper_cast ..
  split
  · exact lower_cast ..
  simp [offset_cast,value_cast]

theorem middle_cast (x y z : ℚ) :
    ((middle x y z:ℚ):ℝ)=middle (x:ℝ) (y:ℝ) (z:ℝ) := by
  simp [middle]

theorem digital (h : Carries δ U ξ) (ha : powers U 1=α) (hb : powers U 2=β) :
    |powers U 3/3-((recover α β δ ξ:ℚ):ℝ)|≤((radius δ:ℚ):ℝ) := by
  rw [recover_cast,cost_cast,←ha,←hb]
  exact given_median h

theorem digital_raw (x y z : ℚ) (hu : U.length=3) (h : Lobe.measured δ U [x,y,z])
    (ha : powers U 1=α) (hb : powers U 2=β) :
    |powers U 3/3-((recover α β δ (middle x y z):ℚ):ℝ)|≤((radius δ:ℚ):ℝ) := by
  exact digital (by rw [middle_cast];exact compress hu h) ha hb

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.cost_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.value_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.gradient_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.offset_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.upper_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.lower_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.recover_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.middle_cast
#print axioms Kasumi.Buried.Moment.Higher.Median.digital
#print axioms Kasumi.Buried.Moment.Higher.Median.digital_raw
