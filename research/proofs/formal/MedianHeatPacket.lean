import MedianHeatExample

/-! Physical interval output and exact endpoint feasibility. These calculations use only the band, time, target, and rational tolerance. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Transfer.Compact.Packet
variable (I : Input 0) (hi : I.ok=true) (ht : 0<I.time)
variable {E : ℚ}

def scaleValue (I : Input 0) (z : ℚ) := amplitude I.lo I.hi I.time*(z/2)
def heatBox (I : Input 0) (δ : ℚ) (j : ℕ) :=
  let P := bounds (ratio I.lo I.hi) (reach δ) j
  (scaleValue I P.1,scaleValue I P.2)

theorem scale_cast (z : ℚ) :
    (scaleValue I z:ℝ)=amplitude (I.lo:ℝ) I.hi I.time*((z:ℝ)/2) := by
  simp [scaleValue,amp_cast]

include hi in
theorem heat_bracket (hd : 0≤δ) (j : ℕ) :
    ((heatBox I δ j).1:ℝ)≤allowance I δ ∧ allowance I δ≤((heatBox I δ j).2:ℝ) := by
  have hp := amp_nonneg (open_domain I hi) (Rat.cast_nonneg (K:=ℝ) |>.mpr
    (of_decide_eq_true hi).2.2.1)
  obtain ⟨hl,hu,_⟩ := certified (ratio_valid I hi) (reach_valid hd) j
  rw [ratio_cast,reach_cast] at hl hu
  dsimp only [heatBox]
  rw [scale_cast,scale_cast]
  exact ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by norm_num)) hp,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu (by norm_num)) hp⟩

include hi ht in
theorem all_widths (h : pass I hi (1/4) E=true) (hd : 0≤d) :
    risk I.lo I.hi I.time d≤(E:ℝ) := by
  have hu := (pass_spec I hi ht (by norm_num : (0:ℚ)≤1/4)).mp h
  simp only [allowance,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hu
  exact (maximum (open_domain I hi) (Rat.cast_nonneg.mpr ht.le) hd).trans hu

include hi ht in
theorem largest_width (he : 0≤E) (h : pass I hi (1/4) E=false) :
    ∃ w : ℝ, IsGreatest {d : ℝ | 0≤d ∧ risk I.lo I.hi I.time d≤(E:ℝ)} w ∧
      ∀ j, Transfer.Compact.Fits (1/4) w j (widthBox I hi E j) := by
  obtain ⟨w,hw⟩ := (width_plan I hi ht he h).exists
  exact ⟨w,⟨⟨hw.1.1,hw.2.le⟩,fun _ hd => (threshold_iff (open_domain I hi)
    (Rat.cast_pos.mpr ht) hw hd.1).mp hd.2⟩,width_box I hi ht hw⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scale_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.heat_bracket
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.all_widths
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.largest_width
