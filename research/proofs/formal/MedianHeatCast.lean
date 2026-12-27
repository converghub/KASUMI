import MedianHeatTangent
import MedianHeatPhysical

/-! The rational calculations agree with the real score, objective, candidate, and acceptance tests. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {C Q W E Z A H T : ℚ}

theorem span_cast (x : ℚ) : ((span C Q x:ℚ):ℝ)=span (C:ℝ) Q x := by
  simp [span,gap,fall,pole]

theorem score_cast (x : ℚ) : ((score C Q x:ℚ):ℝ)=score (C:ℝ) Q x := by
  simp [score,secant,kernel,left,right,pole]

theorem bound_cast (x y : ℚ) : ((bound C Q x y:ℚ):ℝ)=bound (C:ℝ) Q x y := by
  simp [bound,span_cast,score_cast]

theorem ratio_cast : ((ratio A H:ℚ):ℝ)=ratio (A:ℝ) H := by simp [ratio]

theorem amp_cast : ((amplitude A H T:ℚ):ℝ)=amplitude (A:ℝ) H T := by simp [amplitude]

theorem reach_cast : ((reach δ:ℚ):ℝ)=reach (δ:ℝ) := by simp [reach]

theorem candidate_cast (a b c d e : ℚ) :
    ((candidate a b c d e:ℚ):ℝ)=candidate (a:ℝ) b c d e := by
  simp [candidate,elim0,elim1,rem2,rem1,rem0]

theorem trial_cast : ((trial C Q E:ℚ):ℝ)=trial (C:ℝ) Q E := by
  dsimp only [trial]
  rw [candidate_cast]
  simp [penalty,level,firstQ,secondQ,fall,pole]

def exactHit (C Q E : ℚ) :=
  if Q=0 then decide (E=0)
  else
    let z := trial C Q E
    decide (Q≤z ∧ z≤1/2 ∧ score C Q z=0 ∧ span C Q z=E)

theorem cast_half (x : ℚ) : (x:ℝ)≤1/2 ↔ x≤1/2 := by
  rw [←Rat.cast_le (K:=ℝ)]
  norm_num

theorem hit_iff (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2)) :
    exactHit C Q E=true ↔ peak C Q=(E:ℝ) := by
  rw [exactHit]
  split
  · rename_i h
    rw [h,Rat.cast_zero,peak_zero,decide_eq_true_eq,eq_comm (a:=(0:ℝ)),Rat.cast_eq_zero]
  rename_i h
  have hp : (Q:ℝ)∈Ioc (0:ℝ) (1/2) := ⟨lt_of_le_of_ne hq.1 (by exact_mod_cast Ne.symm h),hq.2⟩
  rw [←contact_iff hc hp,contact]
  dsimp only
  rw [decide_eq_true_eq,←trial_cast,←score_cast,←span_cast,cast_half]
  norm_cast

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.span_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.score_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.bound_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ratio_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.amp_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.reach_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.candidate_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.trial_cast
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.cast_half
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.hit_iff
