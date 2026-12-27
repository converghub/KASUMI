import MedianHeatSurface

/-! A single, strictly decreasing score selects the worst split. Its zero lies between the median separation and one half. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def root (c q b : ℝ) := b∈Icc q (1/2) ∧ score c q b=0

theorem unit_of_half (hq : q∈Icc (0:ℝ) (1/2)) : q∈Icc (0:ℝ) 1 :=
  ⟨hq.1,by linarith only [hq.2]⟩

theorem root_range (hq : q∈Icc (0:ℝ) (1/2)) (hb : root c q b) : b∈Icc (0:ℝ) 1 :=
  unit_of_half ⟨hq.1.trans hb.1.1,hb.1.2⟩

theorem start_score (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) : 0≤score c q q := by
  have hx := left_pos hc (unit_of_half hq).2 hq.1
  have hy : left c q q+q≤left c q q+(1-q) := by linarith only [hq.2]
  rw [score,secant,show right c q q=left c q q by unfold left right; ring]
  exact sub_nonneg.mpr (kernel_le hx hx hq.1 le_rfl le_rfl hy hy)

theorem end_score (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) : score c q (1/2)≤0 := by
  have ht := (unit_of_half hq).2
  have hx := left_pos hc ht (by norm_num : (0:ℝ)≤1/2)
  have hy := right_pos hc hq.1 (by norm_num : (1:ℝ)/2≤1)
  have hm : 0≤1-q := sub_nonneg.mpr ht
  have hh : right c q (1/2)*(right c q (1/2)+(1-q))≤
      left c q (1/2)*(left c q (1/2)+q) := by
    unfold left right
    linarith only [hq.2]
  have hp := mul_pos hy (add_pos_of_pos_of_nonneg hy hm)
  rw [score,secant,kernel_diag hx hq.1,kernel_diag hy hm,
    show 2*left c q (1/2)+q=2*right c q (1/2)+(1-q) by unfold left right;ring]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_left (by positivity)
    (pow_pos hp 2) (pow_le_pow_left₀ hp.le hh 2))

theorem kernel_continuous {f : ℝ → ℝ} {S : Set ℝ} (hf : Continuous f)
    (hp : ∀ b∈S, 0<f b) (hh : 0≤h) :
    ContinuousOn (fun b => kernel (f b) (f b) h) S := by
  have hi : ContinuousOn (fun b => pole (f b)) S :=
    continuousOn_const.div hf.continuousOn (fun b hb => (hp b hb).ne')
  have hj : ContinuousOn (fun b => pole (f b+h)) S :=
    continuousOn_const.div (hf.add continuous_const).continuousOn
      (fun b hb => (add_pos_of_pos_of_nonneg (hp b hb) hh).ne')
  exact (hi.add hj).mul (hi.mul hj)

theorem score_continuous (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) :
    ContinuousOn (score c q) (Icc q (1/2)) := by
  have hh := (unit_of_half hq).2
  have hu := kernel_continuous (S:=Icc q (1/2)) (f:=left c q)
    (by unfold left;fun_prop) (fun b hb => left_pos hc hh (hq.1.trans hb.1)) hq.1
  have hv := kernel_continuous (S:=Icc q (1/2)) (f:=right c q)
    (by unfold right;fun_prop) (fun b hb => right_pos hc hq.1 (by linarith only [hb.2]))
      (sub_nonneg.mpr hh)
  exact hu.sub hv

theorem single_root (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) : ∃! b, root c q b := by
  obtain ⟨b,hb,hs⟩ := intermediate_value_Icc' hq.2 (score_continuous hc hq)
    (show (0:ℝ)∈Icc (score c q (1/2)) (score c q q) from ⟨end_score hc hq,start_score hc hq⟩)
  have h : root c q b := ⟨hb,hs⟩
  have hp : q∈Ico (0:ℝ) 1 := ⟨hq.1,by linarith only [hq.2]⟩
  refine ⟨b,h,fun v hv => ?_⟩
  rcases lt_trichotomy v b with he|he|he
  · have hl := score_strict hc hp (root_range hq hv) (root_range hq h) he
    linarith only [hl,hv.2,h.2]
  · exact he
  have hl := score_strict hc hp (root_range hq h) (root_range hq hv) he
  linarith only [hl,hv.2,h.2]

def splitAt (c q : ℝ) := if h : 0<c ∧ q∈Icc (0:ℝ) (1/2) then
  Classical.choose (single_root h.1 h.2).exists else 0

theorem split_root (hc : 0<c) (hq : q∈Icc (0:ℝ) (1/2)) : root c q (splitAt c q) := by
  rw [splitAt,dif_pos (And.intro hc hq)]
  exact Classical.choose_spec (single_root hc hq).exists

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.unit_of_half
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.root_range
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.start_score
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.end_score
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.kernel_continuous
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.score_continuous
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.single_root
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.split_root
