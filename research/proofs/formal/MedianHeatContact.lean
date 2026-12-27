import MedianHeatPenalty
import MedianHeatEliminate
import MedianHeatPeak

/-! If a positive-width budget equals the optimum, a rational formula recovers the exact split from the budget. Testing that split also rejects spurious roots. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def trial {K : Type} [_root_.Field K] (c q B : K) :=
  let W := penalty c q B
  candidate W.a W.b W.c W.d W.e

def contact {K : Type} [_root_.Field K] [LinearOrder K] (c q B : K) : Prop :=
  let b := trial c q B
  q≤b ∧ b≤1/2 ∧ score c q b=0 ∧ span c q b=B

theorem side_values (c q : ℝ) : span c q 0=0 ∧ span c q 1=0 := by
  constructor
  · rw [symmetry]
    simp [span,gap,fall]
  simp [span,gap,fall]

theorem leading_neg (hc : 0<c) (hq : q∈Ioc (0:ℝ) (1/2)) (hb : b∈Icc (0:ℝ) 1) :
    (penalty c q (span c q b)).a<0 := by
  have h := unit_of_half ⟨hq.1.le,hq.2⟩
  obtain ⟨hx,hy⟩ := quad_pos hc h hb
  have hu : 0<1-q := by linarith only [hq.2]
  have hv := div_pos hq.1 hx
  have hw := div_pos hu hy
  simp only [penalty,level,firstQ,secondQ]
  rw [span_value hc h hb]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith only [hv,hw]) (pow_pos hu _)) (pow_pos hq.1 _)

theorem trial_at_peak (hc : 0<c) (hq : q∈Ioc (0:ℝ) (1/2)) :
    trial c q (peak c q)=splitAt c q := by
  have h : q∈Icc (0:ℝ) (1/2) := ⟨hq.1.le,hq.2⟩
  have ht := unit_of_half h
  have hr := split_root hc h
  have hb := root_range h hr
  have hp : 0<peak c q := by
    rw [←peak_zero c]
    exact peak_strict hc le_rfl hq.1 hq.2
  have hx : 0<poly (penalty c q (peak c q)) 0 := by
    have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    obtain ⟨hx,hy⟩ := quad_pos hc ht hz
    rw [penalty_value hc ht hz,(side_values c q).1,sub_zero]
    exact mul_pos (mul_pos hp hx) hy
  have hy : 0<poly (penalty c q (peak c q)) 1 := by
    have hz : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    obtain ⟨hx,hy⟩ := quad_pos hc ht hz
    rw [penalty_value hc ht hz,(side_values c q).2,sub_zero]
    exact mul_pos (mul_pos hp hx) hy
  have hi : splitAt c q∈Ioo (0:ℝ) 1 :=
    ⟨hq.1.trans_le hr.1.1,by linarith only [hr.1.2]⟩
  have h₁ : poly (penalty c q (peak c q)) (splitAt c q)=0 := by
    rw [penalty_value hc ht hb,peak,sub_self,zero_mul,zero_mul]
  have h₂ : diff (penalty c q (peak c q)) (splitAt c q)=0 := by
    rw [peak,penalty_diff hc ht hb,hr.2,mul_zero,zero_mul,zero_mul]
  exact repeated (leading_neg hc hq hb) hx hy hi h₁ h₂

theorem contact_iff (hc : 0<c) (hq : q∈Ioc (0:ℝ) (1/2)) :
    contact c q B ↔ peak c q=B := by
  have h : q∈Icc (0:ℝ) (1/2) := ⟨hq.1.le,hq.2⟩
  unfold contact
  dsimp only
  constructor
  · rintro ⟨hl,hu,hs,he⟩
    have hr : root c q (trial c q B) := ⟨⟨hl,hu⟩,hs⟩
    have hf := (single_root hc h).unique (split_root hc h) hr
    rw [peak,hf,he]
  rintro rfl
  have hr := split_root hc h
  rw [trial_at_peak hc hq]
  exact ⟨hr.1.1,hr.1.2,hr.2,rfl⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.side_values
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.leading_neg
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.trial_at_peak
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.contact_iff
