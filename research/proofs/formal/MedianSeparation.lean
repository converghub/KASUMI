import MedianOptimum

/-! Below one quarter, even arbitrary nonlinear processing of all raw reports cannot achieve the median risk if correction by the exact sums must be linear. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

open FiniteWidth

theorem separating_point (hh : 0<h) (hu : h<1/2) :
    let z := h*(1-h)
    z/4<CubicWindow.curve (CubicWindow.choiceD h (z/4)) z := by
  have hp : 0<h*(1-h) := mul_pos hh (by linarith only [hu])
  have hq : h*(1-h)<1/4 := by linarith only [sq_pos_of_pos (sub_pos.mpr hu)]
  have he : CubicWindow.choiceD h (h*(1-h)/4)=(1-h*(1-h))/4 := by
    rw [CubicWindow.choiceD]
    field_simp
    ring
  dsimp only
  rw [he,CubicWindow.curve]
  linarith only [mul_pos (mul_pos hp (show 0<1-h*(1-h) by linarith only [hq])) (sub_pos.mpr hq)]

theorem strict_floor (hh : 0<h) (hu : h<1/2) (he : Offered 2 h B) :
    h*(1-h)/4<B := by
  by_contra! hf
  obtain ⟨p,hp,hb⟩ := he
  have hz := CubicWindow.envelope_forced (A:=h*(1-h)/4)
    ⟨p,hp,budget_up hb hf⟩ hh (by linarith only [hu])
  exact (not_le_of_gt (separating_point hh hu)) (hz _
    ⟨mul_nonneg hh.le (by linarith only [hu]),by linarith only [sq_nonneg h]⟩)

theorem flexible_strict (hd : 0<d) (hu : d<1/4) (hm : 0<m)
    (he : CubicWindow.Solvable true m d B) : radius d<B := by
  have hf : Offered 2 (2*d) (2*B) := (CubicWindow.signal_exact true hm hd).mp he
  have hr := strict_floor (by positivity : 0<2*d) (by linarith only [hu]) hf
  rw [cost_narrow hu.le]
  linarith only [hr]

theorem flexible_plateau (hd : 1/4≤d) (hm : 0<m) :
    CubicWindow.Solvable true m d B ↔ radius d≤B := by
  have hp : 0<d := by linarith only [hd]
  rw [CubicWindow.signal_exact true hm hp,cost_wide hd]
  change Offered 2 (2*d) (2*B) ↔ _
  rw [CubicWindow.long_iff (by linarith only [hd])]
  constructor <;> intro h <;> linarith only [h]

theorem direct_strict (hd : 0<d) (hm : 0<m) (he : CubicWindow.Solvable false m d B) :
    radius d<B := by
  have hf : Offered 2 d B := (CubicWindow.signal_exact false hm hd).mp he
  rcases le_total d (1/4) with hu|hu
  · rw [cost_narrow hu]
    have ht := CubicWindow.hard_floor hf hd (by linarith only [hu])
    linarith only [ht,sq_pos_of_pos hd]
  obtain ⟨p,hp,hb⟩ := hf
  have ht := CubicWindow.hard_floor ⟨p,hp,budget_down hb hu⟩ (by norm_num) (by norm_num)
  rw [cost_wide hu]
  linarith only [ht]

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.separating_point
#print axioms Kasumi.Buried.Moment.Higher.Median.strict_floor
#print axioms Kasumi.Buried.Moment.Higher.Median.flexible_strict
#print axioms Kasumi.Buried.Moment.Higher.Median.flexible_plateau
#print axioms Kasumi.Buried.Moment.Higher.Median.direct_strict
