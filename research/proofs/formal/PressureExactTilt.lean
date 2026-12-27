import PressureExactTrace

/-! Choose the opposite endpoint of the final supporting line. Interior slopes are cancelled by a rational mixture. On a boundary, the outward sign alone suffices. -/
namespace Kasumi.PressureExact
open PressureWork

def side (w : Window) (d : ℚ) := if 0<d then w.high else w.low

def tilt (o : Reader) (w : Window) (d : ℚ) :=
  if 0<d then
    if w.high<1 then d/(d-(o w.high).slope) else 0
  else if d<0 ∧ 0<w.low then d/(d-(o w.low).slope) else 0

def Drift (s b r d e : ℝ) := (s-b)*((1-r)*d+r*e)

theorem ratio_cancel {d e : ℚ} (he : d ≠ e)
    (h₀ : 0 ≤ d/(d-e)) (h₁ : d/(d-e) ≤ 1) (b : ℚ) :
    ((d/(d-e):ℚ):ℝ) ∈ Domain ∧
    ∀ s ∈ Domain, Drift s b ((d/(d-e):ℚ):ℝ) d e ≤ 0 := by
  refine ⟨⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩,fun s _ => ?_⟩
  have hz : (1-d/(d-e))*d+d/(d-e)*e = 0 := by
    field_simp [sub_ne_zero.mpr he]
    ring
  rw [Drift,show (1-((d/(d-e):ℚ):ℝ))*(d:ℝ)+((d/(d-e):ℚ):ℝ)*e=0 by exact_mod_cast hz,
    mul_zero]

variable {x : ℝ} {w : Window} (h : Contains x w)
include h

theorem side_inside (d : ℚ) : side w d ∈ Set.Icc w.low w.high := by
  unfold side
  split
  · exact ⟨(window_order h).le,le_rfl⟩
  exact ⟨le_rfl,(window_order h).le⟩

theorem side_gain (t d : ℚ) : gain w t d = (side w d-t)*d := by
  unfold side gain
  split
  · rename_i hd
    exact max_eq_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (window_order h).le _) hd.le)
  rename_i hd
  exact max_eq_left (mul_le_mul_of_nonpos_right
    (sub_le_sub_right (window_order h).le _) (le_of_not_gt hd))

variable {F : ℝ → ℝ} {o : Reader} {M : ℝ}
    (hc : Calibrated F o M) (hx : x ∈ Domain) (hp : PeakAt F x)

include hc hx hp

theorem tilt_spec (d : ℚ) :
    (tilt o w d : ℝ) ∈ Domain ∧
    ∀ s ∈ Domain, Drift s (side w d) (tilt o w d) d (o (side w d)).slope ≤ 0 := by
  by_cases hd : 0<d
  · rw [tilt,side,if_pos hd,if_pos hd]
    by_cases hr : w.high<1
    · rw [if_pos hr]
      have he := high_slope hc hx hp h hr
      have hh := sub_pos.mpr (he.trans_lt hd)
      exact ratio_cancel (he.trans_lt hd).ne' (div_nonneg hd.le hh.le)
        ((div_le_iff₀ hh).mpr (by linarith only [he])) _
    rw [if_neg hr,Rat.cast_zero,le_antisymm h.high (le_of_not_gt hr),Rat.cast_one]
    refine ⟨⟨le_rfl,zero_le_one⟩,fun s hs => ?_⟩
    simp only [Drift,sub_zero,one_mul,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (by exact_mod_cast hd.le)
  rw [tilt,side,if_neg hd,if_neg hd]
  by_cases ha : d<0 ∧ 0<w.low
  · rw [if_pos ha]
    have he := low_slope hc hx hp h ha.2
    have hh := sub_neg.mpr (ha.1.trans_le he)
    exact ratio_cancel (ha.1.trans_le he).ne (div_nonneg_of_nonpos ha.1.le hh.le)
      ((div_le_iff_of_neg hh).mpr (by linarith only [he])) _
  rw [if_neg ha,Rat.cast_zero]
  refine ⟨⟨le_rfl,zero_le_one⟩,fun s hs => ?_⟩
  simp only [Drift,sub_zero,one_mul,zero_mul,add_zero]
  rcases (le_of_not_gt hd).eq_or_lt with he|he
  · simp [he]
  have hz := le_antisymm (le_of_not_gt (fun h' => ha ⟨he,h'⟩)) h.low
  rw [hz,Rat.cast_zero,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hs.1 (by exact_mod_cast he.le)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.ratio_cancel
#print axioms Kasumi.PressureExact.side_inside
#print axioms Kasumi.PressureExact.side_gain
#print axioms Kasumi.PressureExact.tilt_spec
