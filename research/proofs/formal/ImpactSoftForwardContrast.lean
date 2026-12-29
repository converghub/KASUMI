import ImpactSoftForwardInverse

/-! A dimensionless mismatch for both sides of the impedance match.
For a fixed shot the upper constant is uniform over all loads. The same
holds for the lower constant over loads passing the quarter test. This
includes both sides of matching and the match itself. -/
noncomputable section
namespace Kasumi.Impact.Echo

def relativeMismatch (o : Shot) (L : Load) :=
  |L.Z o.d - o.Z| / max (L.Z o.d) o.Z

def contrastUpper (o : Shot) :=
  max (8 * scale o * (halfWidth o)^2 * o.Z) (stiffForward o * o.piston)

def contrastLower (o : Shot) :=
  min (quarterGain o * o.piston) (o.piston / stiffPenalty o)

theorem penalty_pos (o : Shot) : 0 < stiffPenalty o :=
  div_pos (mul_pos (by norm_num) (pow_pos (stiff_wall_pos o) 3))
    (mul_pos (mul_pos (stiff_density_pos o) o.rise) (sq_pos_of_pos o.Z_pos))

theorem contrast_upper_pos (o : Shot) : 0 < contrastUpper o :=
  (mul_pos (stiff_forward_pos o) (piston_pos o)).trans_le (le_max_right _ _)

theorem contrast_lower_pos (o : Shot) : 0 < contrastLower o :=
  lt_min (mul_pos (quarter_gain_pos o) (piston_pos o)) (div_pos (piston_pos o) (penalty_pos o))

theorem relative_nonneg (o : Shot) (L : Load) : 0 ≤ relativeMismatch o L :=
  div_nonneg (abs_nonneg _) (o.Z_pos.le.trans (le_max_right _ _))

theorem relative_lt_one (o : Shot) (L : Load) : relativeMismatch o L < 1 := by
  rw [relativeMismatch,div_lt_one (o.Z_pos.trans_le (le_max_right _ _)),abs_lt]
  constructor
  · linarith only [L.Z_pos o.rise.le,le_max_right (L.Z o.d) o.Z]
  linarith only [o.Z_pos,le_max_left (L.Z o.d) o.Z]

variable {o : Shot} {a b : Fluid} {L : Load}

theorem relative_pos_iff : 0 < relativeMismatch o L ↔ L.Z o.d ≠ o.Z := by
  rw [relativeMismatch,lt_div_iff₀ (o.Z_pos.trans_le (le_max_right _ _)),zero_mul,
    abs_pos,sub_ne_zero]

theorem relative_soft (hs : L.Z o.d < o.Z) :
    softForward o L * softMismatch o L =
      (8 * scale o * (halfWidth o)^2 * o.Z) * relativeMismatch o L := by
  rw [soft_forward_formula,relativeMismatch,max_eq_right hs.le,abs_sub_comm,
    abs_of_pos (sub_pos.mpr hs),mul_assoc _ o.Z,mul_div_cancel₀ _ o.Z_pos.ne']

theorem relative_soft_reverse (hs : L.Z o.d < o.Z) :
    o.piston * relativeMismatch o L ≤ softMismatch o L := by
  have he : softMismatch o L = o.piston * ((o.Z-L.Z o.d)/L.Z o.d) := by
    rw [softMismatch,←neg_sub,←stiffMargin,stiff_margin_formula]
    ring
  rw [he,relativeMismatch,max_eq_right hs.le,abs_sub_comm,abs_of_pos (sub_pos.mpr hs)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (sub_nonneg.mpr hs.le) (L.Z_pos o.rise.le) hs.le) (piston_pos o).le

theorem relative_stiff (hs : o.Z < L.Z o.d) :
    stiffMargin o L = o.piston * relativeMismatch o L := by
  rw [stiff_margin_formula,relativeMismatch,max_eq_left hs.le,abs_of_pos (sub_pos.mpr hs)]

theorem relative_upper (ha : Fits o a) (hb : Fits o b) (L : Load) :
    |signal o L a - signal o L b| ≤ contrastUpper o * relativeMismatch o L * |a.g.γ-b.g.γ| := by
  rcases lt_trichotomy (L.Z o.d) o.Z with h|h|h
  · refine (soft_forward ha hb h).trans ?_
    rw [relative_soft h]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (relative_nonneg o L)) (abs_nonneg _)
  · have he (c : Fluid) (hc : Fits o c) : signal o L c = o.d :=
      ((incident o c).matched L).mpr (h.trans hc.Z.symm)
    rw [he a ha,he b hb,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (contrast_upper_pos o).le (relative_nonneg o L)) (abs_nonneg _)
  refine (stiff_forward ha hb h).trans ?_
  rw [relative_stiff h,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (relative_nonneg o L)) (abs_nonneg _)

theorem relative_lower (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o L) :
    contrastLower o * relativeMismatch o L * |a.g.γ-b.g.γ| ≤ |signal o L a - signal o L b| := by
  rcases lt_trichotomy (L.Z o.d) o.Z with h|h|h
  · refine le_trans ?_ (quarter_inverse ha hb hq h)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (relative_nonneg o L)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (relative_soft_reverse h) (quarter_gain_pos o).le
  · simp only [relativeMismatch,h,sub_self,abs_zero,zero_div,mul_zero,zero_mul]
    exact abs_nonneg _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (relative_nonneg o L)) (abs_nonneg _)).trans ?_
  have hv := mul_le_mul_of_nonneg_left (stiff_inverse hb ha h) (stiff_margin_pos h).le
  rw [←mul_assoc,stiff_factor_cancel h,relative_stiff h] at hv
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀' (penalty_pos o)]
  exact hv

theorem relative_contrast (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o L) :
    let m := relativeMismatch o L * |a.g.γ-b.g.γ|
    let x := |signal o L a - signal o L b|
    contrastLower o * m ≤ x ∧ x ≤ contrastUpper o * m := by
  dsimp only
  rw [←mul_assoc,←mul_assoc]
  exact ⟨relative_lower ha hb hq,relative_upper ha hb L⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.penalty_pos
#print axioms Kasumi.Impact.Echo.contrast_upper_pos
#print axioms Kasumi.Impact.Echo.contrast_lower_pos
#print axioms Kasumi.Impact.Echo.relative_nonneg
#print axioms Kasumi.Impact.Echo.relative_lt_one
#print axioms Kasumi.Impact.Echo.relative_pos_iff
#print axioms Kasumi.Impact.Echo.relative_soft
#print axioms Kasumi.Impact.Echo.relative_soft_reverse
#print axioms Kasumi.Impact.Echo.relative_stiff
#print axioms Kasumi.Impact.Echo.relative_upper
#print axioms Kasumi.Impact.Echo.relative_lower
#print axioms Kasumi.Impact.Echo.relative_contrast
