import ImpactSoftForward
import ImpactSoftForwardQuarter

/-! One known soft load gives a linear inverse estimate when its velocity
at d/4 passes the quarter test. The release determinant uses d/4 as a
comparison point, with no second measurement at that pressure. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable {o : Shot} {L : Load} {a b R : Fluid}

theorem quarter_response_minor (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    {y : ℝ} (hy : o.d/4 ≤ y) (hd : y < o.d) :
    minorScale o * (b.g.γ-a.g.γ) * (o.d-y) * (y-o.d/4) * (o.d-o.d/4) ≤
      liftSpeed o a (o.d/4) * (response o a y - response o b y) := by
  obtain ⟨hx,hu⟩ := quarter_test_pressure o
  have hm := pressure_minor ha hb hg hx.le hd.le hy
  have hq : liftSpeed o b (o.d/4) ≤ liftSpeed o a (o.d/4) :=
    sub_le_sub_right (response_order ha hb hg le_rfl hu).le _
  have hc := mul_le_mul_of_nonneg_right hq (liftSpeed_pos ha (hx.le.trans hy) hd).le
  unfold liftSpeed at hm hc ⊢
  linarith only [hm,hc]

theorem quarter_signal_change (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hq : quarterGate o L) (hs : L.Z o.d < o.Z) :
    response o a (signal o L a) - response o b (signal o L a) ≤
      quarterSlope o * (signal o L a - signal o L b) := by
  have hy := (quarter_signal hb hq).le
  have h := (falls ha hb hg hs hy).le
  have he := quarter_residual hb hq hy h (soft_rise ha hs).le
  unfold signal at he ⊢
  rw [Incident.star_eq,sub_zero,release_identity,
    (transmitted L ((incident o a).star_pos L).le).mp rfl] at he
  exact he

theorem quarter_ordered_inverse (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hq : quarterGate o L) (hs : L.Z o.d < o.Z) :
    quarterGain o * softMismatch o L * (b.g.γ-a.g.γ) ≤ signal o L a - signal o L b := by
  have hy := quarter_signal ha hq
  have hd : signal o L a < o.d := soft_rise ha hs
  have hp := quarter_slope_pos o
  have hm := quarter_response_minor ha hb hg hy.le hd
  have hu := mul_le_mul (quarter_lift_ceiling ha hq hs)
    (quarter_signal_change ha hb hg hq hs)
    (sub_nonneg.mpr (response_order ha hb hg hy.le hd).le)
    (mul_pos (mul_pos zero_lt_two hp) (sub_pos.mpr hy)).le
  have hv : minorScale o * (o.d-o.d/4) * (b.g.γ-a.g.γ) * (o.d-signal o L a) ≤
      2 * (quarterSlope o)^2 * (signal o L a - signal o L b) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hy)
    linarith only [hm.trans hu]
  have hk := mul_le_mul_of_nonneg_left (quarter_separation ha hq hs)
    (mul_pos (mul_pos (minor_scale_pos o) (sub_pos.mpr (quarter_test_pressure o).2))
      (sub_pos.mpr hg)).le
  rw [quarterGain,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos zero_lt_two (pow_pos hp 3))]
  linarith only [hk,mul_le_mul_of_nonneg_right hv hp.le]

theorem quarter_inverse (ha : Fits o a) (hb : Fits o b)
    (hq : quarterGate o L) (hs : L.Z o.d < o.Z) :
    quarterGain o * softMismatch o L * |a.g.γ-b.g.γ| ≤ |signal o L a-signal o L b| := by
  rcases lt_trichotomy a.g.γ b.g.γ with h|h|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    exact (quarter_ordered_inverse ha hb h hq hs).trans (le_abs_self _)
  · rw [h,sub_self,abs_zero,mul_zero]
    exact abs_nonneg _
  rw [abs_of_pos (sub_pos.mpr h),abs_sub_comm (signal o L a)]
  exact (quarter_ordered_inverse hb ha h hq hs).trans (le_abs_self _)

theorem quarter_read_inverse (ha : Fits o a) (hb : Fits o b)
    (hq : quarterGate o R.load) (hs : R.load.Z o.d < o.Z) (L : Load) :
    quarterGain o * softMismatch o R.load * |a.g.γ-b.g.γ| ≤
      stiffTransfer o R L * |read o a R L-read o b R L| :=
  (quarter_inverse ha hb hq hs).trans (stiff_read_inverse hb ha R L)

theorem quarter_contrast (ha : Fits o a) (hb : Fits o b)
    (hq : quarterGate o L) (hs : L.Z o.d < o.Z) :
    let r := softMismatch o L * |a.g.γ-b.g.γ|
    let x := |signal o L a - signal o L b|
    quarterGain o * r ≤ x ∧ x ≤ softForwardCap o * r := by
  dsimp only
  rw [←mul_assoc,←mul_assoc]
  exact ⟨quarter_inverse ha hb hq hs,(soft_forward ha hb hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (soft_forward_cap hs)
      (mismatch_pos hs).le) (abs_nonneg _))⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.quarter_response_minor
#print axioms Kasumi.Impact.Echo.quarter_signal_change
#print axioms Kasumi.Impact.Echo.quarter_ordered_inverse
#print axioms Kasumi.Impact.Echo.quarter_inverse
#print axioms Kasumi.Impact.Echo.quarter_read_inverse
#print axioms Kasumi.Impact.Echo.quarter_contrast
