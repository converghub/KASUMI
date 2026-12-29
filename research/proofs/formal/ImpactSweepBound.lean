import ImpactPitch

/-! Lower separation of two endpoint pressures. The loss in the
inverse constant is at most reciprocal in the impedance span. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def sweepGain (o : Shot) (L : Load) :=
  minorScale o * ((o.piston/3)/softSlope o L) * (o.piston/softSlope o L) * gapBound o L

def sweepPrice (o : Shot) (L : Load) := 2 * softMismatch o L * softSlope o L / sweepGain o L

def sweepHeat (o : Shot) (L : Load) := stiffThermal o * sweepPrice o L

variable {o : Shot} {L : Load} {a b : Fluid} {k e : ℝ}
    (h : narrow o L) (hk : k ∈ Ioc (1:ℝ) (3/2))

include h in
theorem sweep_gain_pos : 0 < sweepGain o L := by
  have u := piston_pos o
  have v := slope_pos o L
  exact mul_pos (mul_pos (mul_pos (minor_scale_pos o) (div_pos (by positivity) v))
    (div_pos u v)) (gap_pos (narrow_soft h))

include h in
theorem sweep_price_pos : 0 < sweepPrice o L :=
  div_pos (mul_pos (mul_pos zero_lt_two (mismatch_pos (narrow_soft h))) (slope_pos o L))
    (sweep_gain_pos h)

include h in
theorem sweep_heat_pos : 0 < sweepHeat o L :=
  mul_pos (stiff_thermal_pos o) (sweep_price_pos h)

include h hk

theorem sweep_pair : Separated o L (sweep L k) k :=
  ⟨hk.1,(sweep_Z L hk.1.le le_rfl).ge,(sweep_Z L hk.1.le o.rise.le).ge,
    sweep_soft h (Ioc_subset_Icc_self hk)⟩

theorem sweep_lower : sweepGain o L * (k-1) ≤ designGain o L (sweep L k) k := by
  have u := Ioc_subset_Icc_self hk
  have hm := (sweep_mismatch h u).1
  have h₀ := piston_pos o
  have hx : (o.piston/3)/softSlope o L ≤ gapBound o (sweep L k) :=
    div_le_div₀ ((div_pos h₀ (by norm_num : (0:ℝ)<3)).le.trans hm) hm
      (slope_pos o (sweep L k)) (sweep_slope u o L)
  unfold designGain pairGain
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (minor_scale_pos o).le)
      (pitch_pos (sweep_pair h hk)).le) (gap_pos (narrow_soft h)).le)
  unfold pitch sweepGain
  exact le_of_eq (by ring)

theorem sweep_estimate (ha : Fits o a) (hb : Fits o b)
    (h₁ : |signal o L b-signal o L a| ≤ e)
    (h₂ : |swept o L b k-swept o L a k| ≤ e) :
    |b.g.γ-a.g.γ| ≤ sweepPrice o L * (e/(k-1)) := by
  have u := Ioc_subset_Icc_self hk
  have hm := sweep_mismatch h u
  have hs := sweep_slope u o L
  have he := (abs_nonneg _).trans h₁
  have hy := mismatch_pos (narrow_soft h)
  have hw := (mul_le_mul_of_nonneg_right (sweep_lower h hk) (abs_nonneg (b.g.γ-a.g.γ))).trans
    ((joint_inverse (sweep_pair h hk) ha hb).trans
      (tolerance_mono (narrow_soft h) (sweep_pair h hk).soft h₁ h₂))
  have hz := mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (slope_pos o L).le he)
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs he) hy.le
  rw [sweepPrice,div_mul_div_comm,le_div_iff₀ (mul_pos (sweep_gain_pos h) (sub_pos.mpr hk.1))]
  rw [tolerance] at hw
  linarith only [hw,hz,hl]

theorem sweep_heat_estimate (ha : Fits o a) (hb : Fits o b)
    (h₁ : |signal o L b-signal o L a| ≤ e)
    (h₂ : |swept o L b k-swept o L a k| ≤ e) :
    |b.heat o.d-a.heat o.d| ≤ sweepHeat o L * (e/(k-1)) := by
  have he := sweep_estimate h hk ha hb h₁ h₂
  rw [sweepHeat,mul_assoc]
  exact (heat_modulus ha hb he).trans (stiff_breadth o ((abs_nonneg _).trans he))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.sweep_gain_pos
#print axioms Kasumi.Impact.Echo.sweep_price_pos
#print axioms Kasumi.Impact.Echo.sweep_heat_pos
#print axioms Kasumi.Impact.Echo.sweep_pair
#print axioms Kasumi.Impact.Echo.sweep_lower
#print axioms Kasumi.Impact.Echo.sweep_estimate
#print axioms Kasumi.Impact.Echo.sweep_heat_estimate
