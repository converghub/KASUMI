import ImpactStiffBisect
import ImpactStiffGrowth

/-! Vary the density of a fixed receiving liquid. Use the impedance-matched
density as a reference. The forward transfer estimate stays bounded on
the whole stiff side, and the inverse stays bounded for every prescribed
upper impedance ratio. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable {o : Shot} {R a b : Fluid} {D ρ σ c : ℝ}

def stiffReference (o : Shot) (R : Fluid) :=
  receiver R (required R o.d o.piston) (required_pos R o.rise (piston_pos o))

theorem stiff_reference_match (o : Shot) (R : Fluid) :
    (stiffReference o R).load.Z o.d = o.Z :=
  (matching_density R o _).mpr rfl

theorem stiff_reference_density (hz : o.Z < R.load.Z o.d) :
    (stiffReference o R).ρ < R.ρ := by
  change required R o.d o.piston < R.ρ
  rw [required,Shot.piston,div_div_eq_mul_div,mul_div_cancel_left₀ _ o.rise.ne',
    div_lt_iff₀ (R.K_pos o.rise.le),←R.Z_sq o.rise.le,←R.load_Z]
  exact (sq_lt_sq₀ o.Z_pos.le (R.load.Z_pos o.rise.le).le).mpr hz

theorem stiff_receiver_sound (hD : 0 ≤ D) (hρ : 0 < ρ) (hσ : 0 < σ) (h : ρ ≤ σ) :
    ((receiver R σ hσ).post D hD).c ≤ ((receiver R ρ hρ).post D hD).c := by
  rw [←sq_le_sq₀ (Fluid.c_pos _).le (Fluid.c_pos _).le,sound_level,sound_level]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (zero_lt_one.trans R.g.exponent).le hρ h) (R.level_pos hD).le

theorem stiff_receiver_gain (L : Load) (hD : 0 ≤ D) (hρ : 0 < ρ) (hσ : 0 < σ) (h : ρ ≤ σ) :
    stiffGain (receiver R σ hσ) L D hD ≤ stiffGain (receiver R ρ hρ) L D hD := by
  have hz : (receiver R ρ hρ).Z D ≤ (receiver R σ hσ).Z D :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (R.K_pos hD).le)
  have hv : (receiver R σ hσ).v D ≤ (receiver R ρ hρ).v D :=
    div_le_div_of_nonneg_left hD (Fluid.Z_pos _ hD) hz
  have hp := div_nonneg hD ((receiver R σ hσ).Z_pos hD).le
  have ht := L.Z_mono (max_le_max (le_refl D) (stiff_upper_mono L hp hv))
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 6))
    (div_le_div_of_nonneg_right (stiff_receiver_sound hD hρ hσ h) R.A_pos.le)
    (div_pos (Fluid.c_pos _) R.A_pos).le
    (mul_pos (by norm_num) (L.Z_pos (hD.trans (le_max_left _ _)))).le

def stiffReferenceGain (o : Shot) (R : Fluid) (L : Load) :=
  stiffGain (stiffReference o R) L (stiffRise o) (o.rise.trans (stiff_rise_gt o)).le

theorem stiff_reference_gain_pos (o : Shot) (R : Fluid) (L : Load) :
    0 < stiffReferenceGain o R L :=
  stiff_gain_pos _ _ _

theorem stiff_reference_gain (hz : o.Z < R.load.Z o.d) (L : Load) :
    stiffGain R L (stiffRise o) (o.rise.trans (stiff_rise_gt o)).le ≤
      stiffReferenceGain o R L :=
  stiff_receiver_gain (R := R) L _ (stiffReference o R).density R.density
    (stiff_reference_density hz).le

theorem stiff_reference_transfer (hz : o.Z < R.load.Z o.d) (hc : R.load.Z o.d ≤ c*o.Z)
    (L : Load) : stiffTransfer o R L ≤ c * stiffTransfer o (stiffReference o R) L := by
  let V := stiffReference o R
  have hp := pos_of_mul_pos_left (o.Z_pos.trans_le (hz.le.trans hc)) o.Z_pos.le
  have hq : R.Z o.d ≤ c*V.Z o.d := by
    rw [←R.load_Z,←V.load_Z,stiff_reference_match]
    exact hc
  have hr : R.ρ ≤ c^2*V.ρ := by
    rw [←sq_le_sq₀ (R.Z_pos o.rise.le).le (mul_pos hp (V.Z_pos o.rise.le)).le,
      mul_pow,R.Z_sq o.rise.le,V.Z_sq o.rise.le,←mul_assoc] at hq
    exact le_of_mul_le_mul_right hq (R.K_pos o.rise.le)
  have hd := (o.rise.trans (stiff_rise_gt o)).le
  have ht : R.Z (stiffRise o) ≤ c*V.Z (stiffRise o) := by
    rw [←sq_le_sq₀ (R.Z_pos hd).le (mul_pos hp (V.Z_pos hd)).le,
      mul_pow,R.Z_sq hd,V.Z_sq hd,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (R.K_pos hd).le
  have hs : (R.post (stiffRise o) hd).c ≤ (V.post (stiffRise o) hd).c :=
    stiff_receiver_sound (R := R) hd V.density R.density (stiff_reference_density hz).le
  rw [stiffTransfer,stiffTransfer,transferFactor,transferFactor,←mul_assoc c,
    mul_left_comm c 2]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht zero_le_two)
    (add_le_add_right (div_le_div_of_nonneg_right hs R.A_pos.le) _)
    (add_pos (div_pos (Fluid.c_pos _) R.A_pos) (one_div_pos.mpr (L.Z_pos le_rfl))).le
    (mul_pos zero_lt_two (mul_pos hp (V.Z_pos hd))).le

theorem stiff_read_forward (ha : Fits o a) (hb : Fits o b) (hz : o.Z < R.load.Z o.d)
    (L : Load) : |read o b R L-read o a R L| ≤
      stiffReferenceGain o R L * |(incident o b).star R.load-(incident o a).star R.load| :=
  (stiff_transfer_forward (i := (incident o b).transmit R) (j := (incident o a).transmit R)
    L rfl (stiff_cap hb R.load) (stiff_cap ha R.load)).trans
      (mul_le_mul_of_nonneg_right (stiff_reference_gain hz L) (abs_nonneg _))

def stiffPenalty (o : Shot) := 16*stiffWall o^3 / (stiffDensity o*o.d*o.Z^2)

theorem stiff_factor_cancel {L : Load} (hz : o.Z < L.Z o.d) :
    stiffMargin o L * stiffFactor o L = stiffPenalty o := by
  rw [stiffFactor,div_mul_eq_div_div,mul_div_cancel₀ _ (stiff_margin_pos hz).ne',stiffPenalty]

/-- The pressure contrast scales linearly with the velocity mismatch.
All comparison constants are unchanged when only the receiver density
varies within the specified impedance ratio. -/
theorem stiff_read_contrast (ha : Fits o a) (hb : Fits o b) (hz : o.Z < R.load.Z o.d)
    (hc : R.load.Z o.d ≤ c*o.Z) (L : Load) :
    let s := stiffMargin o R.load * |b.g.γ-a.g.γ|
    let p := |read o b R L-read o a R L|
    s ≤ stiffPenalty o * (c*stiffTransfer o (stiffReference o R) L) * p ∧
    p ≤ stiffReferenceGain o R L * stiffForward o * s := by
  intro s p
  constructor
  · have hu : |b.g.γ-a.g.γ| ≤ stiffFactor o R.load *
        (c*stiffTransfer o (stiffReference o R) L) * p :=
      (stiff_read_gamma ha hb hz L).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (stiff_reference_transfer hz hc L) (stiff_factor_pos hz).le)
        (abs_nonneg _))
    refine (mul_le_mul_of_nonneg_left hu (stiff_margin_pos hz).le).trans_eq ?_
    rw [←mul_assoc,←mul_assoc,stiff_factor_cancel hz]
  refine ((stiff_read_forward ha hb hz L).trans
    (mul_le_mul_of_nonneg_left (stiff_forward hb ha hz) (stiff_reference_gain_pos o R L).le)).trans_eq ?_
  unfold s
  ring

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_reference_match
#print axioms Kasumi.Impact.Echo.stiff_reference_density
#print axioms Kasumi.Impact.Echo.stiff_receiver_sound
#print axioms Kasumi.Impact.Echo.stiff_receiver_gain
#print axioms Kasumi.Impact.Echo.stiff_reference_gain_pos
#print axioms Kasumi.Impact.Echo.stiff_reference_gain
#print axioms Kasumi.Impact.Echo.stiff_reference_transfer
#print axioms Kasumi.Impact.Echo.stiff_read_forward
#print axioms Kasumi.Impact.Echo.stiff_factor_cancel
#print axioms Kasumi.Impact.Echo.stiff_read_contrast
