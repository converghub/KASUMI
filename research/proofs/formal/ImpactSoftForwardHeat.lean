import ImpactSoftForwardReceiver

/-! Pressure contrast in terms of the first irreversible heat.
The forward inequality holds for every load. The reverse uses the
quarter test. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable {o : Shot} {a b R : Fluid} {L : Load}

theorem relative_heat_bounds (ha : Fits o a) (hb : Fits o b) :
    heatSlope o * |a.g.γ-b.g.γ| ≤ |a.heat o.d-b.heat o.d| ∧
      |a.heat o.d-b.heat o.d| ≤ stiffThermal o * |a.g.γ-b.g.γ| := by
  constructor
  · have hg := (Shape.inverse_optimal o.r_gt o.G_gt o.open_allowed
      (fun _ h => h.1)).1 b.g.γ hb.allowed a.g.γ ha.allowed
    rw [ha.heat,hb.heat,Shot.loss,Shot.loss,←mul_sub,abs_mul,abs_of_pos o.factor_pos,
      heatSlope,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (Shape.L_pos o.r_gt)).mp hg) o.factor_pos.le
  rw [ha.heat,hb.heat]
  exact (o.diameter hb.allowed ha.allowed (le_refl _)).trans (stiff_breadth o (abs_nonneg _))

theorem relative_heat_forward (ha : Fits o a) (hb : Fits o b) (L : Load) :
    heatSlope o * |signal o L a-signal o L b| ≤
      contrastUpper o * relativeMismatch o L * |a.heat o.d-b.heat o.d| := by
  refine (mul_le_mul_of_nonneg_left (relative_upper ha hb L) (heatSlope_pos o).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (relative_heat_bounds ha hb).1
    (mul_nonneg (contrast_upper_pos o).le (relative_nonneg o L))

theorem relative_heat_inverse (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o L) :
    contrastLower o * relativeMismatch o L * |a.heat o.d-b.heat o.d| ≤
      stiffThermal o * |signal o L a-signal o L b| := by
  refine (mul_le_mul_of_nonneg_left (relative_heat_bounds ha hb).2
    (mul_nonneg (contrast_lower_pos o).le (relative_nonneg o L))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (relative_lower ha hb hq) (stiff_thermal_pos o).le

theorem relative_heat_read (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o R.load)
    {c : ℝ} (hc : 1 ≤ c) (hz : R.load.Z o.d ≤ c*o.Z) (L : Load) :
    let m := relativeMismatch o R.load * |a.heat o.d-b.heat o.d|
    let p := |read o a R L-read o b R L|
    contrastLower o * m ≤ stiffThermal o * (c*stiffTransfer o (stiffReference o R) L * p) ∧
      heatSlope o * p ≤ quarterReferenceGain o R L * (contrastUpper o * m) := by
  have hk := (stiff_read_inverse hb ha R L).trans
    (mul_le_mul_of_nonneg_right (transfer_reference_cap hc hz L) (abs_nonneg _))
  constructor
  · rw [←mul_assoc]
    exact (relative_heat_inverse ha hb hq).trans
      (mul_le_mul_of_nonneg_left hk (stiff_thermal_pos o).le)
  refine (mul_le_mul_of_nonneg_left (quarter_read_cap ha hb hq L) (heatSlope_pos o).le).trans ?_
  rw [mul_left_comm,←mul_assoc (contrastUpper o)]
  exact mul_le_mul_of_nonneg_left (relative_heat_forward ha hb R.load)
    (quarter_reference_gain_pos o R L).le

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.relative_heat_bounds
#print axioms Kasumi.Impact.Echo.relative_heat_forward
#print axioms Kasumi.Impact.Echo.relative_heat_inverse
#print axioms Kasumi.Impact.Echo.relative_heat_read
