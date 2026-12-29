import ImpactStiffHeat

/-! A second pressure sensor may follow a known receiving liquid at any
load. To invert a noisy reading, evaluate the residual at that reading
for trial incident pressures. This needs no forward root solve. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b R : Fluid} {L : Load} {x y e : ℝ} (ha : Fits o a)

def stiffTransfer (o : Shot) (R : Fluid) (L : Load) :=
  transferFactor R L (stiffRise o) (o.rise.trans (stiff_rise_gt o)).le

theorem stiff_transfer_pos (o : Shot) (R : Fluid) (L : Load) : 0 < stiffTransfer o R L :=
  transferFactor_pos R L _

include ha in
theorem stiff_read_inverse (hb : Fits o b) (R : Fluid) (L : Load) :
    |(incident o b).star R.load-(incident o a).star R.load| ≤
      stiffTransfer o R L * |read o b R L-read o a R L| :=
  transfer_inverse (i := (incident o b).transmit R) (j := (incident o a).transmit R) L rfl
    (stiff_cap hb R.load) (stiff_cap ha R.load)

include ha in
theorem stiff_read_gamma (hb : Fits o b) (hz : o.Z < R.load.Z o.d) (L : Load) :
    |b.g.γ-a.g.γ| ≤ stiffFactor o R.load * stiffTransfer o R L * |read o b R L-read o a R L| := by
  rw [mul_assoc]
  exact (stiff_inverse ha hb hz).trans
    (mul_le_mul_of_nonneg_left (stiff_read_inverse ha hb R L) (stiff_factor_pos hz).le)

include ha in
theorem stiff_read_heat (hb : Fits o b) (hz : o.Z < R.load.Z o.d) (L : Load) :
    |b.heat o.d-a.heat o.d| ≤
      stiffThermal o * stiffFactor o R.load * stiffTransfer o R L * |read o b R L-read o a R L| := by
  rw [mul_assoc (stiffThermal o * stiffFactor o R.load)]
  exact (stiff_heat_inverse ha hb hz).trans (mul_le_mul_of_nonneg_left
    (stiff_read_inverse ha hb R L) (mul_pos (stiff_thermal_pos o) (stiff_factor_pos hz)).le)

theorem stiff_order_margin {i j : Incident} (he : 0 ≤ e) (h : i.a = j.a)
    (hi : i.d ≤ stiffRise o) (hj : j.d ≤ stiffRise o) (hs : i.star L-j.star L ≤ e) :
    i.d-j.d ≤ stiffTransfer o i.a L * e := by
  have hp := (stiff_transfer_pos o i.a L).le
  rcases le_or_gt i.d j.d with hd|hd
  · exact (sub_nonpos.mpr hd).trans (mul_nonneg hp he)
  have hu := transfer_strict L h.symm hd
  have hv := transfer_inverse L h hi hj
  rw [abs_of_pos (sub_pos.mpr hd),abs_of_pos (sub_pos.mpr hu)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hs hp)

/-- The trial pressure is strictly positive throughout bisection. Negative
observations are clipped to zero before evaluating the residual. -/
def stiffProbe (R : Fluid) (L : Load) (x y : ℝ) :=
  if hx : 0 < x then (⟨R,x,hx⟩ : Incident).residual L (max 0 y) else 0

theorem stiff_probe_iff (R : Fluid) (L : Load) (hx : 0 < x) (y : ℝ) :
    0 ≤ stiffProbe R L x y ↔ (⟨R,x,hx⟩ : Incident).star L ≤ y := by
  let i : Incident := ⟨R,x,hx⟩
  rw [stiffProbe,dif_pos hx,←i.compare_high L (le_max_left 0 y),le_max_iff]
  exact or_iff_right (not_le.mpr (i.star_pos L))

include ha in
theorem stiff_probe_margin (R : Fluid) (L : Load) (hx : x ∈ Icc o.d (stiffRise o)) (y : ℝ) :
    let E := stiffTransfer o R L * |y-read o a R L|
    (0 ≤ stiffProbe R L x y → x-(incident o a).star R.load ≤ E) ∧
    (¬0 ≤ stiffProbe R L x y → (incident o a).star R.load-x ≤ E) := by
  intro E
  have hp := o.rise.trans_le hx.1
  let i : Incident := ⟨R,x,hp⟩
  let j := (incident o a).transmit R
  have hj : j.d ≤ stiffRise o := stiff_cap ha R.load
  rw [stiff_probe_iff R L hp]
  constructor
  · intro h
    exact stiff_order_margin (i := i) (j := j) (L := L) (abs_nonneg (y-read o a R L))
      rfl hx.2 hj ((sub_le_sub_right h _).trans (le_abs_self _))
  intro h
  apply stiff_order_margin (i := j) (j := i) (L := L) (abs_nonneg (y-read o a R L))
    rfl hj hx.2
  rw [abs_sub_comm]
  exact (sub_le_sub_left (not_le.mp h).le _).trans (le_abs_self _)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_transfer_pos
#print axioms Kasumi.Impact.Echo.stiff_read_inverse
#print axioms Kasumi.Impact.Echo.stiff_read_gamma
#print axioms Kasumi.Impact.Echo.stiff_read_heat
#print axioms Kasumi.Impact.Echo.stiff_order_margin
#print axioms Kasumi.Impact.Echo.stiff_probe_iff
#print axioms Kasumi.Impact.Echo.stiff_probe_margin
