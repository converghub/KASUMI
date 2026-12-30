import ImpactSoftForwardKernel
import ImpactOpenFold
import ImpactStiffMatch

/-! Forward stability for a softer receiver. Evaluate the velocity
difference at the larger contact pressure. Multiplication by that
pressure cancels the pole in the release derivative. In particular no
lower bound on the unloaded receiver impedance enters the constant. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {L : Load} {g x : ℝ}

theorem soft_weighted_tilt (p : Regime (halfWidth o) g) (hx : 0 ≤ x) (hd : x ≤ o.d) :
    x * |tilt g (halfWidth o) (coord o x)| ≤ 2 * (halfWidth o)^2 * (o.d-x) := by
  have ht := in_domain o hx hd
  have hz := at_pressure p ht.2
  have he : o.d * (g*coord o x) = o.d*(g*halfWidth o) - 2*(g*halfWidth o)*x := by
    unfold coord halfWidth
    ring
  have hk : x ≤ o.d * (1-g*coord o x) := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr p.upper.le) (sub_nonneg.mpr hd),
      mul_nonneg (mul_pos (bounds p).1 p.strength).le hx]
  have hu := div_nonneg (sub_nonneg.mpr hd) (modulus_pos o).le
  refine (mul_le_mul_of_nonneg_left (soft_tilt_bound p ht) hx).trans ?_
  rw [coord_sum,←mul_div_assoc,div_le_iff₀ hz]
  refine (mul_le_mul_of_nonneg_right hk (mul_nonneg p.strength.le hu)).trans_eq ?_
  unfold halfWidth
  ring

theorem soft_weighted_response (ha : Fits o a) (hb : Fits o b) (hx : 0 ≤ x) (hd : x ≤ o.d) :
    x * |response o a x - response o b x| ≤
      2 * scale o * (halfWidth o)^2 * (o.d-x) * |a.g.γ-b.g.γ| := by
  obtain ⟨u,hu,he⟩ := mean_change (s := b.g.γ) (t := a.g.γ)
    (fun _ ht => trace_deriv (filled hb ha ht) hx hd)
  have hk := soft_weighted_tilt (regime (Shot.fits (filled hb ha hu))) hx hd
  rw [←trace_eq ha hx hd,←trace_eq hb hx hd,he,traceSlope,abs_mul,abs_mul,
    abs_of_pos (scale_pos o),←mul_assoc,mul_left_comm x]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hk
    (scale_pos o).le).trans_eq (by ring)) (abs_nonneg _)

theorem soft_ordered_signal (ha : Fits o a) (hb : Fits o b) (hs : L.Z o.d < o.Z)
    (h : signal o L b ≤ signal o L a) :
    o.piston * |signal o L a - signal o L b| ≤
      4 * scale o * (halfWidth o)^2 * (o.d-signal o L a) * |a.g.γ-b.g.γ| := by
  let x := signal o L a
  have hx : 0 ≤ x := ((incident o a).star_pos L).le
  have hy : 0 ≤ signal o L b := ((incident o b).star_pos L).le
  have hd : x ≤ o.d := (soft_rise ha hs).le
  have hv : response o a x = L.v x := ((transmitted L hx).mp rfl).symm
  have hz : o.piston * L.Z x ≤ x :=
    (le_div_iff₀ (L.Z_pos hx)).mp ((reduces ha hx hd).trans_eq hv)
  have he : (incident o b).residual L x = response o a x - response o b x := by
    rw [hv,response,Incident.residual,show (incident o b).d = o.d from rfl]
    ring
  have hp := L.absolute hx hy
  rw [max_eq_left h] at hp
  have hm := (incident o b).velocity_error L hx
  rw [he] at hm
  refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hm
    (mul_pos zero_lt_two (L.Z_pos hx)).le)) (piston_pos o).le).trans ?_
  calc
    _ = 2 * ((o.piston * L.Z x) * |response o a x - response o b x|) := by ring
    _ ≤ 2 * (x * |response o a x - response o b x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) zero_le_two
    _ ≤ _ := (mul_le_mul_of_nonneg_left (soft_weighted_response ha hb hx hd)
      zero_le_two).trans_eq (by unfold x; ring)

theorem soft_signal_bound (ha : Fits o a) (hb : Fits o b) (hs : L.Z o.d < o.Z) :
    o.piston * |signal o L a - signal o L b| ≤
      4 * scale o * (halfWidth o)^2 * (o.d-max (signal o L a) (signal o L b)) *
        |a.g.γ-b.g.γ| := by
  rcases le_total (signal o L b) (signal o L a) with h|h
  · rw [max_eq_left h]
    exact soft_ordered_signal ha hb hs h
  rw [max_eq_right h,abs_sub_comm,abs_sub_comm a.g.γ]
  exact soft_ordered_signal hb ha hs h

theorem soft_gap_ceiling (ha : Fits o a) (hs : L.Z o.d < o.Z) :
    o.d-signal o L a ≤ 2 * L.Z o.d * softMismatch o L := by
  have hx := ((incident o a).star_pos L).le
  have hd := (soft_rise ha hs).le
  have hp := reduces ha hx hd
  rw [←(transmitted L hx).mp rfl] at hp
  exact (L.secant hx hd).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hp _)
    (mul_pos zero_lt_two (L.Z_pos o.rise.le)).le)

def softForward (o : Shot) (L : Load) :=
  8 * scale o * (halfWidth o)^2 * L.Z o.d / o.piston

def softForwardCap (o : Shot) :=
  8 * scale o * (halfWidth o)^2 * o.Z / o.piston

theorem softForward_pos (o : Shot) (L : Load) : 0 < softForward o L :=
  div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (scale_pos o))
    (sq_pos_of_pos (positive o))) (L.Z_pos o.rise.le)) (piston_pos o)

theorem soft_forward_cap (hs : L.Z o.d < o.Z) : softForward o L ≤ softForwardCap o :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.le
    (mul_pos (mul_pos (by norm_num) (scale_pos o)) (sq_pos_of_pos (positive o))).le)
    (piston_pos o).le

theorem soft_forward (ha : Fits o a) (hb : Fits o b) (hs : L.Z o.d < o.Z) :
    |signal o L a - signal o L b| ≤ softForward o L * softMismatch o L * |a.g.γ-b.g.γ| := by
  have hh := (sub_le_sub_left (le_max_left (signal o L a) (signal o L b)) o.d).trans
    (soft_gap_ceiling ha hs)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (scale_pos o))
      (sq_pos_of_pos (positive o))).le) (abs_nonneg (a.g.γ-b.g.γ))
  apply le_of_mul_le_mul_left _ (piston_pos o)
  refine ((soft_signal_bound ha hb hs).trans hu).trans_eq ?_
  rw [softForward,←mul_assoc o.piston,←mul_assoc o.piston,mul_div_cancel₀ _ (piston_pos o).ne']
  ring

/-- In impedance units the entire forward coefficient is proportional
to the distance to matching, even for vanishing receiver density. -/
theorem soft_forward_formula (o : Shot) (L : Load) :
    softForward o L * softMismatch o L =
      8 * scale o * (halfWidth o)^2 * (o.Z - L.Z o.d) := by
  have hd := o.rise
  have hr := L.Z_pos hd.le
  have hz := o.Z_pos
  rw [softForward,softMismatch,Shot.piston,Load.v]
  field_simp
  ring

theorem soft_read_forward (ha : Fits o a) (hb : Fits o b) {R : Fluid}
    (hs : R.load.Z o.d < o.Z) (L : Load) :
    |read o a R L-read o b R L| ≤ stiffGain R L o.d o.rise.le *
      (softForward o R.load * softMismatch o R.load * |a.g.γ-b.g.γ|) :=
  (stiff_transfer_forward (i := (incident o a).transmit R)
    (j := (incident o b).transmit R) L rfl (soft_rise ha hs).le (soft_rise hb hs).le).trans
    (mul_le_mul_of_nonneg_left (soft_forward ha hb hs) (stiff_gain_pos R L _).le)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.soft_weighted_tilt
#print axioms Kasumi.Impact.Echo.soft_weighted_response
#print axioms Kasumi.Impact.Echo.soft_ordered_signal
#print axioms Kasumi.Impact.Echo.soft_signal_bound
#print axioms Kasumi.Impact.Echo.soft_gap_ceiling
#print axioms Kasumi.Impact.Echo.softForward_pos
#print axioms Kasumi.Impact.Echo.soft_forward_cap
#print axioms Kasumi.Impact.Echo.soft_forward
#print axioms Kasumi.Impact.Echo.soft_forward_formula
#print axioms Kasumi.Impact.Echo.soft_read_forward
