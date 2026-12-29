import ImpactStiffResidual

/-! Exact finite differences of the exponent formula. The same identity
controls both the inverse on arbitrary noisy input and the loss of pressure
contrast as a receiving load approaches impedance match. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable {o : Shot} {a b : Fluid} {L : Load} {x z t : ℝ} (ha : Fits o a)

def stiffScale (z t : ℝ) := 2*z*t*(z+t)

theorem stiff_scale_mono {u v : ℝ} (hz : 0 < z) (ht : 0 < t) (hu : z ≤ u) (hv : t ≤ v) :
    stiffScale z t ≤ stiffScale u v :=
  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu zero_le_two) hv ht.le
    (mul_pos zero_lt_two (hz.trans_le hu)).le) (add_le_add hu hv) (add_pos hz ht).le
    (mul_pos (mul_pos zero_lt_two (hz.trans_le hu)) (ht.trans_le hv)).le

theorem stiff_scale_self (z : ℝ) : stiffScale z z = 4*z^3 := by
  unfold stiffScale
  ring

include ha in
theorem stiff_identity (hx : o.d < x) (ht : 0 < t) :
    stiffDensity o*x*(x-o.d) * |stiffExponent o x t-a.g.γ| =
    stiffScale (stiffPost o a x) t * |(x-o.d)/stiffPost o a x-(x-o.d)/t| := by
  have hρ := stiff_density_pos o
  have hp := o.rise.trans hx
  have hd := sub_pos.mpr hx
  have hz := stiff_post_pos a hx.le
  have hs : 0 < stiffScale (stiffPost o a x) t :=
    mul_pos (mul_pos (mul_pos zero_lt_two hz) ht) (add_pos hz ht)
  rw [←stiff_exponent ha hx.le,←abs_of_pos (mul_pos (mul_pos hρ hp) hd),
    ←abs_mul,←abs_of_pos hs,←abs_mul]
  congr 1
  unfold stiffExponent stiffScale
  field_simp
  ring

include ha in
theorem stiff_forward_gap (hb : Fits o b) (hz : o.Z < L.Z o.d) :
    let x := (incident o a).star L
    4*o.Z^3 * |stiffResidual o b L x| ≤
      stiffDensity o*stiffRise o*(stiffWall o*stiffMargin o L) * |a.g.γ-b.g.γ| := by
  intro x
  have hx : o.d < x := stiff_compress ha hz
  have ha' := stiff_post_pos a hx.le
  have he := stiff_identity hb hx ha'
  rw [stiff_exponent ha hx.le,←show o.piston-L.v x = (x-o.d)/stiffPost o a x from
    stiff_balance ha hz] at he
  have hs := stiff_scale_mono o.Z_pos o.Z_pos (stiff_post_min hb hx.le) (stiff_post_min ha hx.le)
  rw [stiff_scale_self] at hs
  refine ((mul_le_mul_of_nonneg_right hs (abs_nonneg (stiffResidual o b L x))).trans_eq he.symm).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (stiff_cap ha L) (stiff_density_pos o).le)
      (stiff_distance ha hz) (sub_nonneg.mpr hx.le)
      (mul_pos (stiff_density_pos o) (o.rise.trans (stiff_rise_gt o))).le) (abs_nonneg _)

/-- Only the measured shot enters this coefficient. -/
def stiffForward (o : Shot) :=
  stiffDensity o*stiffRise o*stiffWall o^2 / (2*o.Z^3)

theorem stiff_forward_pos (o : Shot) : 0 < stiffForward o :=
  div_pos (mul_pos (mul_pos (stiff_density_pos o) (o.rise.trans (stiff_rise_gt o)))
    (sq_pos_of_pos (stiff_wall_pos o))) (mul_pos zero_lt_two (pow_pos o.Z_pos 3))

include ha in
/-- The pressure contrast itself vanishes at least linearly in the velocity
mismatch. An inverse with bounded gain across the match is impossible. -/
theorem stiff_forward (hb : Fits o b) (hz : o.Z < L.Z o.d) :
    |(incident o a).star L - (incident o b).star L| ≤
      stiffForward o * stiffMargin o L * |a.g.γ-b.g.γ| := by
  have h := (stiff_residual_abs hb hz ⟨(stiff_compress ha hz).le,stiff_cap ha L⟩).2
  have hp : 0 < 4*o.Z^3 := by have := o.Z_pos; positivity
  have hv := (le_div_iff₀' hp).mpr (stiff_forward_gap ha hb hz)
  refine (h.trans (mul_le_mul_of_nonneg_left hv
    (mul_pos zero_lt_two (stiff_wall_pos o)).le)).trans_eq ?_
  unfold stiffForward
  ring

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_scale_mono
#print axioms Kasumi.Impact.Echo.stiff_scale_self
#print axioms Kasumi.Impact.Echo.stiff_identity
#print axioms Kasumi.Impact.Echo.stiff_forward_gap
#print axioms Kasumi.Impact.Echo.stiff_forward_pos
#print axioms Kasumi.Impact.Echo.stiff_forward
