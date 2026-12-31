import ImpactEchoReceiver

/-! Compression against a higher impedance. The first observation alone bounds
both the transmitted rise and the impedance of the reflected compression.
Every compatible gas and every stiffer load use the same two upper bounds. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable (o : Shot)

def stiffRise := o.d * (o.r+2)
def stiffWall := o.Z * (o.r+1)
def stiffDensity := o.ρ * o.r
def stiffMargin (L : Load) := o.piston - L.v o.d
def stiffPost (a : Fluid) (x : ℝ) := (incident o a).post.Z (x-o.d)

theorem stiff_rise_gt : o.d < stiffRise o :=
  lt_mul_of_one_lt_right o.rise (by linarith only [o.r_gt])

theorem stiff_wall_pos : 0 < stiffWall o :=
  mul_pos o.Z_pos (by linarith only [o.r_gt])

theorem stiff_density_pos : 0 < stiffDensity o :=
  mul_pos o.density (zero_lt_one.trans o.r_gt)

theorem stiff_mass : stiffDensity o * (o.K-o.d) = o.Z^2 := by
  rw [stiffDensity,Shot.r,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr o.d_lt).ne',
    Shot.Z,Real.sq_sqrt (mul_pos o.density o.K_pos).le]

variable {o} {a : Fluid} {L : Load} {x y : ℝ} (ha : Fits o a)

theorem stiff_margin_pos (hz : o.Z < L.Z o.d) : 0 < stiffMargin o L :=
  sub_pos.mpr (div_lt_div_of_pos_left o.rise o.Z_pos hz)

include ha in
theorem stiff_compress (hz : o.Z < L.Z o.d) : o.d < (incident o a).star L := by
  rw [←not_le]
  exact fun h => not_le.mpr hz (((incident o a).release L).mp h |>.trans_eq ha.Z)

theorem stiff_post_pos (a : Fluid) (hx : o.d ≤ x) : 0 < stiffPost o a x :=
  (incident o a).post.Z_pos (sub_nonneg.mpr hx)

theorem stiff_post_le (o : Shot) (a : Fluid) (h : x ≤ y) :
    stiffPost o a x ≤ stiffPost o a y := by
  unfold stiffPost
  rw [←Fluid.load_Z,←Fluid.load_Z]
  exact Load.Z_mono _ (sub_le_sub_right h _)

include ha in
theorem stiff_square (hx : o.d ≤ x) :
    stiffPost o a x ^ 2 = o.Z^2 + stiffDensity o * ((a.g.γ+1)/2*x) := by
  rw [stiffPost,Fluid.Z_sq _ (sub_nonneg.mpr hx),post_density ha,post_line ha,
    ←stiff_mass,stiffDensity,mul_add]

include ha in
theorem stiff_post_min (hx : o.d ≤ x) : o.Z ≤ stiffPost o a x := by
  rw [←sq_le_sq₀ o.Z_pos.le (stiff_post_pos a hx).le,stiff_square ha hx]
  exact le_add_of_nonneg_right (mul_nonneg (stiff_density_pos o).le
    (mul_nonneg a.B_pos.le (o.rise.le.trans hx)))

include ha in
theorem stiff_post_max (hx : x ≤ stiffRise o) : stiffPost o a x ≤ stiffWall o := by
  have h₁ := stiff_rise_gt o
  refine (stiff_post_le o a hx).trans ?_
  rw [←sq_le_sq₀ (stiff_post_pos a h₁.le).le (stiff_wall_pos o).le,stiff_square ha h₁.le]
  have h₂ : (a.g.γ+1)/2 * o.d ≤ o.K := by
    rw [←ha.secant,Fluid.K,Fluid.B]
    exact le_add_of_nonneg_left a.A_pos.le
  have h₃ : stiffDensity o * o.K = o.Z^2*o.r := by
    rw [stiffDensity,Shot.Z,Real.sq_sqrt (mul_pos o.density o.K_pos).le]
    ring
  rw [stiffRise,←mul_assoc ((a.g.γ+1)/2)]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (by linarith only [o.r_gt] : 0 ≤ o.r+2))
      (stiff_density_pos o).le) _).trans_eq ?_
  rw [←mul_assoc,h₃,stiffWall]
  ring

include ha in
theorem stiff_cap (L : Load) : (incident o a).star L ≤ stiffRise o := by
  have h := stiff_rise_gt o
  have hu : o.piston ≤ (stiffRise o-o.d)/stiffPost o a (stiffRise o) := by
    rw [le_div_iff₀ (stiff_post_pos a h.le)]
    refine (mul_le_mul_of_nonneg_left (stiff_post_max ha le_rfl) (piston_pos o).le).trans_eq ?_
    rw [Shot.piston,stiffWall,←mul_assoc,div_mul_cancel₀ _ o.Z_pos.ne',stiffRise]
    ring
  have hp := (o.rise.trans h).le
  apply ((incident o a).compare_high L hp).mpr
  rw [Incident.residual,show (incident o a).v = o.piston from ha.v,
    show (incident o a).d = o.d from rfl,Fluid.curve_compress _ (sub_nonneg.mpr h.le)]
  exact sub_nonneg.mpr (hu.trans (le_add_of_nonneg_right (L.nonneg hp)))

include ha in
theorem stiff_balance (hz : o.Z < L.Z o.d) :
    let x := (incident o a).star L
    o.piston - L.v x = (x-o.d)/stiffPost o a x := by
  intro x
  have hx : o.d < x := stiff_compress ha hz
  rw [show L.v x = response o a x from (transmitted L (o.rise.trans hx).le).mp rfl,
    response,show (incident o a).v = o.piston from ha.v,
    Fluid.curve_compress _ (sub_nonneg.mpr hx.le),sub_sub_cancel]
  rfl

/-- Invert the post-compression impedance at the observed rise. -/
def stiffExponent (o : Shot) (x z : ℝ) :=
  2*(z^2-o.Z^2)/(stiffDensity o*x)-1

include ha in
theorem stiff_exponent (hx : o.d ≤ x) :
    stiffExponent o x (stiffPost o a x) = a.g.γ := by
  have hr := stiff_density_pos o
  have h := o.rise.trans_le hx
  rw [stiffExponent,stiff_square ha hx,add_sub_cancel_left]
  field_simp
  ring

include ha in
theorem stiff_exact (hz : o.Z < L.Z o.d) :
    let x := (incident o a).star L
    stiffExponent o x ((x-o.d)/(o.piston-L.v x)) = a.g.γ := by
  intro x
  have hx : o.d < x := stiff_compress ha hz
  have he : o.piston - L.v x = (x-o.d)/stiffPost o a x := stiff_balance ha hz
  rw [he,div_div_eq_mul_div,mul_div_cancel_left₀ _ (sub_pos.mpr hx).ne']
  exact stiff_exponent ha hx.le

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_rise_gt
#print axioms Kasumi.Impact.Echo.stiff_wall_pos
#print axioms Kasumi.Impact.Echo.stiff_density_pos
#print axioms Kasumi.Impact.Echo.stiff_mass
#print axioms Kasumi.Impact.Echo.stiff_margin_pos
#print axioms Kasumi.Impact.Echo.stiff_compress
#print axioms Kasumi.Impact.Echo.stiff_post_pos
#print axioms Kasumi.Impact.Echo.stiff_post_le
#print axioms Kasumi.Impact.Echo.stiff_square
#print axioms Kasumi.Impact.Echo.stiff_post_min
#print axioms Kasumi.Impact.Echo.stiff_post_max
#print axioms Kasumi.Impact.Echo.stiff_cap
#print axioms Kasumi.Impact.Echo.stiff_balance
#print axioms Kasumi.Impact.Echo.stiff_exponent
#print axioms Kasumi.Impact.Echo.stiff_exact
