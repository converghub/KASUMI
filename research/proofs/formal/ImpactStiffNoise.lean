import ImpactStiffSecant

/-! A reconstruction using only the shot, the specified load and the
measured rise. Project the rise onto the guaranteed interval. Floor the
velocity deficit at the value corresponding to the largest possible
impedance. This keeps both divisions positive for arbitrary noisy data. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {L : Load} {l h x y : ℝ} (ha : Fits o a)

def stiffClip (l h x : ℝ) := max l (min h x)

theorem stiff_clip_mem (hl : l ≤ h) (x : ℝ) : stiffClip l h x ∈ Icc l h :=
  ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩

theorem stiff_max_abs (hl : l ≤ y) (x : ℝ) : |max l x - y| ≤ |x-y| := by
  rcases le_total l x with e|e
  · rw [max_eq_right e]
  rw [max_eq_left e,abs_of_nonpos (sub_nonpos.mpr hl),
    abs_of_nonpos (sub_nonpos.mpr (e.trans hl))]
  exact neg_le_neg (sub_le_sub_right e _)

theorem stiff_clip_abs (hy : y ∈ Icc l h) (x : ℝ) : |stiffClip l h x - y| ≤ |x-y| := by
  refine (stiff_max_abs hy.1 _).trans ?_
  rcases le_total x h with e|e
  · rw [min_eq_right e]
  rw [min_eq_left e,abs_of_nonneg (sub_nonneg.mpr hy.2),
    abs_of_nonneg (sub_nonneg.mpr (hy.2.trans e))]
  exact sub_le_sub_right e _

def stiffTrial (o : Shot) (L : Load) (x : ℝ) :=
  (x-o.d)/max ((x-o.d)/stiffWall o) (o.piston-L.v x)

theorem stiff_trial_bounds (L : Load) (hx : o.d < x) :
    0 < stiffTrial o L x ∧ stiffTrial o L x ≤ stiffWall o := by
  have hh := stiff_wall_pos o
  have hd := sub_pos.mpr hx
  have ht : (x-o.d)/stiffWall o ≤ max ((x-o.d)/stiffWall o) (o.piston-L.v x) :=
    le_max_left _ _
  have hp := (div_pos hd hh).trans_le ht
  exact ⟨div_pos hd hp,(div_le_iff₀' hp).mpr ((div_le_iff₀ hh).mp ht)⟩

include ha in
theorem stiff_trial_residual (L : Load) (hx : o.d < x) (hu : x ≤ stiffRise o) :
    |(x-o.d)/stiffPost o a x-(x-o.d)/stiffTrial o L x| ≤ |stiffResidual o a L x| := by
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hx.le) (stiff_post_pos a hx.le)
    (stiff_post_max ha hu)
  rw [stiffTrial,div_div_eq_mul_div,mul_div_cancel_left₀ _ (sub_pos.mpr hx).ne',
    abs_sub_comm,stiffResidual,abs_sub_comm _ (o.piston-L.v x)]
  exact stiff_max_abs h _

include ha in
theorem stiff_trial_gap (hz : o.Z < L.Z o.d) (hx : o.d < x) (hu : x ≤ stiffRise o) :
    stiffDensity o*x*(x-o.d) * |stiffExponent o x (stiffTrial o L x)-a.g.γ| ≤
      4*stiffWall o^3 * (2*|x-(incident o a).star L|/o.Z) := by
  obtain ⟨ht,ht'⟩ := stiff_trial_bounds L hx
  have hs := stiff_scale_mono (stiff_post_pos a hx.le) ht (stiff_post_max ha hu) ht'
  rw [stiff_scale_self] at hs
  rw [stiff_identity ha hx ht]
  exact mul_le_mul hs ((stiff_trial_residual ha L hx hu).trans
      ((le_div_iff₀' o.Z_pos).mpr (stiff_residual_abs ha hz ⟨hx.le,hu⟩).1))
    (abs_nonneg _) (by have := stiff_wall_pos o; positivity)

/-- Division by the velocity mismatch is the sole dependence of the
inverse bound on the receiving material. -/
def stiffFactor (o : Shot) (L : Load) :=
  16*stiffWall o^3 / (stiffDensity o*o.d*o.Z^2*stiffMargin o L)

theorem stiff_factor_pos (hz : o.Z < L.Z o.d) : 0 < stiffFactor o L := by
  have := stiff_wall_pos o
  have := stiff_density_pos o
  have := o.rise
  have := o.Z_pos
  have := stiff_margin_pos hz
  unfold stiffFactor
  positivity

include ha in
theorem stiff_trial_error (hz : o.Z < L.Z o.d) (hx : x ∈ Icc (stiffFloor o L) (stiffRise o)) :
    |stiffExponent o x (stiffTrial o L x)-a.g.γ| ≤
      stiffFactor o L * |x-(incident o a).star L| := by
  have hd := (stiff_floor_gt hz).trans_le hx.1
  have hw := half_pos (mul_pos o.Z_pos (stiff_margin_pos hz))
  have hp := mul_pos (mul_pos (stiff_density_pos o) o.rise) hw
  have hm : stiffDensity o*o.d*(o.Z*stiffMargin o L/2) ≤ stiffDensity o*x*(x-o.d) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd.le (stiff_density_pos o).le)
      ((le_sub_iff_add_le').mpr hx.1) hw.le
      (mul_pos (stiff_density_pos o) (o.rise.trans hd)).le
  refine ((le_div_iff₀' hp).mpr ((mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
    (stiff_trial_gap ha hz hd hx.2))).trans_eq ?_
  unfold stiffFactor
  ring

/-- The endpoint values are limiting exponents. They need not correspond
to admissible gases when the reported rise is outside the physical range. -/
def stiffGamma (o : Shot) (L : Load) (y : ℝ) :=
  let x := stiffClip (stiffFloor o L) (stiffRise o) y
  stiffClip 1 o.G (stiffExponent o x (stiffTrial o L x))

theorem stiff_gamma_mem (o : Shot) (L : Load) (y : ℝ) :
    stiffGamma o L y ∈ Icc 1 o.G :=
  stiff_clip_mem o.G_gt.le _

include ha in
theorem stiff_gamma_noise (hz : o.Z < L.Z o.d) (y : ℝ) :
    |stiffGamma o L y - a.g.γ| ≤ stiffFactor o L * |y-(incident o a).star L| := by
  have hx : (incident o a).star L ∈ Icc (stiffFloor o L) (stiffRise o) :=
    ⟨stiff_floor ha hz,stiff_cap ha L⟩
  have hg : a.g.γ ∈ Icc 1 o.G := ⟨a.g.exponent.le,ha.allowed.2.1⟩
  exact (stiff_clip_abs hg _).trans ((stiff_trial_error ha hz
    (stiff_clip_mem (hx.1.trans hx.2) y)).trans
      (mul_le_mul_of_nonneg_left (stiff_clip_abs hx y) (stiff_factor_pos hz).le))

include ha in
theorem stiff_gamma_exact (hz : o.Z < L.Z o.d) :
    stiffGamma o L ((incident o a).star L) = a.g.γ := by
  have hs := stiff_gamma_noise ha hz ((incident o a).star L)
  simpa only [sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] using hs

include ha in
theorem stiff_inverse (hb : Fits o b) (hz : o.Z < L.Z o.d) :
    |b.g.γ-a.g.γ| ≤ stiffFactor o L * |(incident o b).star L-(incident o a).star L| := by
  rw [←stiff_gamma_exact hb hz]
  exact stiff_gamma_noise ha hz _

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_clip_mem
#print axioms Kasumi.Impact.Echo.stiff_max_abs
#print axioms Kasumi.Impact.Echo.stiff_clip_abs
#print axioms Kasumi.Impact.Echo.stiff_trial_bounds
#print axioms Kasumi.Impact.Echo.stiff_trial_residual
#print axioms Kasumi.Impact.Echo.stiff_trial_gap
#print axioms Kasumi.Impact.Echo.stiff_factor_pos
#print axioms Kasumi.Impact.Echo.stiff_trial_error
#print axioms Kasumi.Impact.Echo.stiff_gamma_mem
#print axioms Kasumi.Impact.Echo.stiff_gamma_noise
#print axioms Kasumi.Impact.Echo.stiff_gamma_exact
#print axioms Kasumi.Impact.Echo.stiff_inverse
