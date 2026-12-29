import ImpactStiff

/-! On the compressive branch the two velocity increments have the same
sign. Their sum has uniform two-sided secant bounds, even at zero
reflected amplitude. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a : Fluid} {L : Load} {x y z : ℝ} (ha : Fits o a)

def stiffResidual (o : Shot) (a : Fluid) (L : Load) (x : ℝ) :=
  (x-o.d)/stiffPost o a x - (o.piston-L.v x)

theorem stiff_increment (L : Load) (hx : 0 ≤ x) (h : x ≤ y) (hz : z ≤ L.Z x) :
    z*(L.v y-L.v x) ≤ y-x := by
  have hm := L.strict.monotoneOn hx (hx.trans h) h
  refine (mul_le_mul_of_nonneg_right (hz.trans (L.Z_mono h)) (sub_nonneg.mpr hm)).trans ?_
  rw [mul_sub,L.Zv (hx.trans h),sub_le_sub_iff_left]
  exact (L.Zv hx).symm.le.trans (mul_le_mul_of_nonneg_right (L.Z_mono h) (L.nonneg hx))

include ha in
theorem stiff_residual_order (hz : o.Z < L.Z o.d) (hx : o.d ≤ x) (h : x ≤ y)
    (hy : y ≤ stiffRise o) :
    let v := stiffResidual o a L y - stiffResidual o a L x
    0 ≤ v ∧ o.Z*v ≤ 2*(y-x) ∧ y-x ≤ 2*stiffWall o*v := by
  intro v
  let M := (incident o a).post.load
  have ht : v = M.v (y-o.d)-M.v (x-o.d) + (L.v y-L.v x) := by
    unfold v stiffResidual stiffPost M
    rw [Fluid.load_v,Fluid.load_v,Fluid.v,Fluid.v]
    ring
  have hx₀ := o.rise.le.trans hx
  have hp := sub_nonneg.mpr hx
  have hq := sub_le_sub_right h o.d
  have hm := sub_nonneg.mpr (M.strict.monotoneOn hp (hp.trans hq) hq)
  have hl := sub_nonneg.mpr (L.strict.monotoneOn hx₀ (hx₀.trans h) h)
  rw [ht]
  refine ⟨add_nonneg hm hl,?_,?_⟩
  · have hm' : o.Z ≤ M.Z (x-o.d) := by
      rw [show M = (incident o a).post.load from rfl,Fluid.load_Z]
      exact stiff_post_min ha hx
    have hu := stiff_increment L hx₀ h (hz.le.trans (L.Z_mono hx))
    have hv := stiff_increment M hp hq hm'
    linarith only [hu,hv]
  have hm' : M.Z (y-o.d) ≤ stiffWall o := by
    rw [show M = (incident o a).post.load from rfl,Fluid.load_Z]
    exact stiff_post_max ha hy
  have hs := M.secant hp hq
  rw [sub_sub_sub_cancel_right] at hs
  exact hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm' zero_le_two)
    (le_add_of_nonneg_right hl) hm (mul_pos zero_lt_two (stiff_wall_pos o)).le)

include ha in
theorem stiff_residual_secant (hz : o.Z < L.Z o.d) (hx : x ∈ Icc o.d (stiffRise o))
    (hy : y ∈ Icc o.d (stiffRise o)) :
    let v := |stiffResidual o a L x - stiffResidual o a L y|
    o.Z*v ≤ 2*|x-y| ∧ |x-y| ≤ 2*stiffWall o*v := by
  dsimp only
  rcases le_total y x with h|h
  · obtain ⟨hp,h₁,h₂⟩ := stiff_residual_order ha hz hy.1 h hx.2
    rw [abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨h₁,h₂⟩
  obtain ⟨hp,h₁,h₂⟩ := stiff_residual_order ha hz hx.1 h hy.2
  rw [abs_sub_comm,abs_of_nonneg hp,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
  exact ⟨h₁,h₂⟩

include ha in
theorem stiff_residual_zero (hz : o.Z < L.Z o.d) :
    stiffResidual o a L ((incident o a).star L) = 0 :=
  sub_eq_zero.mpr (stiff_balance ha hz).symm

include ha in
theorem stiff_residual_abs (hz : o.Z < L.Z o.d) (hx : x ∈ Icc o.d (stiffRise o)) :
    o.Z*|stiffResidual o a L x| ≤ 2*|x-(incident o a).star L| ∧
    |x-(incident o a).star L| ≤ 2*stiffWall o*|stiffResidual o a L x| := by
  have hs := stiff_residual_secant ha hz hx ⟨(stiff_compress ha hz).le,stiff_cap ha L⟩
  simpa only [stiff_residual_zero ha hz,sub_zero] using hs

/-- Distance to the matched pressure, controlled by the measured velocity
mismatch. The lower bound protects division in the inverse formula. -/
def stiffFloor (o : Shot) (L : Load) := o.d + o.Z*stiffMargin o L/2

theorem stiff_floor_gt (hz : o.Z < L.Z o.d) : o.d < stiffFloor o L :=
  lt_add_of_pos_right _ (half_pos (mul_pos o.Z_pos (stiff_margin_pos hz)))

include ha in
theorem stiff_floor (hz : o.Z < L.Z o.d) : stiffFloor o L ≤ (incident o a).star L := by
  have hu := (stiff_residual_order ha hz (le_refl o.d) (stiff_compress ha hz).le
    (stiff_cap ha L)).2.1
  rw [stiff_residual_zero ha hz,stiffResidual,sub_self,zero_div] at hu
  rw [stiffFloor,stiffMargin]
  linarith only [hu]

include ha in
theorem stiff_distance (hz : o.Z < L.Z o.d) :
    (incident o a).star L - o.d ≤ stiffWall o*stiffMargin o L := by
  let x := (incident o a).star L
  have hx : o.d < x := stiff_compress ha hz
  have hm := L.strict.monotoneOn o.rise.le (o.rise.trans hx).le hx.le
  have h₁ : (x-o.d)/stiffPost o a x ≤ stiffMargin o L :=
    (Eq.le (Eq.symm (stiff_balance ha hz))).trans (sub_le_sub_left hm _)
  exact ((div_le_iff₀ (stiff_post_pos a hx.le)).mp h₁).trans
    ((mul_le_mul_of_nonneg_left (stiff_post_max ha (stiff_cap ha L))
      (stiff_margin_pos hz).le).trans_eq (mul_comm _ _))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_increment
#print axioms Kasumi.Impact.Echo.stiff_residual_order
#print axioms Kasumi.Impact.Echo.stiff_residual_secant
#print axioms Kasumi.Impact.Echo.stiff_residual_zero
#print axioms Kasumi.Impact.Echo.stiff_residual_abs
#print axioms Kasumi.Impact.Echo.stiff_floor_gt
#print axioms Kasumi.Impact.Echo.stiff_floor
#print axioms Kasumi.Impact.Echo.stiff_distance
