import ImpactCurvature
import ImpactEchoReceiver

/-! Uniform estimates for a receiver softer than the matched load.
The constants use the measured shot and the known receiver only. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

variable (o : Shot) (L : Load)

def softFloor := L.Z 0 * o.piston
def softSlope := 2*scale o / softFloor o L + 1/L.Z 0
def softMismatch := L.v o.d - o.piston
def softFactor := scale o * (halfWidth o)^2 / (256*modulus o)
def softGain := softFactor o * softMismatch o L / (softSlope o L)^2

theorem floor_pos : 0 < softFloor o L :=
  mul_pos (L.Z_pos le_rfl) (piston_pos o)

theorem slope_pos : 0 < softSlope o L :=
  add_pos (div_pos (mul_pos zero_lt_two (scale_pos o)) (floor_pos o L))
    (one_div_pos.mpr (L.Z_pos le_rfl))

theorem factor_positive : 0 < softFactor o :=
  div_pos (mul_pos (scale_pos o) (sq_pos_of_pos (positive o)))
    (mul_pos (by norm_num) (modulus_pos o))

variable {o L} {a b c : Fluid} {x y : ℝ}

theorem mismatch_pos (hs : L.Z o.d < o.Z) : 0 < softMismatch o L :=
  sub_pos.mpr (div_lt_div_of_pos_left o.rise (L.Z_pos o.rise.le) hs)

theorem gain_pos (hs : L.Z o.d < o.Z) : 0 < softGain o L :=
  div_pos (mul_pos (factor_positive o) (mismatch_pos hs)) (sq_pos_of_pos (slope_pos o L))

variable (ha : Fits o a) (hs : L.Z o.d < o.Z)

include ha in
theorem soft_rise (hs : L.Z o.d < o.Z) : (incident o a).star L < o.d := by
  apply lt_of_not_ge
  intro e
  have p := ((incident o a).reflect L).mp e
  exact (not_le.mpr hs) (le_trans ha.Z.ge p)

include ha hs in
theorem soft_floor : softFloor o L ≤ (incident o a).star L := by
  have hx := ((incident o a).star_pos L).le
  have p := reduces ha hx (soft_rise ha hs).le
  rw [←(transmitted L hx).mp rfl] at p
  exact (mul_le_mul_of_nonneg_right (L.Z_mono hx) (piston_pos o).le).trans
    (by rw [mul_comm]; exact (le_div_iff₀ (L.Z_pos hx)).mp p)

include ha in
theorem release_slope (hx : softFloor o L ≤ x) (h : x ≤ y) (hy : y ≤ o.d) :
    (incident o a).residual L y - (incident o a).residual L x ≤ softSlope o L * (y-x) := by
  have hp := (floor_pos o L).le.trans hx
  have hk : (a.post o.d o.rise.le).c ≤ 2*scale o := by
    change (incident o a).post.c ≤ _
    rw [post_speed ha,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (scale_pos o).le
    exact Real.sqrt_le_iff.mpr ⟨zero_le_two,by linarith only [admissible ha]⟩
  have hP : softFloor o L ≤ a.g.γ * (a.P + x) :=
    (hx.trans (le_add_of_nonneg_left a.P_pos.le)).trans
      (le_mul_of_one_le_left (add_nonneg a.P_pos.le hp) a.g.exponent.le)
  have hv := (release_secant a o.rise.le hp h hy).trans
    (mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg zero_le_two (scale_pos o).le) hk
      (floor_pos o L) hP) (sub_nonneg.mpr h))
  have hl := load_increment L hp h
  change (incident o a).post.curve _ - (incident o a).post.curve _ ≤ _ at hv
  simp only [Incident.residual,show (incident o a).d = o.d from rfl,softSlope,add_mul]
  linarith only [hv,hl]

include ha hs in
theorem soft_separation :
    softMismatch o L ≤ softSlope o L * (o.d-(incident o a).star L) := by
  have q := release_slope ha (soft_floor ha hs) (soft_rise ha hs).le le_rfl
  rw [Incident.star_eq,sub_zero,Incident.residual,show (incident o a).d = o.d from rfl,
    sub_self,Fluid.curve_zero,zero_add,show (incident o a).v = o.piston from ha.v] at q
  exact q

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.floor_pos
#print axioms Kasumi.Impact.Echo.slope_pos
#print axioms Kasumi.Impact.Echo.factor_positive
#print axioms Kasumi.Impact.Echo.mismatch_pos
#print axioms Kasumi.Impact.Echo.gain_pos
#print axioms Kasumi.Impact.Echo.soft_rise
#print axioms Kasumi.Impact.Echo.soft_floor
#print axioms Kasumi.Impact.Echo.release_slope
#print axioms Kasumi.Impact.Echo.soft_separation
