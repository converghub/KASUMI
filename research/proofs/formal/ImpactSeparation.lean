import ImpactContrast

/-! A priori pressure separation follows from an impedance ratio at
just 0 and d. Two densities of the same receiver realize the bound
for all intermediate pressures at once. -/
noncomputable section
namespace Kasumi.Impact.Echo

structure Separated (o : Shot) (L R : Load) (k : ℝ) : Prop where
  larger : 1 < k
  left : k * L.Z 0 ≤ R.Z 0
  right : k * L.Z o.d ≤ R.Z o.d
  soft : R.Z o.d < o.Z

def pitch (o : Shot) (L : Load) (k : ℝ) := (k-1)*o.piston / softSlope o L
def designGain (o : Shot) (L R : Load) (k : ℝ) := pairGain o L R (pitch o L k)

variable {o : Shot} {L R : Load} {a b : Fluid} {k x : ℝ} (p : Separated o L R k)

include p

theorem separated_soft : L.Z o.d < o.Z :=
  (lt_mul_of_one_lt_left (L.Z_pos o.rise.le) p.larger).trans (p.right.trans_lt p.soft)

theorem separated_inside (hx : 0 ≤ x) (hd : x ≤ o.d) : k*L.Z x ≤ R.Z x := by
  have hk := zero_lt_one.trans p.larger
  have h (z : ℝ) (hz : 0 ≤ z) : k*L.Z z ≤ R.Z z ↔
      k^2*(L.C+L.B*z) ≤ R.C+R.B*z := by
    rw [←sq_le_sq₀ (mul_pos hk (L.Z_pos hz)).le (R.Z_pos hz).le,
      mul_pow,L.Z_sq hz,R.Z_sq hz]
  rw [h _ hx]
  apply le_of_mul_le_mul_left _ o.rise
  have hl := mul_le_mul_of_nonneg_left ((h 0 le_rfl).mp p.left) (sub_nonneg.mpr hd)
  have hr := mul_le_mul_of_nonneg_left ((h _ o.rise.le).mp p.right) hx
  linarith only [hl,hr]

theorem separated_speeds (hx : 0 ≤ x) (hd : x ≤ o.d) : k*R.v x ≤ L.v x := by
  rw [Load.v,Load.v,←mul_div_assoc,div_le_div_iff₀ (R.Z_pos hx) (L.Z_pos hx)]
  linarith only [mul_le_mul_of_nonneg_left (separated_inside p hx hd) hx]

theorem pitch_pos : 0 < pitch o L k :=
  div_pos (mul_pos (sub_pos.mpr p.larger) (piston_pos o)) (slope_pos o L)

theorem design_pos : 0 < designGain o L R k :=
  pair_gain_pos (separated_soft p) p.soft (pitch_pos p)

theorem separation (ha : Fits o a) : pitch o L k ≤ signal o R a - signal o L a := by
  have hy := ((incident o a).star_pos R).le
  have hd := (soft_rise ha p.soft).le
  have he := (transmitted R hy).mp rfl
  have h₁ := separated_speeds p hy hd
  have h₂ := reduces ha hy hd
  have hk := sub_pos.mpr p.larger
  have hu : (k-1)*o.piston ≤ (incident o a).residual L ((incident o a).star R) := by
    rw [release_identity,←he]
    rw [←he] at h₂
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hk.le]
  have hg := ((incident o a).compare_high L hy).mpr
    ((mul_pos hk (piston_pos o)).le.trans hu)
  have hw := release_slope ha (soft_floor ha (separated_soft p)) hg hd
  rw [Incident.star_eq,sub_zero] at hw
  rw [pitch,div_le_iff₀ (slope_pos o L),mul_comm (_ - _ : ℝ) (softSlope o L)]
  exact hu.trans hw

theorem joint_inverse (ha : Fits o a) (hb : Fits o b) :
    designGain o L R k * |b.g.γ-a.g.γ| ≤
      tolerance o L R |signal o L b-signal o L a| |signal o R b-signal o R a| :=
  contrast_pair ha hb (separated_soft p) p.soft (pitch_pos p).le (separation p ha)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.separated_soft
#print axioms Kasumi.Impact.Echo.separated_inside
#print axioms Kasumi.Impact.Echo.separated_speeds
#print axioms Kasumi.Impact.Echo.pitch_pos
#print axioms Kasumi.Impact.Echo.design_pos
#print axioms Kasumi.Impact.Echo.separation
#print axioms Kasumi.Impact.Echo.joint_inverse
