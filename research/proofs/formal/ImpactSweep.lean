import ImpactTwinLoad

/-! Perturb the impedance by a known multiplier in [1, 3/2].
It is physically realized by scaling the receiving density by its
square. All constants below are independent of this multiplier. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def sweep (L : Load) (k : ℝ) : Load where
  C := (max 1 k)^2 * L.C
  B := (max 1 k)^2 * L.B
  pos := mul_pos (sq_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _))) L.pos
  slope := mul_nonneg (sq_nonneg _) L.slope

def swept (o : Shot) (L : Load) (a : Fluid) (k : ℝ) := signal o (sweep L k) a
def narrow (o : Shot) (L : Load) := L.Z o.d < o.Z/2

variable {o : Shot} {L : Load} {a b : Fluid} {k x y : ℝ}

theorem sweep_one (L : Load) : sweep L 1 = L := by simp [sweep]

theorem read_one (o : Shot) (L : Load) (a : Fluid) : swept o L a 1 = signal o L a := by
  rw [swept,sweep_one]

theorem sweep_fluid (a : Fluid) (hk : 1 ≤ k) :
    sweep a.load k = (receiver a (k^2*a.ρ)
      (mul_pos (sq_pos_of_pos (zero_lt_one.trans_le hk)) a.density)).load := by
  simp [sweep,Fluid.load,receiver,max_eq_right hk,mul_assoc,Fluid.A,Fluid.B,Fluid.P]

theorem sweep_Z (L : Load) (hk : 1 ≤ k) (hx : 0 ≤ x) :
    (sweep L k).Z x = k * L.Z x := by
  rw [←sq_eq_sq₀ ((sweep L k).Z_pos hx).le (mul_pos (zero_lt_one.trans_le hk) (L.Z_pos hx)).le,
    mul_pow,Load.Z_sq _ hx,Load.Z_sq _ hx]
  simp [sweep,max_eq_right hk,mul_add,mul_assoc]

theorem sweep_v (L : Load) (hk : 1 ≤ k) (hx : 0 ≤ x) :
    k * (sweep L k).v x = L.v x := by
  rw [Load.v,Load.v,sweep_Z L hk hx,←mul_div_assoc,
    mul_div_mul_left _ _ (zero_lt_one.trans_le hk).ne']

theorem fold_narrow (ha : Fits o a) (hs : signal o L a = critical ha) : narrow o L := by
  apply lt_of_not_ge
  intro h
  exact not_le.mpr (avoids_blind ha L h) (hs.le.trans (critical_location ha).2.le)

variable (h : narrow o L) (hk : k ∈ Icc (1:ℝ) (3/2))

include h in
theorem narrow_soft : L.Z o.d < o.Z := h.trans (half_lt_self o.Z_pos)

include h hk in
theorem sweep_soft : (sweep L k).Z o.d < o.Z := by
  rw [sweep_Z L hk.1 o.rise.le]
  have hi := mul_le_mul_of_nonneg_right hk.2 (L.Z_pos o.rise.le).le
  unfold narrow at h
  linarith only [hi,h,o.Z_pos]

include h hk in
theorem sweep_mismatch :
    o.piston / 3 ≤ softMismatch o (sweep L k) ∧ softMismatch o (sweep L k) ≤ softMismatch o L := by
  have hv := (sweep L k).positive o.rise
  constructor
  · have ht : (sweep L k).Z o.d ≤ 3/4*o.Z := by
      rw [sweep_Z L hk.1 o.rise.le]
      unfold narrow at h
      linarith only [h,mul_le_mul_of_nonneg_right hk.2 (L.Z_pos o.rise.le).le]
    rw [softMismatch,Shot.piston,Load.v]
    have he := div_le_div_of_nonneg_left o.rise.le ((sweep L k).Z_pos o.rise.le) ht
    rw [div_mul_eq_div_div_swap] at he
    linarith only [he]
  exact sub_le_sub (by rw [←sweep_v L hk.1 o.rise.le]; exact le_mul_of_one_le_left hv.le hk.1) le_rfl

include hk in
theorem sweep_slope (o : Shot) (L : Load) : softSlope o (sweep L k) ≤ softSlope o L := by
  have e : L.Z 0 ≤ (sweep L k).Z 0 := by
    rw [sweep_Z L hk.1 le_rfl]
    exact le_mul_of_one_le_left (L.Z_pos le_rfl).le hk.1
  exact add_le_add
    (div_le_div_of_nonneg_left (mul_pos zero_lt_two (scale_pos o)).le (floor_pos o L)
      (mul_le_mul_of_nonneg_right e (piston_pos o).le))
    (one_div_le_one_div_of_le (L.Z_pos le_rfl) e)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.sweep_one
#print axioms Kasumi.Impact.Echo.read_one
#print axioms Kasumi.Impact.Echo.sweep_fluid
#print axioms Kasumi.Impact.Echo.sweep_Z
#print axioms Kasumi.Impact.Echo.sweep_v
#print axioms Kasumi.Impact.Echo.fold_narrow
#print axioms Kasumi.Impact.Echo.narrow_soft
#print axioms Kasumi.Impact.Echo.sweep_soft
#print axioms Kasumi.Impact.Echo.sweep_mismatch
#print axioms Kasumi.Impact.Echo.sweep_slope
