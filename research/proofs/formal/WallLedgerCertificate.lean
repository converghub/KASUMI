import WallLedgerEllipse

/-! Directly checkable scalar data. Energy is doubled, so it is an
integer quadratic form on a dyadic velocity grid. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

structure Report where
  shift : ℝ
  base : ℝ
  A : ℝ
  B : ℝ
  C : ℝ

def read (u v h k : Vec E) (p q : Vec V) : Report :=
  ⟨drift g u v p, offset g u v p q, sqN (R g) h, sqN (R g) k, bil (R g) h k⟩

def Region (r : Report) (signed squared : ℝ) : Prop :=
  let x := signed-r.shift
  let y := squared-r.base
  0 ≤ squared ∧
  0 ≤ x ∧ x ≤ r.A ∧
  (2*y-r.C)^2 ≤ r.A*r.B ∧
  (r.A*y-r.C*x)^2 ≤ x*(r.A-x)*(r.A*r.B-r.C^2)

theorem distance_nn (u v : Vec E) : 0 ≤ distanceSq g u v :=
  sq_nonnegative _ (R_nn g)

variable {u v h k : Vec E} {p q : Vec V}
  (hu : Cert g u p h) (hz : Cert g (polar u v) q k)

include hu hz in
theorem simultaneous :
    Region (read g u v h k p q) (kinetic g u v) (distanceSq g u v) := by
  unfold Region read
  refine ⟨distance_nn g _ _,?_⟩
  simp only [kinetic_read g hu,distance_read g hu hz,add_sub_cancel_left]
  exact ⟨(diagonal_bounds g h).1,(diagonal_bounds g h).2,cross g h k,ellipse g h k⟩

include hu in
theorem signed_interval (v : Vec E) :
    drift g u v p ≤ kinetic g u v ∧ kinetic g u v ≤ drift g u v p + sqN (R g) h := by
  rw [kinetic_read g hu]
  exact ⟨le_add_of_nonneg_right (diagonal_bounds g h).1,
    add_le_add_left (diagonal_bounds g h).2 _⟩

include hu in
theorem dissipation_interval :
    sqN (R g) u - sqN (R g) (corrected g u p) ≤ sqN (R g) (Q g u) ∧
    sqN (R g) (Q g u) ≤ sqN (R g) u - sqN (R g) (corrected g u p) + sqN (R g) h := by
  have hi := signed_interval g hu u
  rwa [kinetic,drift,orthogonal g u,add_sub_cancel_left,←orthogonal g u] at hi

include hu in
theorem pressure_interval (a : Vec V) :
    let base := sqN (R g) (corrected g u a)-sqN (R g) (corrected g u p)
    max 0 base ≤ pressureSq g u a ∧ pressureSq g u a ≤ base+sqN (R g) h := by
  dsimp
  have hn : 0 ≤ pressureSq g u a := sq_nonnegative _ (R_nn g)
  rw [max_le_iff]
  refine ⟨⟨hn,?_⟩,?_⟩ <;> rw [pressure_read g hu]
  · exact le_add_of_nonneg_right (diagonal_bounds g h).1
  · exact add_le_add_left (diagonal_bounds g h).2 _

include hu hz in
theorem distance_interval {t : ℝ} (ht : 0 ≤ t) (ht' : sqN (R g) h * sqN (R g) k ≤ t^2) :
    let base := 2*offset g u v p q + bil (R g) h k
    max 0 ((base-t)/2) ≤ distanceSq g u v ∧ distanceSq g u v ≤ (base+t)/2 := by
  have he := (cross_abs g h k).trans (Real.sqrt_le_iff.mpr ⟨ht,ht'⟩)
  dsimp
  rw [max_le_iff]
  refine ⟨⟨distance_nn g _ _,?_⟩,?_⟩ <;> rw [distance_read g hu hz] <;>
    linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

include hu in
theorem settled_sign (v : Vec E) :
    (0 < drift g u v p → 0 < kinetic g u v) ∧
    (drift g u v p + sqN (R g) h < 0 → kinetic g u v < 0) := by
  obtain ⟨lo,hi⟩ := signed_interval g hu v
  exact ⟨fun hh => lt_of_lt_of_le hh lo,fun hh => lt_of_le_of_lt hi hh⟩

include hu hz in
theorem joint_width :
    (Real.sqrt (sqN (R g) h * sqN (R g) k))^2 =
      sqN (R g) h * sqN (R g) k ∧
    (2*(distanceSq g u v-offset g u v p q)-bil (R g) h k)^2 ≤
      sqN (R g) h * sqN (R g) k := by
  exact ⟨Real.sq_sqrt (mul_nonneg (sq_nonnegative _ (R_nn g)) (sq_nonnegative _ (R_nn g))),
    (simultaneous g hu hz).2.2.2.1⟩

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.distance_nn
#print axioms Kasumi.WallLedger.simultaneous
#print axioms Kasumi.WallLedger.signed_interval
#print axioms Kasumi.WallLedger.dissipation_interval
#print axioms Kasumi.WallLedger.pressure_interval
#print axioms Kasumi.WallLedger.distance_interval
#print axioms Kasumi.WallLedger.settled_sign
#print axioms Kasumi.WallLedger.joint_width
