import GrainExchangeVolume

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Evaluated homogeneous moments, kinetic energy and mixed rigid work.
All coordinates are relative to the centre of mass. -/

def coordinatePair (x y : V) : Bilinear3 :=
  LinearMap.mk₂ ℝ (fun u v => dot u x * dot v y)
    (by intros; dsimp only; rw [dot_add,add_mul])
    (by intros; dsimp only; rw [dot_smul,mul_assoc,smul_eq_mul])
    (by intros; dsimp only; rw [dot_add,mul_add])
    (by intros; dsimp only; rw [dot_smul,smul_eq_mul,mul_left_comm])

def spinPair (x y : V) : Bilinear3 :=
  LinearMap.mk₂ ℝ (fun u v => dot (cross x u) (cross y v))
    (by intros; dsimp only; rw [cross_ra,dot_add])
    (by intros; dsimp only; rw [cross_rs,dot_smul,smul_eq_mul])
    (by intros; dsimp only; rw [cross_ra,dot_right_add])
    (by intros; dsimp only; rw [cross_rs,dot_right_smul,smul_eq_mul])

def rigidAt (z : Motion) (v : V) := z.1 + cross z.2 v

theorem negative_cross (x y : V) : cross x (-y) = -cross x y := by
  rw [← neg_one_smul ℝ y,cross_rs,neg_one_smul]

theorem negative_dot (x y : V) : dot (-x) y = -dot x y := by
  rw [← neg_one_smul ℝ x,dot_smul,neg_one_mul]

theorem paired_even (x y : V) :
    EvenPart (fun v => dot v x * dot v y) 0 (coordinatePair x y) := by
  intro v
  change (dot v x * dot v y + dot (-v) x * dot (-v) y)/2 = 0 + dot v x * dot v y
  rw [negative_dot,negative_dot]
  ring

theorem rigid_even (z y : Motion) :
    EvenPart (fun v => dot (rigidAt z v) (rigidAt y v))
      (dot z.1 y.1) (spinPair z.2 y.2) := by
  intro v
  change (_ + _)/2 = dot z.1 y.1 + dot (cross z.2 v) (cross y.2 v)
  simp only [rigidAt,negative_cross,← sub_eq_add_neg,dot_add,dot_right_add,dot_sub,dot_right_sub]
  ring

variable (g : Grain)
theorem volume_mass : uniformVolume g (fun _ => 1) = g.M := by
  have h : EvenPart (fun _ => 1) 1 0 := by intro v; norm_num
  rw [← six_integral g _ _ _ h]
  simp only [mul_one,six_mass]

theorem volume_mean (x : V) : uniformVolume g (fun r => dot r x) = 0 := by
  have h : EvenPart (fun r => dot r x) 0 0 := by intro v; simp [negative_dot]
  rw [← six_integral g _ _ _ h]
  simp only [← dot_smul,← sum_dot,six_centroid]
  simp [dot]

theorem volume_second (x y : V) :
    uniformVolume g (fun r => dot r x * dot r y) =
      g.M/5 * (g.a^2*dot x y + (g.c^2-g.a^2)*dot g.n x*dot g.n y) := by
  rw [← six_integral _ _ _ _ (paired_even x y)]
  simp only [← mul_assoc,six_covariance]

theorem volume_metric (z y : Motion) :
    uniformVolume g (fun r => dot (rigidAt z r) (rigidAt y r)) = metric g z y := by
  rw [← six_integral _ _ _ _ (rigid_even z y)]
  exact six_metric _ _ _

theorem volume_energy (z : Motion) :
    uniformVolume g (fun r => dot (rigidAt z r) (rigidAt z r)) = bodyK g z :=
  volume_metric _ _ _

theorem volume_response (z : Motion) (j : Slot → V) :
    uniformVolume g (fun r => dot (rigidAt z r) (rigidAt (response g j) r)) =
      ∑ q, dot (rigid g z q) (j q) := by
  rw [volume_metric,response_work]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.negative_cross
#print axioms Kasumi.GrainExchange.negative_dot
#print axioms Kasumi.GrainExchange.paired_even
#print axioms Kasumi.GrainExchange.rigid_even
#print axioms Kasumi.GrainExchange.volume_mass
#print axioms Kasumi.GrainExchange.volume_mean
#print axioms Kasumi.GrainExchange.volume_second
#print axioms Kasumi.GrainExchange.volume_metric
#print axioms Kasumi.GrainExchange.volume_energy
#print axioms Kasumi.GrainExchange.volume_response
