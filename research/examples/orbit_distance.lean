import reaction_feedback

/-! Difference energy of two states on the same finite grid. The
quadratic part of the elastic energy alone enters the distance. Thus it
is a seminorm, and displacement must be estimated separately. -/
noncomputable section
namespace Kasumi.Reaction.Orbit
open Finset Grid

variable {I R C : Type} [Fintype I] [Fintype R] (g : Grid I R)
  (s r : State I C)

def size (f : I → ℝ) := Real.sqrt (∑ i, f i ^ 2)

def distance :=
  Real.sqrt ((∑ i, g.mass i * (s.v i - r.v i)^2) +
    ∑ j, (g.law j).k * (g.applyB s.x j - g.applyB r.x j)^2)

theorem size_nonneg (f : I → ℝ) : 0 ≤ size f := Real.sqrt_nonneg _

theorem size_sq (f : I → ℝ) : size f ^ 2 = ∑ i, f i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem size_pair (f z : I → ℝ) :
    (∑ i, |f i| * |z i|) ≤ size f * size z := by
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (size_nonneg _) (size_nonneg _))).mp
  rw [mul_pow,size_sq,size_sq]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun i => |z i|)

theorem size_coordinate (f : I → ℝ) (i : I) : |f i| ≤ size f := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun j => f j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem nonneg : 0 ≤ distance g s r := Real.sqrt_nonneg _

theorem square : distance g s r ^ 2 =
    (∑ i, g.mass i * (s.v i - r.v i)^2) +
      ∑ j, (g.law j).k * (g.applyB s.x j - g.applyB r.x j)^2 :=
  Real.sq_sqrt (add_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (g.positive.le.trans (g.bound i)) (sq_nonneg _))
    (sum_nonneg fun j _ => mul_nonneg (g.law j).spring (sq_nonneg _)))

theorem velocity_size :
    size (s.v - r.v) ≤ distance g s r / Real.sqrt g.lower := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr g.positive)).mpr
  apply (sq_le_sq₀ (mul_nonneg (size_nonneg _) (Real.sqrt_nonneg _)) (nonneg _ _ _)).mp
  rw [mul_pow,size_sq,Real.sq_sqrt g.positive.le,square,sum_mul]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_)
    (sum_nonneg fun j _ => mul_nonneg (g.law j).spring (sq_nonneg _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (g.bound i) (sq_nonneg _)

theorem velocity (i : I) :
    |s.v i - r.v i| ≤ distance g s r / Real.sqrt g.lower :=
  (size_coordinate (s.v - r.v) i).trans (velocity_size g s r)

theorem strain (j : R) (hk : 0 < (g.law j).k) :
    |g.applyB s.x j - g.applyB r.x j| ≤ distance g s r / Real.sqrt (g.law j).k := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hk)).mpr
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (nonneg _ _ _)).mp
  rw [mul_pow,sq_abs,Real.sq_sqrt hk.le,mul_comm,square]
  exact le_add_of_nonneg_of_le (sum_nonneg fun i _ =>
    mul_nonneg (g.positive.le.trans (g.bound i)) (sq_nonneg _))
    (single_le_sum (f := fun l => (g.law l).k * (g.applyB s.x l - g.applyB r.x l)^2)
      (fun l _ => mul_nonneg (g.law l).spring (sq_nonneg _)) (mem_univ j))

theorem pairing (f : I → ℝ) :
    (∑ i, |f i| * |s.v i - r.v i|) ≤ size f * (distance g s r / Real.sqrt g.lower) :=
  (size_pair f (s.v - r.v)).trans (mul_le_mul_of_nonneg_left (velocity_size g s r)
    (size_nonneg f))

end Kasumi.Reaction.Orbit
end
#print axioms Kasumi.Reaction.Orbit.size_nonneg
#print axioms Kasumi.Reaction.Orbit.size_sq
#print axioms Kasumi.Reaction.Orbit.size_pair
#print axioms Kasumi.Reaction.Orbit.size_coordinate
#print axioms Kasumi.Reaction.Orbit.nonneg
#print axioms Kasumi.Reaction.Orbit.square
#print axioms Kasumi.Reaction.Orbit.velocity_size
#print axioms Kasumi.Reaction.Orbit.velocity
#print axioms Kasumi.Reaction.Orbit.strain
#print axioms Kasumi.Reaction.Orbit.pairing
