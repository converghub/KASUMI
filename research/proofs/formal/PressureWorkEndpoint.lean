import PressureWorkCrossing

/-! Endpoint tests control the movement of the solution at an interior parameter, including rank-deficient endpoint systems. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (k : Mesh V E) {b t : ℝ} (hb : b ∈ Domain) (ht : t ∈ Domain)
  (hs : SameLayout g k) {u v : Vec E} {z q : Vec V}
  (hz : Solves (interpolate g k hb) (convex b u v) z)
  (hq : Solves (interpolate g k ht) (convex t u v) q)

theorem energy_scaled (a : ℝ) (x : Vec V) : energy g (a • x)=a^2 * energy g x := by
  rw [energy,map_smul (A g),map_smul (dot V),LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,energy]
  ring

theorem completed_test {u : Vec E} {z x : Vec V} (hx : Solves g u x)
    (y : Vec V) (c d : ℝ) :
    0 ≤ c^2*energy g y+2*c*d*dot V y (residual g u z)+d^2*energy g (x-z) := by
  have hp := energy_nn g (c • y+d • (x-z))
  rw [energy_add,energy_scaled,energy_scaled,map_smul (A g),map_smul (dot V),
    LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,solve_change g u z hx] at hp
  linarith only [hp]

omit [Fintype V] in
include hs hz hq in
theorem moved_residual :
    A (interpolate g k ht) (q-z) =
      (t-b) • (residual k v z-residual g u z) := by
  have he : residual (interpolate g k hb) (convex b u v) z=0 :=
    sub_eq_zero.mpr (Eq.symm hz)
  rw [solve_change _ _ _ hq,←sub_zero (residual _ _ _),←he,
    path_residual g k hb hs,path_residual g k ht hs,convex,convex]
  module

include hs hz hq in
theorem displacement :
    energy (interpolate g k ht) (q-z) =
      (t-b)*(dot V (q-z) (residual k v z)-dot V (q-z) (residual g u z)) := by
  rw [energy,moved_residual g k hb ht hs hz hq,map_smul,smul_eq_mul,map_sub]

include hs in
theorem portion {c : ℝ} (h₀ : c ≤ 1-t) (h₁ : c ≤ t) (y : Vec V) :
    c*(energy g y+energy k y) ≤ energy (interpolate g k ht) y := by
  rw [path_energy g k ht hs,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h₀ (energy_nn ..))
    (mul_le_mul_of_nonneg_right h₁ (energy_nn ..))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.energy_scaled
#print axioms Kasumi.PressureWork.completed_test
#print axioms Kasumi.PressureWork.moved_residual
#print axioms Kasumi.PressureWork.displacement
#print axioms Kasumi.PressureWork.portion
