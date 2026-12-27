import PressureWorkAdapted

/-! Quadratic control all the way up to each endpoint. An adapted gauge makes one auxiliary solve on the old operator sufficient. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {V E : Type*} [Fintype V] [Fintype E] (g k : Mesh V E)
  {u : Vec E} {z w : Vec V}

theorem mobility_control (v w : Vec V) (c d : ℝ) (hc : 0 ≤ c)
    (hb : c*energy g v ≤ energy k v)
    (hr : A k v=d • A g w) :
    c*energy k v ≤ d^2*energy g w := by
  have he : energy k v=d*dot V v (A g w) := by rw [energy,hr,map_smul,smul_eq_mul]
  have hz := energy_nn g (c • v-d • w)
  rw [energy_sub,energy_scaled,energy_scaled,map_smul (A g),map_smul (dot V),
    LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at hz
  have ht := congrArg (fun x => c*x) he
  dsimp only at ht
  linarith only [hz,ht,mul_le_mul_of_nonneg_left hb hc]

variable (hs : SameLayout g k) {t : ℝ} (ht : t ∈ Domain)
  {q : Vec V} (hq : Solves (interpolate g k ht) u q)
include hs hq

omit [Fintype V] in
theorem move_affine (z : Vec V) :
    A (interpolate g k ht) (q-z) = (1-t) • residual g u z + t • residual k u z := by
  rw [solve_change _ _ z hq,←fixed_path u t,path_residual g k ht hs,fixed_path]
  rfl

theorem left_movement (hz : Solves g u z) (he : A g w=residual k u z) :
    (1-t)*energy (interpolate g k ht) (q-z) ≤ t^2*energy g w := by
  refine mobility_control g _ _ _ _ _ (sub_nonneg.mpr ht.2) ?_ ?_
  · rw [path_energy g k ht hs]
    exact le_add_of_nonneg_right (mul_nonneg ht.1 (energy_nn ..))
  rw [move_affine g k hs ht hq,show residual g u z=0 from sub_eq_zero.mpr hz.symm,
    smul_zero,zero_add,he]

theorem right_movement (hz : Solves k u z) (he : A k w=residual g u z) :
    t*energy (interpolate g k ht) (q-z) ≤ (1-t)^2*energy k w := by
  refine mobility_control k _ _ _ _ _ ht.1 ?_ ?_
  · rw [path_energy g k ht hs]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) (energy_nn ..))
  rw [move_affine g k hs ht hq,show residual k u z=0 from sub_eq_zero.mpr hz.symm,
    smul_zero,add_zero,he]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.mobility_control
#print axioms Kasumi.PressureWork.move_affine
#print axioms Kasumi.PressureWork.left_movement
#print axioms Kasumi.PressureWork.right_movement
