import PressureWorkPath

/-! Exact chord deficit of the pressure error for affine coefficients, without assuming a common gauge. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
  (hs : SameLayout g k) {u v : Vec E} {x y q : Vec V}
  (hx : Solves g u x) (hy : Solves k v y)
  (hq : Solves (interpolate g k hb) (convex b u v) q)

include hx in
theorem tested_exact (p z : Vec V) :
    variation g u p (z-p)=energy g (p-x)-energy g (z-x) := by
  have he := primal g u p (z-p)
  rw [add_sub_cancel] at he
  have hp := maximizer g u p hx
  have hz := maximizer g u z hx
  rw [gap,energy_swap] at hp hz
  linarith only [he,hp,hz]

include hs
theorem path_energy (p : Vec V) :
    energy (interpolate g k hb) p=(1-b)*energy g p+b*energy k p := by
  rw [energy,path_A g k hb hs,convex,map_add,map_smul,map_smul]
  rfl

theorem path_variation (u v : Vec E) (p z : Vec V) :
    variation (interpolate g k hb) (convex b u v) p z =
      (1-b)*variation g u p z+b*variation k v p z := by
  rw [variation,path_residual g k hb hs,path_energy g k hb hs,convex,map_add,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,variation,variation]
  ring

include hx hy hq
theorem path_law (p : Vec V) :
    energy (interpolate g k hb) (p-q) +
      ((1-b)*energy g (q-x)+b*energy k (q-y)) =
      (1-b)*energy g (p-x)+b*energy k (p-y) := by
  have h := path_variation g k hb hs u v p (q-p)
  rw [tested_exact _ hq,tested_exact _ hx,tested_exact _ hy,
    sub_self,show energy (interpolate g k hb) 0=0 by simp [energy]] at h
  linarith only [h]

theorem path_ceiling (p : Vec V) {U Y : ℝ}
    (hU : energy g (p-x) ≤ U) (hY : energy k (p-y) ≤ Y) :
    energy (interpolate g k hb) (p-q) ≤ (1-b)*U+b*Y ∧ (1-b)*U+b*Y ≤ max U Y := by
  have h₀ := sub_nonneg.mpr hb.2
  refine ⟨?_,?_⟩
  · have he := path_law g k hb hs hx hy hq p
    have hd := add_nonneg (mul_nonneg h₀ (energy_nn g (q-x)))
      (mul_nonneg hb.1 (energy_nn k (q-y)))
    exact le_trans ((le_add_of_nonneg_right hd).trans_eq he)
      (add_le_add (mul_le_mul_of_nonneg_left hU h₀) (mul_le_mul_of_nonneg_left hY hb.1))
  have hu := mul_le_mul_of_nonneg_left (le_max_left U Y) h₀
  have hy' := mul_le_mul_of_nonneg_left (le_max_right U Y) hb.1
  linarith only [hu,hy']

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.tested_exact
#print axioms Kasumi.PressureWork.path_energy
#print axioms Kasumi.PressureWork.path_variation
#print axioms Kasumi.PressureWork.path_law
#print axioms Kasumi.PressureWork.path_ceiling
