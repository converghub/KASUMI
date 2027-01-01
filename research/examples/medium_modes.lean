import medium_release
import medium_lake

/-! Exact reference integrals for the quadratic transverse mode. The force
is evaluated on the unit test field directly, including at zero amplitude. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Material MeasureTheory
open Material.Sweep (root root_cube)
open Impact.Solid (cofactor)

def momentM (b : Body) := 1 + ∫ x, profile (x 0)^2 ∂b.mass
def momentA (b : Body) := ∫ x, 2 * (2 * x 0)^2 ∂b.shear
def momentB (b : Body) := ∫ x, (4/3) * (2 * x 0)^4 ∂b.shear

theorem momentM_pos (b : Body) : 0 < momentM b :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => sq_nonneg _)

theorem momentA_nonneg (b : Body) : 0 ≤ momentA b :=
  integral_nonneg fun _ => by positivity

theorem momentB_nonneg (b : Body) : 0 ≤ momentB b :=
  integral_nonneg fun _ => by positivity

theorem mode_mass (b : Body) (a : ℝ) :
    massForm (shearKernel profile profile_smooth) b a 1 = a * momentM b := by
  rw [unit_mass]
  simp [massForm, displ, shearKernel, RCLike.inner_apply, Fin.sum_univ_three, momentM, pow_two]

theorem mode_simple (q : ℝ) :
    simple (shearKernel profile profile_smooth) q (fun x => (2 * x 0) * q) := by
  intro x i j
  have hh := simple_profile profile profile_smooth x i j
  simp [grad, profile_deriv] at hh
  simp [grad, hh, ite_mul, mul_ite, mul_comm]

theorem mode_point (q k p : ℝ) (x : Vec) :
    contract (piola (shearKernel profile profile_smooth) k p q x)
      (spatial (displ (shearKernel profile profile_smooth) 1) x) =
      k * (2 * (2 * x 0)^2 * q + (4/3) * (2 * x 0)^4 * q^3) := by
  have hr : root 1 = 1 := by
    apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_inj.mp
    rw [root_cube,one_pow]
  have hv := shear_volume _ (mode_simple q) x
  have hq := mode_simple q
  have h1 := mode_simple 1
  unfold simple at hq h1
  rw [grad_displ]
  simp [contract, Fin.sum_univ_three, h1]
  simp [piola,hv,hr,quarticPiola,cofactor,Matrix.adjugate_fin_three,
    contract,Fin.sum_univ_three,matrix,eye,hq]
  ring

theorem mode_work (b : Body) (q : ℝ) :
    work (shearKernel profile profile_smooth) b q 1 = momentA b * q + momentB b * q^3 := by
  have ha : Integrable (fun x : Vec => 2 * (2 * x 0)^2 * q) b.shear :=
    on_compact_integrable b.compact b.shear_inside (by fun_prop)
  have hb : Integrable (fun x : Vec => (4/3) * (2 * x 0)^4 * q^3) b.shear :=
    on_compact_integrable b.compact b.shear_inside (by fun_prop)
  simp only [work, mode_point, zero_mul, integral_zero, zero_add, one_mul]
  rw [integral_add ha hb, integral_mul_const, integral_mul_const]
  rfl

theorem lake_stiffness : 0 < momentA lake ∧ 0 < momentB lake := by
  have ha : Integrable (fun x : Vec => 2 * (2 * x 0)^2) lake.shear :=
    on_compact_integrable lake.compact lake.shear_inside (by fun_prop)
  have hb : Integrable (fun x : Vec => (4/3) * (2 * x 0)^4) lake.shear :=
    on_compact_integrable lake.compact lake.shear_inside (by fun_prop)
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun _ => by positivity) ha).mpr
    refine lt_of_lt_of_le immersed (measure_mono ?_)
    intro x hx
    change deriv profile (x 0) ≠ 0 at hx
    rw [profile_deriv] at hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  · apply (integral_pos_iff_support_of_nonneg (fun _ => by positivity) hb).mpr
    refine lt_of_lt_of_le immersed (measure_mono ?_)
    intro x hx
    change deriv profile (x 0) ≠ 0 at hx
    rw [profile_deriv] at hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.momentM_pos
#print axioms Kasumi.FreeBoundary.Medium.momentA_nonneg
#print axioms Kasumi.FreeBoundary.Medium.momentB_nonneg
#print axioms Kasumi.FreeBoundary.Medium.mode_mass
#print axioms Kasumi.FreeBoundary.Medium.mode_simple
#print axioms Kasumi.FreeBoundary.Medium.mode_point
#print axioms Kasumi.FreeBoundary.Medium.mode_work
#print axioms Kasumi.FreeBoundary.Medium.lake_stiffness
