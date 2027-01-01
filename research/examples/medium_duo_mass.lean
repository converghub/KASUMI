import medium_duo
import medium_observe
import medium_metric

/-! The translation and shear modes are visible on the lake. Three moments
of the reference mass determine their full symmetric inertia matrix. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory
open scoped RealInnerProductSpace

def mass0 (b : Body) := ∫ _x : Vec, (1 : ℝ) ∂b.mass
def mass1 (b : Body) := ∫ x, profile (x 0) ∂b.mass
def mass2 (b : Body) := ∫ x, profile (x 0)^2 ∂b.mass

theorem duo_visible : Visible duoKernel lake := by
  intro v hv
  have eval (z : ℝ) (hz : |z| ≤ 1) : v 0 + profile z * v 1 = 0 := by
    have he := congrFun (hv (Benchmark.point z 0) (Benchmark.label hz (by norm_num))) 1
    simpa [duo_value, Benchmark.point] using he
  have h0 := eval 0 (by norm_num)
  have h1 := eval 1 (by norm_num)
  norm_num [profile] at h0 h1
  ext i
  fin_cases i <;> simp <;> linarith only [h0, h1]

theorem duo_mass (b : Body) (I : Inertia duoKernel b) (a w : Duo) :
    bilinear I a w = ((mass0 b + I.weight) * a 0 + mass1 b * a 1) * w 0 +
      (mass1 b * a 0 + (mass2 b + I.weight) * a 1) * w 1 := by
  have ha : vec2 (a 0) (a 1) = a := by
    ext i
    fin_cases i <;> rfl
  have hw := vec2_work (a 0) (a 1) w
  rw [ha] at hw
  have he (x : Vec) :
      (∑ i, displ duoKernel a x i * displ duoKernel w x i) =
      1 * (a 0 * w 0) + profile (x 0) * (a 0 * w 1 + a 1 * w 0) +
        profile (x 0)^2 * (a 1 * w 1) := by
    simp [Fin.sum_univ_three, duo_value]
    ring
  have hp : Continuous (fun x : Vec => profile (x 0)) :=
    profile_smooth.continuous.comp (continuous_apply _)
  have h0 : Integrable (fun _x : Vec => (1 : ℝ)) b.mass := integrable_const _
  have h1 := mass_integrable b hp
  have h2 := mass_integrable b (hp.pow 2)
  rw [mass_formula, hw]
  simp_rw [he]
  rw [integral_add ((h0.mul_const _).add'' (h1.mul_const _)) (h2.mul_const _),
    integral_add (h0.mul_const _) (h1.mul_const _), integral_mul_const, integral_mul_const,
    integral_mul_const, mass0, mass1, mass2]
  ring

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.duo_visible
#print axioms Kasumi.FreeBoundary.Medium.duo_mass
