import GeneralHiddenFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A common caloric equation of state with positive acoustic speed.
Its acoustic interpretation here is for the liquid (zero modulus).
The solid additionally stores the energy W(F). -/
noncomputable section
namespace Kasumi.General.Hidden
open Coupled

def caloric (ρ s : ℝ) : ℝ := Real.log ρ + Real.exp s
def pressure (ρ s : ℝ) : ℝ := ρ^2 * deriv (fun r => caloric r s) ρ
def temperature (ρ s : ℝ) : ℝ := deriv (caloric ρ) s
def sound (ρ s : ℝ) : ℝ := Real.sqrt (deriv (fun r => pressure r s) ρ)
def entropy (f : Bulk.Field) (x : X) := Real.log (f.e x)
def mach (f : Bulk.Field) (x : X) :=
  Real.sqrt (∑ j, (f.v x j)^2) / sound (f.ρ x) (entropy f x)

theorem pressure_eq (ρ s : ℝ) : pressure ρ s = ρ := by
  by_cases hz : ρ = 0
  · simp [pressure, hz]
  unfold pressure caloric
  rw [((Real.hasDerivAt_log hz).add_const (Real.exp s)).deriv]
  rw [sq, mul_assoc, mul_inv_cancel₀ hz, mul_one]

theorem temperature_eq (ρ s : ℝ) : temperature ρ s = Real.exp s :=
  ((Real.hasDerivAt_exp s).const_add (Real.log ρ)).deriv

theorem sound_eq (ρ s : ℝ) : sound ρ s = 1 := by
  unfold sound
  simp_rw [pressure_eq]
  rw [(hasDerivAt_id' ρ).deriv, Real.sqrt_one]

variable (b c U : ℝ) (i : I) (x : X)

theorem state (ht : 0 ≤ x 0) :
    let f := mix b c U i
    f.pressure x = pressure (f.ρ x) (entropy f x) ∧
    f.e x = caloric (f.ρ x) (entropy f x) ∧
    f.e x = temperature (f.ρ x) (entropy f x) := by
  dsimp only
  rw [pressure_eq, temperature_eq, caloric, entropy, Real.exp_log (mix_positive b c U i x ht)]
  simp [mix, Shear.field]

/-- Temperature times the material entropy rate equals viscous power.
Entropy has no spatial variation on these fields. -/
theorem entropy_rate (ht : 0 ≤ x 0) (z : ℝ → X) (hz : ∀ t, z t 0 = t) :
    let f := mix b c U i
    HasDerivAt (fun t => entropy f (z t))
      ((trial b c U x i).viscous / temperature (f.ρ x) (entropy f x)) (x 0) := by
  dsimp only
  rw [← (state b c U i x ht).2.2, mix_viscous]
  have h : 0 < (1:ℝ) + slope b c i ^ 2 * x 0 := mix_positive b c U i x ht
  simp only [entropy, mix, Shear.field, hz]
  have hd := (((hasDerivAt_id' (x 0)).const_mul (slope b c i ^ 2)).const_add 1).log h.ne'
  simpa only [mul_one] using hd

theorem liquid_mach (r : Bool) (hU : 0 ≤ U) (hy : x 2 = 0) :
    solid (0, r) = false ∧ mach (mix b c U (0, r)) x = U := by
  refine ⟨rfl, ?_⟩
  rw [mach, sound_eq, div_one]
  simpa +decide [mix, Shear.field, hy, Fin.sum_univ_three] using Real.sqrt_sq hU

end Kasumi.General.Hidden
#print axioms Kasumi.General.Hidden.pressure_eq
#print axioms Kasumi.General.Hidden.temperature_eq
#print axioms Kasumi.General.Hidden.sound_eq
#print axioms Kasumi.General.Hidden.state
#print axioms Kasumi.General.Hidden.entropy_rate
#print axioms Kasumi.General.Hidden.liquid_mach
