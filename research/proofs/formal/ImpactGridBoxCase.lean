import ImpactGridBoxOutput

/-!
Rational case data determine both comparator amplitudes. This links the forward
check to the formal moving-slab experiment at any legal material setting.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

open Atlas
open Rail.AppMaterial (Inputs Legal rig initialPressure)

def impactRise (z : Inputs) := 2*(z.shockMach^2-1)/(z.gamma+1)
def modulus (z : Inputs) :=
  z.materialGamma * initialPressure z + (z.materialGamma+1)/2 * impactRise z
def compression (z : Inputs) := modulus z / (modulus z-impactRise z)
def mass (z : Inputs) := 2*z.length*z.radius*(z.density+z.density*compression z)
def kinetic (z : Inputs) := mass z*z.drift^2
def loading (z : Inputs) := mass z*z.alpha^2

def output (p : ℕ) (z : Inputs) (d : Grid) :=
  increment p z.duration (kinetic z) (loading z) z.nu z.stiffness d

variable {z : Inputs} (e : Legal z)

theorem impactRise_eq : (impactRise z:ℝ) = (rig e).o.d := by
  change _ = (1/(z.gamma:ℝ)+2*((z.shockMach:ℝ)^2-1)/(z.gamma+1)) - 1/z.gamma
  simp [impactRise]

theorem modulus_eq : (modulus z:ℝ) = (rig e).o.K := by
  rw [modulus,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,impactRise_eq e]
  simp only [initialPressure,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rfl

theorem compression_eq : (compression z:ℝ) = (rig e).o.r := by
  rw [compression,Rat.cast_div,Rat.cast_sub,modulus_eq e,impactRise_eq e,Shot.r]

theorem mass_eq : (mass z:ℝ) = TrackingLens.amount e := by
  rw [TrackingLens.amount_eq,mass]
  push_cast
  rw [compression_eq e]
  rfl

theorem kinetic_eq : (kinetic z:ℝ) = SurveyApp.kinetic e := by
  rw [kinetic,Rat.cast_mul,Rat.cast_pow,mass_eq e,SurveyApp.kinetic]

theorem loading_eq : (loading z:ℝ) = SurveyApp.load e := by
  rw [loading,Rat.cast_mul,Rat.cast_pow,mass_eq e,SurveyApp.load]

theorem output_holds {s : Box} (hu : z.duration ≤ 100) (he : output p z d = some s) :
    Holds s (SurveyApp.output e d) :=
  increment_output e hu (kinetic_eq e) (loading_eq e) he

theorem all_grids (p : ℕ) (hu : z.duration ≤ 100) (d : Grid) :
    ∃ s, output p z d = some s ∧ Holds s (SurveyApp.output e d) := by
  obtain ⟨s,hs⟩ := (increment_iff p z.duration (kinetic z) (loading z) z.nu z.stiffness d).mpr
    ⟨e.2.2.2.2.2.2.1,hu⟩
  exact ⟨s,hs,output_holds e hu hs⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.impactRise_eq
#print axioms Kasumi.Impact.Port.GridBox.modulus_eq
#print axioms Kasumi.Impact.Port.GridBox.compression_eq
#print axioms Kasumi.Impact.Port.GridBox.mass_eq
#print axioms Kasumi.Impact.Port.GridBox.kinetic_eq
#print axioms Kasumi.Impact.Port.GridBox.loading_eq
#print axioms Kasumi.Impact.Port.GridBox.output_holds
#print axioms Kasumi.Impact.Port.GridBox.all_grids
