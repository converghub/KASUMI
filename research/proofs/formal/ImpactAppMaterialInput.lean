import ImpactArcProfileObserve
import ImpactWindowFull

/-! Rational parameters for a travelling cylindrical case. All fields of the drive, gas, upper liquid and solid are constructed without a supplied solution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

structure Inputs where
  mach : ℚ
  shockMach : ℚ
  gamma : ℚ
  curl : ℚ
  variation : ℚ
  density : ℚ
  materialGamma : ℚ
  offset : ℚ
  capacity : ℚ
  energy : ℚ
  alpha : ℚ
  nu : ℚ
  stiffness : ℚ
  slip : ℚ
  drift : ℚ
  exchange : ℚ
  radius : ℚ
  tension : ℚ
  length : ℚ
  duration : ℚ
  fraction : ℚ
  certified : Bool

variable (z : Inputs)

abbrev GasOK := 0 ≤ z.mach ∧ 1 < z.shockMach ∧ 1 < z.gamma ∧
  0 < z.variation ∧ z.variation < 1

abbrev MaterialOK := 0 < z.density ∧ 1 < z.materialGamma ∧
  0 ≤ z.offset ∧ 0 < z.capacity

abbrev DriveOK := 0 < z.alpha ∧ 0 < z.nu ∧ 0 < z.stiffness ∧
  0 < z.slip ∧ 0 < z.drift ∧ 0 < z.exchange ∧ z.exchange < 1

abbrev ScopeOK := 0 < z.radius ∧ 0 < z.tension ∧ 0 < z.length ∧
  0 < z.duration ∧ z.duration ≤ z.nu/z.stiffness ∧ 0 < z.fraction ∧ z.fraction < 1

abbrev Legal := GasOK z ∧ MaterialOK z ∧ DriveOK z ∧ ScopeOK z

variable {z}

def drive (h : DriveOK z) : Drive :=
  ⟨z.alpha,z.nu,z.stiffness,z.slip,z.drift,z.exchange,
    by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2.1,
    by exact_mod_cast h.2.2.2.1,by exact_mod_cast h.2.2.2.2.1,
    by exact_mod_cast h.2.2.2.2.2.1,by exact_mod_cast h.2.2.2.2.2.2⟩

def gas (h : GasOK z) : Crossing.Params :=
  ⟨z.gamma,z.shockMach,by exact_mod_cast h.2.2.1,by exact_mod_cast h.2.1⟩

def caloric (h : MaterialOK z) : StiffPhase.EOS :=
  ⟨z.materialGamma,z.offset,z.energy,z.capacity,by exact_mod_cast h.2.1,
    by exact_mod_cast h.2.2.1,by exact_mod_cast h.2.2.2⟩

def vessel (h : ScopeOK z) : Rim.Arc :=
  ⟨z.radius,z.tension,by exact_mod_cast h.1,by exact_mod_cast h.2.1⟩

def rig (h : Legal z) : Rig :=
  build (drive h.2.2.1) (gas h.1) ((z.mach:ℝ)-z.shockMach) (caloric h.2.1)
    (ρ := z.density) (by exact_mod_cast h.2.1.1)

def vortex (h : Legal z) : Crossing.Profile :=
  ArcProfile.inlet (rig h) z.curl (ε := z.variation)
    (by exact_mod_cast h.1.2.2.2.1) (by exact_mod_cast h.1.2.2.2.2)

theorem observation (h : Legal z) {x : X} (hx : x 2 = -1/2) :
    Observable (rig h) (vortex h) x z.mach z.shockMach z.curl :=
  ArcProfile.central (rig h) _ _ _ (by exact_mod_cast h.1.1) rfl hx

theorem complete (h : Legal z) {w : ℝ} (hw : Reinforced.weight (rig h) ≤ w) :
    Window.Complete (rig h) (Reinforced.material (rig h) w) w :=
  Window.complete (Window.direct hw)
    (((critical_slip_nonpos (rig h)).mpr le_rfl).trans (rig h).d.slip.le)

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.observation
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.complete
