import ImpactTracerTime
import ImpactReleaseFieldFan

/-! Separate the liquid mass by the actual dynamic viscosity.
The localization has no wave-speed or front parameter. On release,
the mass with zero viscosity agrees almost everywhere with the fan. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {z : X}

def dilatingMass : Scalar := fun z =>
  if (field d w b i z).μ z = 0 then materialMass d w b i .liquid 0 z else 0

def shearingMass : Scalar := fun z =>
  if (field d w b i z).μ z = 0 then 0 else materialMass d w b i .liquid 0 z

theorem shear_complement (z : X) :
    shearingMass d w b i z = materialMass d w b i .liquid 0 z - dilatingMass d w b i z := by
  unfold shearingMass dilatingMass
  split <;> simp

theorem active_plateau (he : field d w b i z = Second.state d w b i z) :
    dilatingMass d w b i z = 0 := by
  by_cases hl : S.material z = .liquid
  · rw [dilatingMass,he,(Second.zones d w b i z).1 hl]
    exact if_neg (mul_pos d.viscosity (Second.liquidZone S z).1.density).ne'
  simp [dilatingMass,materialMass,hl]

theorem dilating_fan (hn : (S.water.delta S.load < 0)) (hz : z ∈ w.box)
    (hf : Release.Second.inFan S z) :
    dilatingMass d w b i z = materialMass d w b i .liquid 0 z ∧
    materialMass d w b i .liquid 0 z =
      Fan.rho S.water.post S.water.v (Fan.xi S.depth S.arrive z) := by
  have he : field d w b i z = Release.Second.fanBody d b i S := by
    rw [field,if_pos hn,Release.Second.state_selection d w b i hn hz,if_pos hf]
  constructor
  · rw [dilatingMass,he]
    exact if_pos rfl
  rw [materialMass,if_pos (Release.Second.fan_material w hn hz hf),he]
  change _ * (1:ℝ) = _
  rw [mul_one]
  rfl

theorem fan_membership :
    ∀ᵐ z ∂volume.restrict w.box, z ∈ Release.fanRegion w ↔ Release.Second.inFan S z := by
  have ht : ∀ᵐ z : X ∂volume, z 0 ≠ S.arrive :=
    Measure.ae_eval_ne (fun _ : Slot => (volume : Measure ℝ)) 0 S.arrive
  have he := Partition.beside_ae S.arrive w.finish (reverseLine S)
    (reverseLine S) (Release.forward S)
  filter_upwards [Second.box_ae w,ae_restrict_of_ae ht,ae_restrict_of_ae he] with z hz ht he
  constructor
  · intro hf
    exact ⟨lt_of_le_of_ne hf.1.1 ht.symm,
      not_le.mp (fun hu => he ⟨hf.1,⟨hf.2.1.1,hu⟩,hf.2.2⟩ hf),hf.2.1.2⟩
  intro hf
  exact ⟨⟨hf.1.le,hz.1.2⟩,⟨hf.2.1.le,hf.2.2⟩,hz.2.2⟩

theorem dilating_support (hn : (S.water.delta S.load < 0)) :
    dilatingMass d w b i =ᵐ[volume.restrict w.box]
      (Release.fanRegion w).indicator (materialMass d w b i .liquid 0) := by
  filter_upwards [Second.box_ae w,fan_membership w] with z hz hf
  by_cases hk : z ∈ Release.fanRegion w
  · rw [Set.indicator_of_mem hk]
    exact (dilating_fan d w b i hn hz (hf.mp hk)).1
  rw [Set.indicator_of_not_mem hk]
  apply active_plateau
  rw [field,if_pos hn,Release.Second.state_selection d w b i hn hz,if_neg (mt hf.mpr hk)]

theorem dilating_zero (hn : ¬ (S.water.delta S.load < 0)) (z : X) :
    dilatingMass d w b i z = 0 := by
  apply active_plateau
  rw [field,if_neg hn]
  rfl

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.shear_complement
#print axioms Kasumi.Impact.Solution.active_plateau
#print axioms Kasumi.Impact.Solution.dilating_fan
#print axioms Kasumi.Impact.Solution.fan_membership
#print axioms Kasumi.Impact.Solution.dilating_support
#print axioms Kasumi.Impact.Solution.dilating_zero
