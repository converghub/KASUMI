import ImpactDiffuseFrontShearEnergy
import ImpactDiffuseFrontShearCarrier

/-!
Local conservation of the projected mechanical energy increment. Its density and axial flux
are exactly the increments of the physical total-energy row. The two wave contributions are
separately conserved through the moving shock.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def waveEnergy (l : ℝ) (f : Signal) := carrier D l (fun t => D.k*(f.value t)^2)
def excess (k : Slot) (z : X) :=
  waveEnergy D (fast D) P.plus j k z + waveEnergy D (slow D) P.minus j k z

theorem wave_energy_weak (l : ℝ) (hl : 0 < l) (f : Signal) :
    Weak (readout (halves D) (waveEnergy D l f)) 0 :=
  transmission D l _ hl (continuous_const.mul (f.regular.continuous.pow 2))

theorem excess_weak : Weak (readout (halves D) (excess D P)) 0 :=
  add_weak (wave_energy_weak D _ (fast_pos D) P.plus) (wave_energy_weak D _ (slow_pos D) P.minus)

theorem mode_flux (l S : ℝ) (f : Signal) :
    Interface.normal (waveEnergy D l f j) x ν S =
      (propagation D j l-S)*((stretchX D j)⁻¹*(D.k*(signal D j l f x)^2)) := by
  simp +decide [Interface.normal,waveEnergy,carrier,transportCurrent,direction,
    Fin.sum_univ_three,basis,Pi.single_apply,amount,signal,ν]
  ring

theorem excess_flux (S : ℝ) :
    Interface.normal (excess D P j) x ν S = increment D P j x S := by
  unfold excess
  rw [Interface.normal_add,mode_flux,mode_flux,mechanical]
  have ht := (stretch_pos D j).ne'
  rw [show velocity D j 0 = D.speed + D.m*stretchX D j from rfl]
  unfold tilt velocityZ propagation fast slow Regime.k
  field_simp
  ring

theorem physical_components :
    excess D P j 0 x = total (body D P j) 0 x - total (DiffuseFront.body D j) 0 x ∧
    excess D P j 1 x = total (body D P j) 1 x - total (DiffuseFront.body D j) 1 x := by
  have ht (C : Current) (S : ℝ) : Interface.normal C x ν S = C 1 x-S*C 0 x := by
    simp +decide [Interface.normal,ν,Fin.sum_univ_three]
  have h := excess_flux D P j x 0
  have g := excess_flux D P j x 1
  rw [increment,ht,ht,ht] at h g
  constructor <;> linarith only [h,g]

theorem excess_density (hx : OnPlane D x) :
    excess D P j 0 x = (stretchX D j)⁻¹ *
      (D.k*((P.plus.value (x 0))^2+(P.minus.value (x 0))^2)) := by
  simp +decide [excess,waveEnergy,carrier,transportCurrent,direction,basis,Pi.single_apply,
    amount,phase_trace D j _ _ hx]
  ring

theorem energy_compression (hx : OnPlane D x) :
    excess D P true 0 x = D.r*excess D P false 0 x := by
  rw [excess_density D P _ _ hx,excess_density D P _ _ hx]
  simp [stretchX]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.wave_energy_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.excess_weak
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mode_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.excess_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.physical_components
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.excess_density
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.energy_compression
