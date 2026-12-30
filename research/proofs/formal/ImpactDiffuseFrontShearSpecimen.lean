import ImpactDiffuseFrontShearPercent
import ImpactDiffuseFrontShearReconstruction

/-!
An exact rational operating point on the analytic passing-pulse family. The shock moves
through material at rest in the laboratory at the central crossing. Mechanical power here is
the normal increment over the unsheared state and is separate from the heating measurement.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

def specimenWave := passing specimen 0 1 1

theorem specimen_center :
    let D := specimen
    let P := specimenWave
    OnPlane D 0 ∧ relativeMach D P false 0 = 5/3 ∧ laboratory D P 0 = 0 ∧
    curl (body D P false) 0 1 = 1 ∧ curl (body D P true) 0 1 = 2 ∧
    (∀ j, throughput D P j 0 = 4 ∧ increment D P j 0 D.speed = 5/8) ∧
    pvEstimate D P 0 = 5 := by
  intro D P
  have hx : OnPlane D 0 := by simp [OnPlane]
  have ht (j : Bool) := at_center D 0 1 1 j 0 one_pos hx rfl
  obtain ⟨_,hl,hm,_⟩ := DiffuseFront.unit_window
  have he : D.r = 2 ∧ slow D = 4 ∧ fast D = 6 ∧ D.k = 1 ∧ D.heating = 5 := by
    norm_num [D,specimen,setup,Regime.r,slow,fast,Regime.k,Regime.heating,Regime.m,
      Regime.gain]
  obtain ⟨hr,hs,hf,hk,hh⟩ := he
  have hc : incident D P ((0:X) 0) ≠ 0 := by
    rw [←upstream D P _ hx]
    exact ((ht false).1.trans_ne one_ne_zero)
  refine ⟨hx,hm,(ht false).2.2.2.trans hl,(ht false).1,?_,fun j => ⟨?_,?_⟩,?_⟩
  · exact (ht false).2.1.trans (by rw [hr,mul_one])
  · exact (ht j).2.2.1.trans (by rw [hs,mul_one])
  · rw [power_trace D P j 0 hx,transmittedPower,hf,hs,hk]
    change 1*(6*((passing D 0 1 1).plus.value 0)^2 +
      4*((passing D 0 1 1).minus.value 0)^2) = 5/8
    norm_num [passing,pulse_center]
  exact (baseline_estimate D P _ hx hc).trans hh

theorem specimen_window :
    let D := specimen
    let P := specimenWave
    let s := sensor D P 0 1
    Certified D P (energy D) ∧
    recorded (experiment D P) s.φ univ = 5 ∧
    physicalInput (mesh D P) s.φ = 25 ∧
    Flow.work (mesh D P) (loads (experiment D P) (energy D)) s.φ = 20 ∧
    Calorimetry.shock (experiment D P) (energy D) s.φ = 5 ∧
    0 < area (Curved.shock D.speed) (potentialSource D P) s.φ ∧
    OnePercent D (energy D) (readings D (energy D) 466) := by
  intro D P s
  obtain ⟨_,_,_,hm,hi,hw,hh⟩ := DiffuseFront.unit_window
  refine ⟨baseline D D rfl P,?_,?_,?_,?_,?_,one_percent_exact D _ (baseline D)⟩
  · rw [mass_same]
    exact hm
  · rw [input_same]
    exact hi
  · rw [work_same]
    change Flow.work _ (loads (DiffuseFront.experiment D) (DiffuseFront.experiment D).F) _ = _
    rw [base_loads]
    exact hw
  · rw [heat_same]
    exact hh
  rw [sensor_source D P 0 1 zero_le_one]
  have h := history_passing D 0 0 1 0 1 zero_lt_one zero_lt_one 0 1 1 one_pos one_ne_zero
    (show (0:ℝ)<1 from zero_lt_one)
  dsimp only at h
  rw [history_formula D _ _ _ _ _ _ 0 zero_le_one zero_le_one,
    history_formula D _ _ _ _ _ _ 1 zero_le_one zero_le_one,sub_self,zero_mul,mul_zero,
    one_mul,aperture,sub_zero,mul_one] at h
  exact h

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.specimen_center
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.specimen_window
