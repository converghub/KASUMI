import ImpactDiffuseFrontShearReplay

/-!
Thermodynamic localization. There are only finitely many other volumes on a realized path.
Removing those entire slices leaves an open region containing the whole target population. Its
restriction therefore changes no equation in the signed-measure criterion.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry Observation

variable {w : Medium} (D : Regime) (T : Campaign w)

def excludedVolumes :=
  ((trials T).map (fun R => R.regime.r⁻¹)).toFinset.erase D.r⁻¹

def zone : Set Plane := {p | p 0 ∉ excludedVolumes D T}

theorem zone_open : IsOpen (zone D T) := by
  have h : Continuous (fun p : Plane => p 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
  exact (excludedVolumes D T).finite_toSet.isClosed.isOpen_compl.preimage h

theorem zone_member (p : Plane) (hp : p 0 = D.r⁻¹) : p ∈ zone D T := by
  simp [zone,excludedVolumes,hp]

theorem zone_away (p : Plane) (R : Trial w) (hr : R ∈ trials T)
    (hm : D.mach ≠ R.regime.mach) (hp : p 0 = R.regime.r⁻¹) : p ∉ zone D T := by
  intro h
  apply h
  rw [hp,excludedVolumes,Finset.mem_erase,List.mem_toFinset]
  exact ⟨Ne.symm (mt (same_slice D R.regime).mp hm),List.mem_map.mpr ⟨R,hr,rfl⟩⟩

theorem zone_replay (hw : D.toMedium = w) {G : Plane → ℝ} (hg : Common D.toMedium G)
    (hp : ∀ p ∉ zone D T, G =ᶠ[𝓝 p] energy D) :
    result T G = result T (energy D) ↔
      logbook (focus D T) G = logbook (focus D T) (energy D) := by
  rw [nominal_eq D hw] at hp ⊢
  rw [hw] at hg
  apply replay D T G hw hg
  intro R hr hm
  exact (profile_iff _).mpr (fun p he => hp p (zone_away D T p R hr hm he))

variable (Q : Protocol (DiffuseFront.experiment D)) (s : Gauge (DiffuseFront.experiment D))

theorem zone_restrict (c : Column Q → ℝ) :
    (halfPopulation (panel Q s) c).restrict (zone D T) = halfPopulation (panel Q s) c := by
  have h (i) : (panel Q s i).restrict (zone D T) = panel Q s i := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [profile_support D (selectGauge Q s i.1 i.2).φ] with p hp
    exact zone_member D T p hp
  rw [←restriction,show (fun i => (panel Q s i).restrict (zone D T)) = panel Q s from funext h]

theorem accessible_iff : accessible Q s (zone D T) ↔ solvable Q s := by
  unfold accessible solvable Recovered Observation.Balanced
  apply exists_congr
  intro c
  rw [←Measure.restrict_restrict (hidden_open positive_open).measurableSet,
    ←Measure.restrict_restrict (hidden_open positive_open).measurableSet,
    zone_restrict D T Q s,zone_restrict D T Q s]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.zone_open
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.zone_member
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.zone_away
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.zone_replay
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.zone_restrict
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.accessible_iff
