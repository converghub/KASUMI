import ImpactRimEntropyProduction

/-! The lower fluids produce no bulk entropy. Every point of a
conducting layer produces strictly positive bulk entropy. The tie
at height zero is assigned to the gas, as in the physical mesh. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X)

theorem air_volume : volumeEntropy i (air r j f) x = 0 := by
  simp [volumeEntropy,thermalSupply,air,Film.mirror,PhaseDrag.heat,PhaseDrag.lap,
    viscosity,diss,Crossing.branch]

theorem liquid_volume : volumeEntropy i (liquid r f c j) x = 0 := by
  simp [volumeEntropy,thermalSupply,liquid,Offset.region,Film.mirror,PhaseDrag.heat,
    PhaseDrag.lap,viscosity,diss,Offset.branch,Crossing.branch]

theorem entropy_density (hy : x 2 < 2) :
    Every (fun m => density (entropyCurrent r c i) m x = volumeEntropy i m x) (mesh r f c) := by
  refine extend r f c (P := fun m => density (entropyCurrent r c i) m x = volumeEntropy i m x)
    (Rail.regions r f (fun l => ?_) (fun b l => ?_)) (fun l => ?_)
  · rw [density,(air_current f r c i l).2,cold_divergence,air_volume]
  · rw [density,layer_flux]
    exact layer_divergence _ _ _ _ _ _ _ hy
  dsimp only
  rw [density,(liquid_current f r c i l).2,cold_divergence,liquid_volume]

theorem stack_volume (hx : x ∈ domain r c) :
    (x 2 ≤ 0 → volumeEntropy i (select (stack r f c j) x) x = 0) ∧
    (0 < x 2 → 0 < volumeEntropy i (select (stack r f c j) x) x) := by
  simp only [stack,lower,top,select,Rail.plane_level,sub_nonpos]
  constructor
  · intro hy
    rw [if_pos hy]
    split
    · exact liquid_volume _ _ _ _ _ _
    exact air_volume _ _ _ _ _
  intro hy
  rw [if_neg (not_le.mpr hy)]
  split <;> exact layer_entropy_pos _ _ _ _ _ _ _ hx.1 hy

theorem entropy_bulk (hx : x ∈ domain r c) :
    0 ≤ bulk (mesh r f c) (volumeEntropy i) x ∧
    (0 < bulk (mesh r f c) (volumeEntropy i) x ↔ 0 < x 2) := by
  have h : (x 2 ≤ 0 → bulk (mesh r f c) (volumeEntropy i) x = 0) ∧
      (0 < x 2 → 0 < bulk (mesh r f c) (volumeEntropy i) x) := by
    simp only [bulk,mesh,select]
    split <;> exact stack_volume _ _ _ _ _ _ hx
  rcases le_or_gt (x 2) 0 with hy|hy
  · simp [h.1 hy,not_lt.mpr hy]
  exact ⟨(h.2 hy).le,iff_of_true (h.2 hy) hy⟩

theorem entropy_volume_nonneg {φ : Scalar} (hs : Function.support φ ⊆ domain r c) (hn : 0 ≤ φ) :
    0 ≤ Flow.component (mesh r f c) (volumeEntropy i) φ :=
  Flow.component_nonneg hs hn (Eventually.of_forall fun z hz => (entropy_bulk r f c i z hz).1)

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.air_volume
#print axioms Kasumi.Impact.Atlas.Rim.liquid_volume
#print axioms Kasumi.Impact.Atlas.Rim.entropy_density
#print axioms Kasumi.Impact.Atlas.Rim.stack_volume
#print axioms Kasumi.Impact.Atlas.Rim.entropy_bulk
#print axioms Kasumi.Impact.Atlas.Rim.entropy_volume_nonneg
