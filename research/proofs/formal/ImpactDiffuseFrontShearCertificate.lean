import ImpactDiffuseFrontShearEntropy
import ImpactDiffuseFrontShearMotionLaw
import ImpactDiffuseFrontShearAllocation
import ImpactDiffuseFrontShearEnergyCurrent
import ImpactDiffuseFrontShearPrescription

/-!
One candidate law simultaneously governs all waves and all compressions of a fixed medium. The
certificate uses actual velocity gradients, surface jump data, calorimetric channels, weak
laws and the normal characteristic ordering.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (G : Plane → ℝ)

open Calorimetry

structure Certified : Prop where
  unsheared : DiffuseFront.Certified D G
  data : observable (experiment D P) G
  balance : Flow.CoupledLaw (mesh D P) (loads (experiment D P) G) univ
  weak : Flow.Distribution (mesh D P) (loads (experiment D P) G) univ
  rhs : ∀ i q, Flow.rhs (loads (experiment D P) G) i q = Flow.rhs (loading D) i q
  ordered : Ordered D P (alternative unsheared.accounts.1.1)
  current : Weak (readout (halves D) (fun b => vortex (body D P b))) 0
  mechanical : Weak (readout (halves D) (excess D P)) 0
  entropy : Weak (readout (halves D) (entropyFlux D P)) (area (Curved.shock D.speed) (entropyGain D))
  entropy_positive : ∀ y, 0 < entropyGain D y
  shock : ∀ x, OnPlane D x →
    Interface.SolidFront (body D P false) (body D P true) x ν D.speed
      (alternative unsheared.accounts.1.1) (ent D false (x 2)) (ent D true (x 2))
  caloric : ∀ x, OnPlane D x →
    Interface.isentropic (body D P false) (body D P true) x ν D.speed
      (alternative unsheared.accounts.1.1) (ent D false (x 2)) (ent D true (x 2)) =
        frontWork D G (x 2) ∧
    Interface.heating (body D P false) (body D P true) x ν D.speed
      (alternative unsheared.accounts.1.1) (ent D false (x 2)) (ent D true (x 2)) =
        frontHeat D G (x 2)
  accounts : ∀ s : Sensor (experiment D P),
    (∀ i, 0 ≤ Flow.heats (mesh D P) (loads (experiment D P) G) s.φ i) ∧
    (∀ i : Fin 4, Flow.heats (mesh D P) (loads (experiment D P) G) s.φ i.succ = 0) ∧
    physicalInput (mesh D P) s.φ = Flow.work (mesh D P) (loads (experiment D P) G) s.φ +
      ∑ i, Flow.heats (mesh D P) (loads (experiment D P) G) s.φ i

theorem certify (h : DiffuseFront.Certified D G) : Certified D P G := by
  have hg := h.accounts.1.1
  have hs := automatically D P G hg
  obtain ⟨hc,hd,hr⟩ := every_law D P hg
  refine ⟨h,hs,hc,hd,hr,ordering D P hg,weak_vorticity D P,excess_weak D P,
    entropy_weak D P,entropy_strict D,fun x hx => transfer D P x hg hx,
    fun x _ => physical_pair D P x hg,fun s => ?_⟩
  obtain ⟨hp,hb,_⟩ := Calorimetry.balance hs s
  exact ⟨hp,inactive D P G s.φ,hb⟩

def Common (w : Medium) (G : Plane → ℝ) :=
  ∀ E : Regime, E.toMedium = w → ∀ Q : Waves, Certified E Q G

theorem lift_universal (w : Medium) (h : Universal w G) : Common w G :=
  fun E he Q => certify E Q G (h E he)

theorem common (h : law (DiffuseFront.experiment D) G) : Common D.toMedium G :=
  lift_universal _ _ (universal D h)

theorem admissible : Common D.toMedium G ↔ law (experiment D P) G :=
  ⟨fun h => (h D rfl P).data.1,common D G⟩

theorem baseline : Common D.toMedium (energy D) :=
  lift_universal _ _ (DiffuseFront.baseline D)

theorem physical (h : Common D.toMedium G) (y : ℝ) :
    0 < frontWork D G y ∧ 0 < frontHeat D G y ∧ frontWork D G y + frontHeat D G y = D.input :=
  (h D rfl ⟨rest,rest⟩).unsheared.positive y

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.certify
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lift_universal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.common
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.admissible
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.baseline
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.physical
