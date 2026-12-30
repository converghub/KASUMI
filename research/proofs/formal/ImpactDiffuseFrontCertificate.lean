import ImpactDiffuseFrontMaterial

/-!
One certificate ties distributional conservation, nonnegative entropy production,
three-dimensional ellipticity, characteristic ordering and physical calorimetric values to the
same law and state fields.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Calorimetry
open Interface.Germ (rankEnergy)

variable (D : Regime) (G : Plane → ℝ)

def faceAt (y : Vec) : Flow.Face Unit :=
  meet (Curved.shock D.speed) (.leaf (region D false)) (.leaf (region D true)) y

theorem loads_at (y : Vec) :
    (loads (experiment D) G (faceAt D y) ()).work = frontWork D G (y 1) ∧
    (loads (experiment D) G (faceAt D y) ()).shock = frontHeat D G (y 1) := by
  have he : point (faceAt D y) 2 = y 1 := by
    simp only [point,faceAt,meet,Curved.shock_face]
    rfl
  simp only [loads,alter,experiment,loading,rates,Flow.physical,move,debit,sites,he,
    abs_of_pos D.m_pos,one_mul,indicator_of_mem (unseen D (y 1)).1,frontWork,frontHeat,and_self]

structure Certified : Prop where
  accounts : Accounting D G
  objective : Reinforced.Physical (elasticLaw D)
  characteristics : FirstShock D (alternative accounts.1.1)
  entropy : Weak (readout (halves D) (entropyFlux D)) (area (Curved.shock D.speed) (entropyGain D))
  production : ∀ y, 0 < entropyGain D y
  shock : ∀ x, Interface.SolidFront (body D false) (body D true) x ν D.speed
    (alternative accounts.1.1) (ent D false (x 2)) (ent D true (x 2))
  trace : ∀ j (x : X), Interface.Germ.Agrees (caloric D) (alternative accounts.1.1)
    (columnX D j 0) (ent D j (x 2))
  ellipticity : ∀ F s a b c, 0 < jac F → (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0 →
    0 < deriv (deriv (rankEnergy (elasticLaw D).W 1 (alternative accounts.1.1) F s a b c)) 0
  reading : ∀ x, Interface.isentropic (body D false) (body D true) x ν D.speed
      (alternative accounts.1.1) (ent D false (x 2)) (ent D true (x 2)) = frontWork D G (x 2) ∧
    Interface.heating (body D false) (body D true) x ν D.speed
      (alternative accounts.1.1) (ent D false (x 2)) (ent D true (x 2)) = frontHeat D G (x 2)
  positive : ∀ y, 0 < frontWork D G y ∧ 0 < frontHeat D G y ∧
    frontWork D G y + frontHeat D G y = D.input

theorem certificate (h : Accounting D G) : Certified D G := by
  have hg := h.1.1
  have hs : Envelope.Stable G := fun p hp => (hg.stable p hp).1
  exact ⟨h,elastic_physical D,first_shock D hg,entropy_weak D,entropy_strict D,transfer D hg,
    fun j x => material_germ D j x hg,elliptic D hs,physical_pair D hg,
    fun y => ⟨work_positive D hg y,front_positive D hg y,fixed_total D y⟩⟩

theorem base_certificate : Certified D (energy D) :=
  certificate D _ (accounting (base_observable (experiment D)))

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.loads_at
#print axioms Kasumi.Impact.Atlas.DiffuseFront.certificate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.base_certificate
