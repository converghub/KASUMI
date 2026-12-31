import ImpactDiffuseFrontShearBody

/-!
The tangential velocity and the shear strain are continuous on the moving shock. Their normal
derivatives need not agree. All jump identities use the actual one-sided fields evaluated on
the plane.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

theorem imprint (hx : OnPlane D x) :
    tilt D P true x = tilt D P false x ∧ velocityZ D P true x = velocityZ D P false x := by
  obtain ⟨hf,hg⟩ := trace_values D P false x hx
  obtain ⟨ht,hu⟩ := trace_values D P true x hx
  exact ⟨ht.trans hf.symm,hu.trans hg.symm⟩

theorem hadamard (hx : OnPlane D x) (i a : Axis) :
    let l := body D P false
    let r := body D P true
    Interface.rate l x ν D.speed * Interface.increment l r x i a =
      (r.v x i - l.v x i) * Interface.reference l x ν a := by
  dsimp only
  rw [flow_rate,reference]
  obtain ⟨ht,hv⟩ := imprint D P x hx
  fin_cases i <;> fin_cases a <;>
    simp +decide [Interface.increment,body,motion,velocity,stretchX,ν,fiber,axial,ht,hv]
  ring

theorem impulse (hx : OnPlane D x) (i : Axis) :
    let l := body D P false
    let r := body D P true
    dot (r.P (r.F x) i - l.P (l.F x) i) (Interface.reference l x ν) -
      (r.p x - l.p x) * ν i = Interface.rate l x ν D.speed * (r.v x i - l.v x i) := by
  dsimp only
  rw [flow_rate,reference]
  obtain ⟨ht,hv⟩ := imprint D P x hx
  fin_cases i <;> simp +decide [body,DiffuseFront.body,motion,velocity,stretchX,ν,fiber,
    axial,ht,hv,dot,elasticLaw,Fin.sum_univ_three]
  have he := D.traction
  rw [inv_pow,div_inv_eq_mul] at he
  linarith only [he]

theorem hugoniot (hx : OnPlane D x) :
    let l := body D P false
    let r := body D P true
    r.e x - l.e x + (r.W (r.F x) - l.W (l.F x)) =
      (Interface.work l r l x + Interface.work l r r x)/2 := by
  dsimp only
  have he : (body D P true).e x - (body D P false).e x =
      D.A*(D.r-1) + D.gain := thermal_jump D x
  rw [he,stored_energy,stored_energy,Interface.work,Interface.work,volume_eq,volume_eq,
    D.hugoniot,(imprint D P x hx).1]
  simp +decide [Interface.increment,body,DiffuseFront.body,stretchX,contract,elasticLaw,
    axial,fiber,(imprint D P x hx).1,Fin.sum_univ_three]
  ring

theorem shock (hx : OnPlane D x) :
    Interface.SolidFront (body D P false) (body D P true) x ν D.speed (caloric D)
      (ent D false (x 2)) (ent D true (x 2)) :=
  ⟨field D P false x,field D P true x,(elasticLaw D).potential,rfl,rfl,
    (reference_mass D P true x).trans (reference_mass D P false x).symm,
    (reference D P true x).trans (reference D P false x).symm,
    (flow_rate D P false x).trans_ne D.m_pos.ne',
    (flow_rate D P true x).trans (flow_rate D P false x).symm,
    hadamard D P x hx,impulse D P x hx,hugoniot D P x hx,
    by rw [flow_rate]; exact (mul_pos D.m_pos (sub_pos.mpr (warming D _))).le⟩

theorem compatible (hx : OnPlane D x) :
    Flow.Compatible (Curved.shock D.speed) x (body D P false) (body D P true) := by
  intro _ _ k i
  have hs : Flow.space (Curved.shock D.speed) x = ν := by
    funext l
    simpa using (Curved.shock_frame D.speed x).spatial l
  have ht : Flow.speed (Curved.shock D.speed) x = D.speed := by
    simpa using (Curved.shock_frame D.speed x).temporal
  rw [hs,ht,Interface.column_reference]
  change Interface.normal _ x ν D.speed *
    Interface.increment (body D P false) (body D P true) x i k = _
  rw [Interface.normal_mass,hadamard D P x hx,mul_comm]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.imprint
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.hadamard
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.impulse
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.hugoniot
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shock
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.compatible
