import ImpactDiffuseFrontBody

/-!
A travelling thermoelastic shock with nonzero Piola traction and strictly increasing entropy
at every transverse position.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Rail (tilt)
variable (D : Regime) (j : Bool) (x : X)

theorem hadamard (i k : Axis) :
    Interface.rate (body D false) x ν D.speed * Interface.increment (body D false) (body D true) x i k =
      ((body D true).v x i - (body D false).v x i) * Interface.reference (body D false) x ν k := by
  rw [flow_rate,reference]
  fin_cases i <;> fin_cases k <;>
    norm_num [Interface.increment,body,velocity,stretchX,ν,tilt]
  ring

theorem impulse (i : Axis) :
    let l := body D false
    let r := body D true
    dot (r.P (r.F x) i - l.P (l.F x) i) (Interface.reference l x ν) -
      (r.p x - l.p x) * ν i = Interface.rate l x ν D.speed * (r.v x i - l.v x i) := by
  dsimp only
  rw [flow_rate,reference]
  have hn (a b c : ℝ) : ![a,b,c] (2:Axis) = c := rfl
  fin_cases i <;> norm_num [body,velocity,stretchX,ν,tilt,elasticLaw,dot,Fin.sum_univ_three,hn]
  have ht := D.traction
  rw [inv_pow,div_inv_eq_mul] at ht
  linarith only [ht]

theorem thermal_jump : (body D true).e x - (body D false).e x = D.A*(D.r-1) + D.gain := by
  simp [body,stretchX,temp]
  linarith only [D.scaled]

theorem hugoniot :
    let l := body D false
    let r := body D true
    r.e x - l.e x + (r.W (r.F x) - l.W (l.F x)) =
      (Interface.work l r l x + Interface.work l r r x)/2 := by
  dsimp only
  rw [thermal_jump,Interface.work,Interface.work,specific,specific]
  simp only [body,elastic_energy,Interface.increment,Pi.sub_apply]
  have hn (a b c : ℝ) : ![a,b,c] (2:Axis) = c := rfl
  have hv (a b c : Vec) : ![a,b,c] (2:Axis) = c := rfl
  have hm (u : ℝ) (f : Fin 2 → ℝ) : Matrix.vecCons u f (2:Axis) = f 1 := rfl
  rw [D.hugoniot]
  norm_num [stretchX,contract,elasticLaw,tilt,Fin.sum_univ_three,hn,hv,hm]
  ring

theorem entropy_rise :
    0 < Interface.rate (body D false) x ν D.speed * (ent D true (x 2) - ent D false (x 2)) := by
  rw [flow_rate]
  exact mul_pos D.m_pos (sub_pos.mpr (warming D _))

theorem shock :
    Interface.SolidFront (body D false) (body D true) x ν D.speed (caloric D)
      (ent D false (x 2)) (ent D true (x 2)) :=
  ⟨state D false x,state D true x,(elasticLaw D).potential,rfl,rfl,
    (reference_mass D true x).trans (reference_mass D false x).symm,
    (reference D true x).trans (reference D false x).symm,
    (flow_rate D false x).trans_ne D.m_pos.ne',
    (flow_rate D true x).trans (flow_rate D false x).symm,
    hadamard D x,impulse D x,hugoniot D x,(entropy_rise D x).le⟩

theorem compatible : Flow.Compatible (Curved.shock D.speed) x (body D false) (body D true) := by
  intro _ _ k i
  have hs : Flow.space (Curved.shock D.speed) x = ν := by
    funext l
    simpa using (Curved.shock_frame D.speed x).spatial l
  have ht : Flow.speed (Curved.shock D.speed) x = D.speed := by simpa using (Curved.shock_frame D.speed x).temporal
  rw [hs,ht,Interface.column_reference]
  change Interface.normal _ x ν D.speed * Interface.increment (body D false) (body D true) x i k = _
  rw [Interface.normal_mass,hadamard,mul_comm]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.hadamard
#print axioms Kasumi.Impact.Atlas.DiffuseFront.impulse
#print axioms Kasumi.Impact.Atlas.DiffuseFront.thermal_jump
#print axioms Kasumi.Impact.Atlas.DiffuseFront.hugoniot
#print axioms Kasumi.Impact.Atlas.DiffuseFront.entropy_rise
#print axioms Kasumi.Impact.Atlas.DiffuseFront.shock
#print axioms Kasumi.Impact.Atlas.DiffuseFront.compatible
