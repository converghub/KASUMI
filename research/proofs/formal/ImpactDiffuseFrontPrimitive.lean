import ImpactDiffuseFrontExperiment
import ImpactDiffuseFrontElliptic

/-!
Axial primitive variables in the full three-dimensional solid. The first column of F,
velocity, and entropy are free. The two transverse reference columns are fixed at the
Cartesian basis.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Interface (Caloric)
open Rail (tilt)
open Flow (Qty)

def axial (h : Vec) : Mat := fun i j => if j = 0 then h i else if i = j then 1 else 0
def columnX (D : Regime) (j : Bool) : Vec := ![stretchX D j,0,0]

theorem axial_jac (h : Vec) : jac (axial h) = h 0 := by
  simp +decide [jac,axial,Matrix.det_fin_three]

theorem axial_trace (D : Regime) (j : Bool) : axial (columnX D j) = tilt (stretchX D j) 0 := by
  funext i k
  fin_cases i <;> fin_cases k <;> simp +decide [axial,columnX,tilt]

theorem axial_energy (D : Regime) (h : Vec) :
    (elasticLaw D).W (axial h) = D.k*(dot h h + 2)/2 := by
  simp +decide [elasticLaw,contract,axial,dot,Fin.sum_univ_three]
  ring

def loadX (u : Caloric) (h : Vec) (s : ℝ) := -deriv (fun τ => u.U τ s) (h 0)
def forceX (D : Regime) (u : Caloric) (h : Vec) (s : ℝ) : Vec :=
  fun i => D.k*h i - loadX u h s*ν i
def totalX (D : Regime) (u : Caloric) (h v : Vec) (s : ℝ) :=
  u.U (h 0) s + D.k*(dot h h+2)/2 + dot v v/2
def crossingX (h v : Vec) (S : ℝ) := (v 0-S)/(h 0)

def frozen (D : Regime) (u : Caloric) (h v : Vec) (s : ℝ) : Body where
  ρ _ := (h 0)⁻¹
  e _ := u.U (h 0) s
  p _ := loadX u h s
  θ _ := deriv (u.U (h 0)) s
  v _ := v
  F _ := axial h
  q _ := 0
  W := (elasticLaw D).W
  P := (elasticLaw D).P
  μ _ := 0
  ζ _ := 0
  solid := true

def fluxX (D : Regime) (u : Caloric) (h v : Vec) (s S : ℝ) : Qty → ℝ
  | .mass => crossingX h v S
  | .column k => ν k
  | .strain i k => crossingX h v S * axial h i k - ν k*v i
  | .impulse i => crossingX h v S * v i - forceX D u h s i
  | .energy => crossingX h v S * totalX D u h v s - dot (forceX D u h s) v
  | .caloric => crossingX h v S * u.U (h 0) s

variable (D : Regime) (u : Caloric) (h v : Vec) (s S : ℝ) (x : X)

theorem physical_reference (hp : 0 < h 0) : Interface.reference (frozen D u h v s) x ν = ν := by
  funext i
  fin_cases i <;> simp +decide [Interface.reference,frozen,axial,ν,Fin.sum_univ_three]
  exact inv_mul_cancel₀ hp.ne'

theorem physical_rate :
    Interface.rate (frozen D u h v s) x ν S = crossingX h v S := by
  simp [Interface.rate,frozen,ν,dot,Fin.sum_univ_three,crossingX,div_eq_inv_mul]

theorem physical_force (hp : 0 < h 0) :
    Interface.force (frozen D u h v s) x ν = forceX D u h s := by
  funext i
  rw [Interface.resolve_force,physical_reference D u h v s x hp]
  simp [forceX,frozen,dot,Interface.viscousForce,ν,axial,elasticLaw,Fin.sum_univ_three]

theorem physical_flux (hp : 0 < h 0) (q : Qty) :
    Interface.normal (Flow.row (frozen D u h v s) q) x ν S = fluxX D u h v s S q := by
  have hc (k : Axis) :
      Piola.normalFlux (Piola.column (frozen D u h v s) k) ν S x = ν k := by
    rw [Interface.column_reference,physical_reference D u h v s x hp]
  have hm := physical_rate D u h v s S x
  have hf := physical_force D u h v s x hp
  cases q with
  | mass => exact (Interface.normal_mass _ _ _ _).trans hm
  | column k => exact hc k
  | strain i k =>
    change Piola.normalFlux (Piola.evolution _ _ _) _ _ _ = _
    rw [Piola.evolution_normal,hc]
    change Interface.normal (mass _) _ _ _ * _ - _ = _
    rw [Interface.normal_mass,hm]
    rfl
  | impulse i =>
    rw [Flow.row,Interface.normal_momentum,hm,hf]
    rfl
  | energy =>
    rw [Flow.row,Interface.normal_total,hm,hf]
    simp only [frozen,fluxX,totalX,axial_energy,kinetic,dot,sq,Pi.zero_apply,mul_zero,
      Finset.sum_const_zero,add_zero]
  | caloric =>
    rw [Flow.row,Interface.normal_thermal,hm]
    simp [frozen,fluxX,dot]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.axial_jac
#print axioms Kasumi.Impact.Atlas.DiffuseFront.axial_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.axial_energy
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_reference
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_force
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_flux
