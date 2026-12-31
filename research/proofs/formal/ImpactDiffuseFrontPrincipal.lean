import ImpactDiffuseFrontPrimitive
import ImpactCrystalSystem

/-!
Plane-wave symbol. Test all eighteen Eulerian rows on the seven-dimensional compatible axial
state manifold. The thermal balance includes the pressure-work source from the velocity
gradient.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open CrystalStability (vectorLine)
open Interface (Caloric)
open Flow (Qty)

def rhsX (u : Caloric) (h : Vec) (s : ℝ) (b : Vec) : Qty → ℝ
  | .caloric => -loadX u h s * b 0
  | _ => 0

def planeKernel (D : Regime) (u : Caloric) (h v : Vec) (s S : ℝ) (a b : Vec) (c : ℝ) :=
  ∀ q, HasDerivAt (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S q)
    (rhsX u h s b q) 0

def characteristic (D : Regime) (u : Caloric) (h v : Vec) (s S : ℝ) :=
  ∃ a b c, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ planeKernel D u h v s S a b c

variable (D : Regime) (u : Caloric) (h v : Vec) (s S : ℝ) (a b : Vec) (c : ℝ)

def affineVelocity : Body :=
  { frozen D u h v s with v := fun x => vectorLine v b (level (Curved.shock S) x) }

theorem plane_gradient (i : Axis) :
    grad (affineVelocity D u h v s S b) 0 i i = (basis i.succ 1 - S*basis i.succ 0) * b i := by
  have hd : DifferentiableAt ℝ (fun x => (affineVelocity D u h v s S b).v x i) 0 :=
    (differentiableAt_const (v i)).add
      (((level_smooth (Curved.shock S)).differentiable le_rfl 0).mul_const _)
  have he := ((Curved.ray_deriv 0 i.succ 1).sub ((Curved.ray_deriv 0 i.succ 0).const_mul S))
  exact (along hd i.succ).unique ((he.mul_const (b i)).const_add (v i))

theorem plane_source (q : Qty) :
    Flow.production (affineVelocity D u h v s S b) 0 0 0 q = rhsX u h s b q := by
  cases q <;> simp only [Flow.production,rhsX,Pi.zero_apply,neg_zero]
  simp only [Coupled.reversible,trace,plane_gradient]
  simp +decide [affineVelocity,frozen,viscosity,diss,basis,Pi.single_apply,Fin.sum_univ_three]

theorem physical_kernel (hp : 0 < h 0) :
    planeKernel D u h v s S a b c ↔
    ∀ q, HasDerivAt (fun t => Interface.normal
      (Flow.row (frozen D u (vectorLine h a t) (vectorLine v b t) (s+t*c)) q) 0 ν S)
      (Flow.production (affineVelocity D u h v s S b) 0 0 0 q) 0 := by
  unfold planeKernel
  refine forall_congr' fun q => ?_
  rw [plane_source]
  have hw : 0 < vectorLine h a 0 0 := by rw [CrystalStability.vector_zero]; exact hp
  have ht := (CrystalStability.vector_derivative h a 0).continuousAt.eventually (eventually_gt_nhds hw)
  exact (show (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S q) =ᶠ[𝓝 (0:ℝ)] _
    from ht.mono fun t hh => (physical_flux D _ _ (vectorLine v b t) (s+t*c) S 0 hh q).symm).hasDerivAt_iff

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.plane_gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.plane_source
#print axioms Kasumi.Impact.Atlas.DiffuseFront.physical_kernel
