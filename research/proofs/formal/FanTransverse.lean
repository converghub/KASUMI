import FanSmooth

/-! Expansion along coordinate 2 accounts exactly for transverse internal-energy flux. At a side moving at speed ζ/(1+t), the relative thermal flux is independent of ζ. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)
variable (D B z : ℝ) (w : Field) (t x : ℝ)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def wall (ζ : ℝ) (Y : I → State V) :=
  ∑ i, ((Y i).v 2-ζ*thin t)*FrontHeat.U (g L hL i) (Y i)

theorem wall_cancel (u : ℝ) :
    wall t L hL z (value D B z w t x) = wall t L hL u (value D B u w t x) := by
  refine sum_congr rfl fun i _ => ?_
  simp [value,state,FrontHeat.U]
  left
  ring

theorem normal_zero (r : ℝ) :
    current (g L hL) (frame (planar D)) (physical D B z (outerLayer r)) t (r*2) = 0 := by
  simp [current,densityFlux,inside,FrontHeat.flux,NormalTrace.u,Fin.sum_univ_three,normal,
    frame,planar,ShearLift.vec,SlipLink.n,physical,patch,value,state,outerLayer,lift,
    Buried.ambient,mul_comm r 2]

theorem lateral_density (l : Smooth D B z L hL w t x) :
    sideFlow (g L hL) (frame (planar D)) (physical D B z w) t x =
      thin t * store (g L hL) (physical D B z w) t x := by
  have h₁ := transverse l.solves 0
  have h₂ := transverse l.solves 1
  have ha : differential (g L hL) (frame (planar D)) (physical D B z w)
      (some (some 0)) t x=0 := by
    apply h₁.unique
    simp only [physical,patch,across,if_true]
    exact hasDerivAt_const (0:ℝ)
      (densityFlux (g L hL) ((frame (planar D)).tangent 0) (value D B z w t x))
  have hb : differential (g L hL) (frame (planar D)) (physical D B z w)
      (some (some 1)) t x=thin t*store (g L hL) (physical D B z w) t x := by
    apply h₂.unique
    simp only [store,totalU,physical,patch,densityFlux,inside,FrontHeat.flux,NormalTrace.u,
      frame,ShearLift.yAxis,ShearLift.axis,across,value,state,mul_sum]
    apply HasDerivAt.sum
    intro i _
    norm_num [Fin.sum_univ_three,FrontHeat.U,g]
    simpa using (((((hasDerivAt_id' (0:ℝ)).const_add z).add_const (w.base.v t x)).mul_const
      (thin t)).mul_const (j i*pressure w t+L i))
  rw [sideFlow,Fin.sum_univ_two,ha,hb,zero_add]

end Kasumi.Fan
#print axioms Kasumi.Fan.wall_cancel
#print axioms Kasumi.Fan.normal_zero
#print axioms Kasumi.Fan.lateral_density
