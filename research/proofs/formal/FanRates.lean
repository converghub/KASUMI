import FanField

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

theorem divergence (i : I) :
    ∑ d, dot (slot (frame (planar D)) t d).ν (jets D B z w t x d i).dv =
      w.base.ux t x+thin t := by
  simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u]

theorem net_mass (i : I) : ∑ d, (jets D B z w t x d i).dm = 0 := by
  simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u]
  ring

theorem net_mom (i : I) (k : V) :
    ∑ d, (jets D B z w t x d i).dp k = ![0,j i*density w t*s i*w.da t x,0] k := by
  fin_cases k <;>
    simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u] <;> ring

set_option maxHeartbeats 750000 in
theorem net_total (i : I) :
    ∑ d, (jets D B z w t x d i).dE =
    j i*pressure w t*(2*w.base.ux t x+thin t)+
      j i*density w t*(B+s i*w.a t x)*s i*w.da t x := by
  simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.divergence
#print axioms Kasumi.Fan.net_mass
#print axioms Kasumi.Fan.net_mom
#print axioms Kasumi.Fan.net_total
