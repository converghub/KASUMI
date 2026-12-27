import BuriedDirectional

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)
variable (D : ℝ) (b : ℝ → ℝ) (y : ℝ)

variable (w : Field) (t x : ℝ)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem divergence (i : I) :
    ∑ z, dot (slot (frame (planar D)) t z).ν (jets D b y w t x z i).dv = w.ux t x := by
  simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u,kinetic]

theorem net_mass (i : I) : ∑ z, (jets D b y w t x z i).dm = 0 := by
  simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u,kinetic]
  ring

theorem net_mom (i : I) (k : V) :
    ∑ z, (jets D b y w t x z i).dp k = ![0,j i*w.ρ t*s i*w.da t,0] k := by
  fin_cases k <;>
    simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
      value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
      ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u,kinetic] <;> ring

set_option maxHeartbeats 550000 in
theorem net_total (i : I) : ∑ z, (jets D b y w t x z i).dE =
    2*j i*w.p*w.ux t x+j i*w.ρ t*(b y+w.v t x+s i*w.a t)*s i*w.da t := by
  simp [Fintype.sum_option,Fin.sum_univ_two,Fin.sum_univ_three,jets,slot,fluxJet,
    value,state,dot,timeRate,alongRate,crossRate,time,frame,ShearLift.axis,ShearLift.yAxis,
    ShearLift.vec,planar,SlipLink.n,normal,mass,NormalTrace.j,NormalTrace.u,kinetic]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.divergence
#print axioms Kasumi.Buried.net_mass
#print axioms Kasumi.Buried.net_mom
#print axioms Kasumi.Buried.net_total
