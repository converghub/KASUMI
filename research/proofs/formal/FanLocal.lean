import FanDirectional
import FanRates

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

theorem equations (l : Local w t x) :
    At (g L hL) (slot (frame (planar D)) t) (value D B z w t x)
      (link t (value D B z w t x)) Buried.mix (jets D B z w t x) := by
  refine ⟨drag_law ..,Buried.exchange_law,net_mass D B z w t x,?_,?_⟩
  · intro i k
    rw [net_mom,value,force_law]
    fin_cases k <;> simp
    have e := l.resistance
    unfold dragK at e
    linear_combination j i*s i*e
  intro i
  rw [net_total,value,force_law,heat_share,conduction]
  simp [dot,state,Fin.sum_univ_three]
  have e := l.resistance
  have h := l.work
  unfold dragK at e h
  linear_combination j i/2*h+j i*(B+s i*w.a t x)*s i*e

theorem solves (l : Local w t x) :
    Solves (g L hL) (frame (planar D)) (patch D B z w) t x :=
  ⟨equations D B z w t x L hL l,time_flux D B z w t x L hL l,
   along_flux D B z w t x L hL l,same D B z w t x,cross_flux D B z w t x L hL⟩

theorem reversible_density :
    work (g L hL) (frame (planar D)) (patch D B z w) t x =
      ((∑ i,L i)-4*pressure w t)*(w.base.ux t x+thin t) := by
  simp only [work,EulerRay.compression,patch,divergence,FrontHeat.p]
  simp [g,value,state,Fin.sum_univ_three,j]
  ring

theorem storage_density :
    store (g L hL) (patch D B z w) t x = 4*pressure w t+∑ i,L i := by
  simp [store,totalU,patch,g,value,state,FrontHeat.U,j,Fin.sum_univ_three]
  ring

theorem curl (l : Local w t x) (i : I) :
    ShearLift.curl (patch D B z w) t x i =
      ![0,-(w.base.vx t x*thin t),s i*w.ax t x] := by
  let Z : I → ℝ := fun _ => 0
  have ho : ∀ i, 0 ≤ Z i := fun _ => le_rfl
  have e := solves D B z w t x Z ho l
  unfold ShearLift.curl
  rw [((e.dy 0 i).vel_eq 2).deriv,((e.dy 1 i).vel_eq 1).deriv,
    ((e.dy 1 i).vel_eq 0).deriv,((e.dx i).vel_eq 2).deriv,
    ((e.dx i).vel_eq 1).deriv,((e.dy 0 i).vel_eq 0).deriv]
  simp [patch,jets,fluxJet,crossRate,alongRate]

end Kasumi.Fan
#print axioms Kasumi.Fan.equations
#print axioms Kasumi.Fan.solves
#print axioms Kasumi.Fan.reversible_density
#print axioms Kasumi.Fan.storage_density
#print axioms Kasumi.Fan.curl
