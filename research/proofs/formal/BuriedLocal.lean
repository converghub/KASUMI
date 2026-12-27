import BuriedBalances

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

theorem equations (l : Local w t x) :
    At (g L hL) (slot (frame (planar D)) t) (value D b y w t x)
      (link (value D b y w t x)) mix (jets D b y w t x) := by
  refine ⟨drag_law _,exchange_law,net_mass D b y w t x,?_,?_⟩
  · intro i k
    rw [net_mom,value,resistance]
    fin_cases k <;> simp
    linear_combination j i*s i*l.force
  intro i
  rw [net_total,value,resistance,heat_share,conduction]
  simp [dot,state,Fin.sum_univ_three]
  linear_combination j i/2*l.work+j i*(b y+w.v t x+s i*w.a t)*s i*l.force

theorem solves (hb : DifferentiableAt ℝ b y) (l : Local w t x) :
    Solves (g L hL) (frame (planar D)) (patch D b y w) t x :=
  ⟨equations D b y w t x L hL l,time_flux D b y w t x L hL l,
   along_flux D b y w t x L hL l,same D b y w t x,cross_flux D b y w t x L hL hb⟩

theorem reversible_density :
    work (g L hL) (frame (planar D)) (patch D b y w) t x =
      (∑ i, (L i - j i*w.p))*w.ux t x := by
  simp only [work,EulerRay.compression,patch,divergence,FrontHeat.p]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [g,value,state]
  ring

theorem storage_density :
    store (g L hL) (patch D b y w) t x = 4*w.p+∑ i,L i := by
  simp [store,totalU,patch,g,value,state,FrontHeat.U,j,Fin.sum_univ_three]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.equations
#print axioms Kasumi.Buried.solves
#print axioms Kasumi.Buried.reversible_density
#print axioms Kasumi.Buried.storage_density
