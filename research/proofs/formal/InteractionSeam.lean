import InteractionSurface

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


/-! At a material interface the weak transport is independent of both
    transverse velocities. Only the effective pressure must match. -/
theorem material_flux (D : ℝ) (E : I → EOS) (i : I) (m : Kind) (q u : I → State V)
    (hp : ∀ i, (q i).p = (u i).p) (ha : ∀ i, (q i).v 0 = D) (hb : ∀ i, (u i).v 0 = D) :
    stream (ray D) (E i) (q i) m = stream (ray D) (E i) (u i) m :=
  contact_transfer m (n:=ray D) ((Buried.material E D q u hp ha hb).front i).1 (hp i)

theorem seam (D B z t : ℝ) (E : I → EOS) (i : I) (m : Kind) (w u : Fan.Field)
    (hp : w.base.p=u.base.p) (ha : w.base.u t 0=0) (hb : u.base.u t 0=0) :
    stream (ray D) (E i) (value D B z w t 0 i) m = stream (ray D) (E i) (value D B z u t 0 i) m := by
  apply material_flux D E i m (value D B z w t 0) (value D B z u t 0)
  · intro k
    exact congrArg (fun p => j k * (p * thin t)) hp
  · intro k
    exact (congrArg (D + ·) ha).trans (add_zero D)
  intro k
  exact (congrArg (D + ·) hb).trans (add_zero D)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.material_flux
#print axioms Kasumi.Interaction.seam
