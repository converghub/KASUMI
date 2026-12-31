import ImpactRailSolid
import ImpactCurvedContact

/-! A stationary sliding surface at constant transverse position.
The same surface condition covers both frictionless and dissipative
motion. All parameters are taken from the actual traces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side)

def transverse : Vec := ![0,1,0]
def traction (a p : ℝ) : Vec := ![0,-p,a]
def seam (L R : Body) (x : X) (β γ : ℝ) : Contact.Face :=
  ⟨transverse,0,Seam.state L x,Seam.state R x,γ,0,β,0⟩

theorem unit : dot transverse transverse = 1 := by simp [dot,transverse,Fin.sum_univ_three]

theorem component (v : Vec) : dot transverse v = v 1 := by
  simp [dot,transverse,Fin.sum_univ_three]

theorem contact {L R : Body} {x : X} {β γ p a : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hl : 0 < L.ρ x) (hr : 0 < R.ρ x)
    (vl : L.v x 1 = 0) (vr : R.v x 1 = 0)
    (fl : Interface.force L x transverse = traction a p)
    (fr : Interface.force R x transverse = traction a p)
    (sx : β * (R.v x 0 - L.v x 0) = 0) (sz : β * (R.v x 2 - L.v x 2) = a)
    (hq : R.q x 1 - L.q x 1 = a * (R.v x 2 - L.v x 2)) :
    Contact.Law (seam L R x β γ) := by
  have nl : Contact.traction transverse (Seam.state L x) = traction a p := fl
  have nr : Contact.traction transverse (Seam.state R x) = traction a p := fr
  have wn : dot transverse 0 = 0 := component 0
  have ml : Contact.mass transverse 0 (Seam.state L x) = 0 := by
    simp [Contact.mass,component,Seam.state,vl]
  have mr : Contact.mass transverse 0 (Seam.state R x) = 0 := by
    simp [Contact.mass,component,Seam.state,vr]
  refine ⟨unit,hl,hr,hγ,hβ,?_,?_,fun j => ?_,fun j => ?_,?_⟩
  · exact (component _).trans (vl.trans wn.symm)
  · exact (component _).trans (vr.trans wn.symm)
  · simp [seam,Contact.momentum,ml,mr,nl,nr]
  · simp only [seam,nl]
    fin_cases j <;> simp [dot,traction,Fin.sum_univ_three,transverse,Seam.state,vl,vr,sx,sz]
  simp only [Contact.storage,Contact.rim,Contact.stretch,seam,Contact.energy,ml,mr,nl,nr,
    component]
  simp [traction,dot,Fin.sum_univ_three,transverse,Seam.state,vl,vr]
  linarith only [hq]

theorem seam_law {L R : Body} {x : X} {β γ : ℝ} (h : Contact.Law (seam L R x β γ)) :
    Interface.Law L R x transverse 0 0 0 (R.q x 1 - L.q x 1) 0 0 := by
  have hz : dot transverse 0 = 0 := component 0
  have t := Interface.Law.surface (l := L) (r := R) (x := x) (ν := transverse)
    (D := 0) rfl rfl rfl hz.symm h
  have he : Interface.capillary transverse γ 0 = 0 := by ext; simp [Interface.capillary]
  rw [←(Contact.balance h).1] at t
  simpa only [Contact.source,seam,component,he,Interface.surfacePower,mul_zero,neg_zero,
    zero_mul,Seam.state] using t

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.unit
#print axioms Kasumi.Impact.Atlas.Rail.component
#print axioms Kasumi.Impact.Atlas.Rail.contact
#print axioms Kasumi.Impact.Atlas.Rail.seam_law
