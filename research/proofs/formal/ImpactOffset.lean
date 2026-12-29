import ImpactOffsetFront

/-! A static capillary contact between an offset liquid and a gas.
The common normal points from the liquid to the gas. The two tangential
profiles are independent, with zero friction and no normal heat flux. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Offset
open Coupled PhaseAffine
open Crossing (Profile Params Side up down)

variable (B : ℝ) (f g : Profile) (p : Params) (s : Side) (D : ℝ) (x : X)

def liquid := Seam.state (branch B f p s D) x

def contact (n : Vec) (σ κ : ℝ) : Contact.Face :=
  ⟨n,0,liquid B f p s D x,Curved.traceGas g p s D x,σ,κ,0,0⟩

theorem force (n : Vec) (i : Axis) :
    Contact.traction n (liquid B f p s D x) i = -(s.p-B) * n i := by
  simp [liquid,Seam.state,Contact.traction,dot,fluid_stress,ite_mul]

theorem force_dot (n w : Vec) :
    dot (Contact.traction n (liquid B f p s D x)) w = -(s.p-B) * dot n w := by
  simp only [dot,force,Finset.mul_sum,mul_assoc]

theorem tangential {n : Vec} (ht : n 0 = 0) :
    dot n (liquid B f p s D x).v = 0 := Curved.tangential f p s D x ht

theorem stationary_mass {n : Vec} (ht : n 0 = 0) :
    Contact.mass n 0 (liquid B f p s D x) = 0 := Curved.stationary_mass f p s D x ht

theorem stationary_power {n : Vec} (ht : n 0 = 0) :
    Contact.energy n 0 (liquid B f p s D x) = 0 := by
  rw [Contact.energy,stationary_mass _ _ _ _ _ _ ht,force_dot,tangential _ _ _ _ _ _ ht]
  simp [dot,liquid,Seam.state,branch,Crossing.branch]

theorem contact_law {n : Vec} (hn : dot n n = 1) (ht : n 0 = 0)
    {σ κ : ℝ} (hσ : 0 ≤ σ) (hk : -(σ * κ) = B) :
    Contact.Law (contact B f g p s D x n σ κ) := by
  have hz : dot n (0 : Vec) = 0 := by simp [dot]
  refine ⟨hn,Crossing.rho_pos f s x,Crossing.rho_pos g s x,hσ,le_rfl,
    (tangential B f p s D x ht).trans hz.symm,
    (Curved.tangential g p s D x ht).trans hz.symm,fun i => ?_,fun i => ?_,?_⟩
  · simp only [contact,Contact.momentum,stationary_mass _ _ _ _ _ _ ht,
      Curved.stationary_mass _ _ _ _ _ ht,force,Curved.force_gas,←hk]
    ring
  · simp [contact,force_dot,force,hn]
  simp [contact,Contact.storage,Contact.stretch,Contact.rim,hz,
    stationary_power _ _ _ _ _ _ ht,Curved.stationary_power _ _ _ _ _ ht]

theorem pressure_jump {n : Vec} {σ κ : ℝ}
    (h : Contact.Law (contact B f g p s D x n σ κ)) :
    -(σ * κ) = B := by
  have hn : dot n n = 1 := h.unit
  have e : ∀ i, Contact.traction n (Curved.traceGas g p s D x) i =
      Contact.traction n (liquid B f p s D x) i + σ * κ * n i := Contact.traction_jump h
  have hdot : dot (Contact.traction n (Curved.traceGas g p s D x)) n =
      dot (Contact.traction n (liquid B f p s D x)) n + σ * κ * dot n n := by
    simp only [dot,e,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [Curved.force_normal _ _ _ _ _ hn,force_dot,hn] at hdot
  linarith only [hdot]

theorem wall {n : Vec} (hn : dot n n = 1) (ht : n 0 = 0)
    {σ κ : ℝ} (hσ : 0 ≤ σ) (hk : -(σ * κ) = B) :
    Interface.Law (branch B f p s D) (Crossing.branch g p s D) x n 0 0 0 0
      (Interface.capillary n σ κ) 0 := by
  have h := Interface.Law.surface (l := branch B f p s D) (r := Crossing.branch g p s D)
    (x := x) (ν := n) (D := 0) rfl rfl rfl (by simp [contact,dot])
    (contact_law B f g p s D x hn ht hσ hk)
  simpa [contact,Contact.slip,Interface.surfacePower] using h

end Kasumi.Impact.Atlas.Offset
#print axioms Kasumi.Impact.Atlas.Offset.force
#print axioms Kasumi.Impact.Atlas.Offset.force_dot
#print axioms Kasumi.Impact.Atlas.Offset.tangential
#print axioms Kasumi.Impact.Atlas.Offset.stationary_mass
#print axioms Kasumi.Impact.Atlas.Offset.stationary_power
#print axioms Kasumi.Impact.Atlas.Offset.contact_law
#print axioms Kasumi.Impact.Atlas.Offset.pressure_jump
#print axioms Kasumi.Impact.Atlas.Offset.wall
