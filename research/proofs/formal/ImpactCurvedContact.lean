import ImpactCurvedGraph
import ImpactCurvedState

/-! The same four gas branches supply both the moving front and the
pressure-matched material contact. Zero tension makes the value in
the curvature slot immaterial even at C¹ regularity. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (s : Side) (D : ℝ) (x : X)

def traceGas := Seam.state (Crossing.branch f p s D) x

def contact (n : Vec) (κ : ℝ) : Contact.Face :=
  ⟨n,0,traceGas f p s D x,traceGas g p s D x,0,κ,0,0⟩

theorem force_gas (n : Vec) (i : Axis) :
    Contact.traction n (traceGas f p s D x) i = -s.p * n i := by
  simp [traceGas,Seam.state,Contact.traction,dot,Crossing.fluid_stress,ite_mul]

theorem force_normal {n : Vec} (hn : dot n n = 1) :
    dot (Contact.traction n (traceGas f p s D x)) n = -s.p := by
  calc
    _ = -s.p * dot n n := by
      simp only [dot,force_gas,Finset.mul_sum,mul_assoc]
    _ = _ := by rw [hn,mul_one]

theorem tangential {n : Vec} (ht : n 0 = 0) :
    dot n (traceGas f p s D x).v = 0 := by
  simp [dot,traceGas,Seam.state,Crossing.branch,Crossing.ν,Fin.sum_univ_three,ht]

theorem stationary_mass {n : Vec} (ht : n 0 = 0) :
    Contact.mass n 0 (traceGas f p s D x) = 0 := by
  rw [Contact.mass,tangential _ _ _ _ _ ht]
  simp [dot]

theorem stationary_power {n : Vec} (ht : n 0 = 0) :
    Contact.energy n 0 (traceGas f p s D x) = 0 := by
  have h : dot (Contact.traction n (traceGas f p s D x)) (traceGas f p s D x).v =
      -s.p * dot n (traceGas f p s D x).v := by
    simp only [dot,force_gas,Finset.mul_sum,mul_assoc]
  rw [Contact.energy,stationary_mass _ _ _ _ _ ht,h,tangential _ _ _ _ _ ht]
  simp [dot,traceGas,Seam.state,Crossing.branch]

theorem contact_law {n : Vec} (hn : dot n n = 1) (ht : n 0 = 0) (κ : ℝ) :
    Contact.Law (contact f g p s D x n κ) := by
  refine ⟨hn,Crossing.rho_pos f s x,Crossing.rho_pos g s x,le_rfl,le_rfl,?_,?_,
    fun i => ?_,fun i => ?_,?_⟩
  · rw [contact,tangential _ _ _ _ _ ht]
    simp [dot]
  · rw [contact,tangential _ _ _ _ _ ht]
    simp [dot]
  · simp [contact,Contact.momentum,stationary_mass _ _ _ _ _ ht,force_gas]
  · simp [contact,force_normal _ _ _ _ _ hn,force_gas]
  simp [contact,Contact.storage,Contact.rim,stationary_power _ _ _ _ _ ht]

theorem wall_law {n : Vec} (hn : dot n n = 1) (ht : n 0 = 0) :
    Interface.Law (Crossing.branch f p s D) (Crossing.branch g p s D) x n 0 0 0 0 0 0 := by
  have h := Interface.Law.surface (l := Crossing.branch f p s D) (r := Crossing.branch g p s D)
    (x := x) (ν := n) (D := 0) rfl rfl rfl (by simp [contact,dot])
    (contact_law f g p s D x hn ht 0)
  have hz : Interface.capillary n 0 0 = 0 := by
    funext i
    simp [Interface.capillary]
  simpa [contact,Contact.slip,hz,Interface.surfacePower] using h

theorem wall_joint :
    Flow.Joint (wall H) x (Crossing.branch f p s D) (Crossing.branch g p s D) Flow.silent := by
  obtain ⟨n,a,h,ht,_⟩ := wall_frame H x
  simpa [Flow.physical,Flow.silent] using
    Flow.Joint.moving h (wall_law f g p s D x h.unit ht)

def waveRate : Flow.Rates :=
  Flow.physical 1 (Crossing.work f p D x) (Crossing.heat f p D x) 0 0 0

theorem shock_joint : Flow.Joint (shock D) x
    (Crossing.branch f p (up p) D) (Crossing.branch f p (down p) D) (waveRate f p D x) :=
  Flow.Joint.moving (shock_frame D x) (.front (Interface.toGas (Crossing.gas_branch f p _ D x) _)
    (Interface.toGas (Crossing.gas_branch f p _ D x) _) (Crossing.oriented f p D x))

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.force_gas
#print axioms Kasumi.Impact.Atlas.Curved.force_normal
#print axioms Kasumi.Impact.Atlas.Curved.tangential
#print axioms Kasumi.Impact.Atlas.Curved.stationary_mass
#print axioms Kasumi.Impact.Atlas.Curved.stationary_power
#print axioms Kasumi.Impact.Atlas.Curved.contact_law
#print axioms Kasumi.Impact.Atlas.Curved.wall_law
#print axioms Kasumi.Impact.Atlas.Curved.wall_joint
#print axioms Kasumi.Impact.Atlas.Curved.shock_joint
