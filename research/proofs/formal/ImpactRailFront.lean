import ImpactRailConduction

/-! Longitudinal front traces. Neither the transverse viscous stress
nor the conductive current in the y direction has to vanish. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

theorem insulated : dot axis ((body d a u J b i).q x) = 0 := axis_val _

theorem traction_x (j : Axis) :
    Interface.force (body d a u J b i) x axis j = -a.p * axis j := by
  rw [Interface.force,stress_tensor]
  fin_cases j <;> simp [tensor,axis,dot,Fin.sum_univ_three]

theorem viscous_x :
    Interface.viscousForce (body d a u J b i) x axis = 0 := by
  funext j
  simp only [Interface.viscousForce,gradient]
  fin_cases j <;> simp [body,axis,Fin.sum_univ_three,sym,shear]

theorem liquid :
    Interface.Gas a.g (body d a u J false i) x (a.state u (shearSpeed d false i x)) axis := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,fun j => traction_x d a u J false i x j,insulated _ _ _ _ _ _ _⟩
  · change a.p = a.P - a.g.pInf
    rw [Fluid.P,add_sub_cancel_right]
  · change a.ρ * internal a = a.P / (a.g.γ-1) + a.g.pInf + a.ρ * a.g.q
    rw [internal,mul_add,mul_div_cancel₀ _ a.density.ne']
  rw [stored_energy]
  simp [modulus]

theorem solid (hJ : 0 < J) (hy : x 2 < 2) :
    Interface.SolidState (body d a u J true i) x axis
      (thermalEOS a.g (factor_pos i x hy)) (entropy a (factor i x)) := by
  refine ⟨rfl,a.density,?_,regular_temperature d a u J true i x hy,
    (energy a (factor_pos i x hy)).symm,caloric_derivative a (factor_pos i x hy),
    pressure_derivative a (factor_pos i x hy),insulated _ _ _ _ _ _ _,viscous_x _ _ _ _ _ _ _⟩
  change 0 < jac (tilt J (angle d x))
  rwa [tilt_jac]

theorem reference (l : Axis) :
    Interface.reference (body d a u J b i) x axis l = a.ρ * J * axis l := by
  fin_cases l <;> simp [Interface.reference,body,axis,tilt,Fin.sum_univ_three]

theorem carrier (D : ℝ) :
    Interface.rate (body d a u J b i) x axis D = a.ρ * (u-D) := by
  rw [Interface.rate]
  simp only [body,axial_normal]

variable {δ : ℝ}

theorem liquid_front (hδ : 0 < δ) :
    Interface.Law (body d a u 1 false i)
      (body d (a.post δ hδ.le) (u-a.v δ) (a.r δ)⁻¹ false i) x axis (u-a.s δ)
        (a.work δ) (a.heat δ) 0 0 0 := by
  have t := a.left_front hδ u (shearSpeed d false i x)
  rw [←t.reversible,←t.irreversible]
  exact .front (liquid d a u 1 i x) (liquid d (a.post δ hδ.le) (u-a.v δ) (a.r δ)⁻¹ i x) t.law

theorem pre_flux :
    Interface.rate (body d a u 1 b i) x axis (u-a.s δ) = a.Z δ := by
  rw [carrier,sub_sub_cancel,a.rho_s]

theorem post_flux (hδ : 0 ≤ δ) :
    Interface.rate (body d (a.post δ hδ) (u-a.v δ) (a.r δ)⁻¹ b i) x axis (u-a.s δ) =
      a.Z δ := by
  rw [carrier,sub_sub_sub_cancel_left]
  change a.ρ * a.r δ * (a.s δ - a.v δ) = _
  rw [mul_assoc,a.mass hδ,a.rho_s]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.insulated
#print axioms Kasumi.Impact.Atlas.Rail.traction_x
#print axioms Kasumi.Impact.Atlas.Rail.viscous_x
#print axioms Kasumi.Impact.Atlas.Rail.liquid
#print axioms Kasumi.Impact.Atlas.Rail.solid
#print axioms Kasumi.Impact.Atlas.Rail.reference
#print axioms Kasumi.Impact.Atlas.Rail.carrier
#print axioms Kasumi.Impact.Atlas.Rail.liquid_front
#print axioms Kasumi.Impact.Atlas.Rail.pre_flux
#print axioms Kasumi.Impact.Atlas.Rail.post_flux
