import reaction_layer
import free_map

/-! Material maps of the parallel solid and fluid solutions. A reference
coordinate is a prestrain label. The two fluids occupy the same upper
half-space and slide at the solid boundary. Each map transports sets
within its own phase. -/
noncomputable section
namespace Kasumi.Reaction.Layer
open Coupled hiding elastic
open FreeBoundary FreeBoundary.Drift Set

def shear (f : ℝ → ℝ) (x : Vec) : Vec := x - cross f x

theorem coordinates (f : ℝ → ℝ) (x : Vec) :
    shear f x = ![x 0 - f (x 1), x 1, x 2] := by
  funext i
  fin_cases i <;> simp [shear,cross,Pi.single_apply]

theorem shear_inverse (f : ℝ → ℝ) (x : Vec) :
    shear f (x + cross f x) = x ∧ shear f x + cross f (shear f x) = x := by
  have h (b : ℝ) : cross f (x + b • cross f x) = cross f x := by
    simp [cross,Pi.single_apply]
  have hp : cross f (x + cross f x) = cross f x := by simpa using h 1
  have hn : cross f (x - cross f x) = cross f x := by simpa [sub_eq_add_neg] using h (-1)
  simp [shear,hp,hn]

def placement {f : ℝ → ℝ} (hf : Continuous f) : Vec ≃ₜ Vec :=
  let e : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) 0
  have h : Continuous (cross f) := e.continuous.comp (hf.comp (continuous_apply 1))
  { toFun := shear f
    invFun := fun x => x + cross f x
    left_inv := fun x => (shear_inverse f x).2
    right_inv := fun x => (shear_inverse f x).1
    continuous_toFun := continuous_id.sub h
    continuous_invFun := continuous_id.add h }

theorem transported {f : ℝ → ℝ} (hf : Continuous f) (S : Set Vec) :
    frontier (shear f '' S) = shear f '' frontier S :=
  ((placement hf).image_frontier S).symm

/-- Every horizontal slice is preserved as a set, including either
half-space and their common boundary. -/
theorem horizontal (f : ℝ → ℝ) (Y : Set ℝ) :
    shear f '' {x : Vec | x 1 ∈ Y} = {x : Vec | x 1 ∈ Y} := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa [coordinates] using hu
  · intro hx
    exact ⟨x + cross f x,by simpa [cross,Pi.single_apply] using hx,(shear_inverse f x).1⟩

theorem deformation {f : ℝ → ℝ} {x : Vec} {d : ℝ} (hf : HasDerivAt f d (x 1)) :
    spatial (shear f) x = simpleShear (-d) := by
  let e : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) 0
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub
    (e.hasFDerivAt.comp x (hf.comp_hasFDerivAt x (hasFDerivAt_apply 1 x)))
  funext i j
  unfold spatial
  rw [show shear f = fun y => id y - (e ∘ f ∘ (fun z : Vec => z 1)) y from rfl,h.fderiv]
  change (Pi.single j (1 : ℝ) : Vec) i -
    (Pi.single (0 : Axis) (d • (Pi.single j (1 : ℝ) : Vec) 1) : Vec) i = _
  fin_cases i <;> fin_cases j <;> simp [simpleShear,Pi.single_apply]

theorem unit_jacobian {f : ℝ → ℝ} {x : Vec} (hf : DifferentiableAt ℝ f (x 1)) :
    jac (spatial (shear f) x) = 1 := by
  rw [deformation hf.hasDerivAt]
  simp [jac,simpleShear,Matrix.det_fin_three]

theorem solid_map (t : ℝ) (x : Vec) :
    spatial (shear (vs t)) x = simpleShear (strain t (x 1)) ∧
    jac (spatial (shear (vs t)) x) = 1 :=
  ⟨deformation (solid_space t _),unit_jacobian (solid_space t _).differentiableAt⟩

theorem fluid_maps (t : ℝ) (x : Vec) :
    spatial (shear (v1 t)) x = simpleShear (-gradient t (x 1)) ∧
    spatial (shear (v2 t)) x = simpleShear (-gradient t (x 1)) ∧
    jac (spatial (shear (v1 t)) x) = 1 ∧ jac (spatial (shear (v2 t)) x) = 1 :=
  ⟨deformation (first_space t _),deformation (second_space t _),
    unit_jacobian (first_space t _).differentiableAt,
    unit_jacobian (second_space t _).differentiableAt⟩

def Follows (u : ℝ → ℝ → ℝ) (t : ℝ) (x : Vec) : Prop :=
  HasDerivAt (fun s => shear (u s) x) (cross (u t) x) t ∧
    HasDerivAt (fun s => cross (u s) x) (-cross (u t) x) t

theorem material_rates {u : ℝ → ℝ → ℝ} {t : ℝ} {x : Vec}
    (h : HasDerivAt (fun s => u s (x 1)) (-u t (x 1)) t) : Follows u t x := by
  let e : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) 0
  have hd := e.hasFDerivAt.comp_hasDerivAt t h
  rw [map_neg] at hd
  exact ⟨by simpa only [neg_neg] using hd.const_sub x,hd⟩

theorem particle_rates (t : ℝ) (x : Vec) : Follows vs t x ∧ Follows v1 t x ∧ Follows v2 t x :=
  ⟨material_rates (solid_rate t _),material_rates (first_rate t _),material_rates (second_rate t _)⟩

end Kasumi.Reaction.Layer
end
#print axioms Kasumi.Reaction.Layer.coordinates
#print axioms Kasumi.Reaction.Layer.shear_inverse
#print axioms Kasumi.Reaction.Layer.transported
#print axioms Kasumi.Reaction.Layer.horizontal
#print axioms Kasumi.Reaction.Layer.deformation
#print axioms Kasumi.Reaction.Layer.unit_jacobian
#print axioms Kasumi.Reaction.Layer.solid_map
#print axioms Kasumi.Reaction.Layer.fluid_maps
#print axioms Kasumi.Reaction.Layer.material_rates
#print axioms Kasumi.Reaction.Layer.particle_rates
