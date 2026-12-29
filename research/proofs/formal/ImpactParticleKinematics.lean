import ImpactParticleLayer

/-! Eulerian evaluation along the material maps. The matrix in a jet is
the derivative in reference coordinates. Its determinant relates the
actual density to the incoming reference density. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set
open Crossing (Profile)

structure ParticleJet (u : ℝ → Vec → Vec) (t : ℝ) (Y : Vec) (B : Body)
    (ρ₀ : ℝ) (F : Mat) : Prop where
  velocity : HasDerivAt (fun s => u s Y) (B.v (chartPoint t (u t Y))) t
  gradient : ∃ L : Vec →L[ℝ] Vec, HasFDerivAt (u t) L Y ∧ entries L = F
  orientation : 0 < jac F
  mass : B.ρ (chartPoint t (u t Y)) * jac F = ρ₀

structure ParticleJump (u : ℝ → Vec → Vec) (t : ℝ) (Y : Vec) (l r : Vec) : Prop where
  left : HasDerivWithinAt (fun s => u s Y) l (Iic t) t
  right : HasDerivWithinAt (fun s => u s Y) r (Ici t) t
  drop : r 0 < l 0
  corner : ¬ DifferentiableAt ℝ (fun s => u s Y) t
  crease : ¬ DifferentiableAt ℝ (u t) Y

theorem particle_gradient {u : ℝ → Vec → Vec} {t : ℝ} {Y : Vec} {B : Body}
    {ρ₀ : ℝ} {F : Mat} (h : ParticleJet u t Y B ρ₀ F) :
    entries (fderiv ℝ (u t) Y) = F := by
  obtain ⟨L,hL,he⟩ := h.gradient
  rw [hL.fderiv,he]

theorem particle_jump_of_track (p : ParticleData) (t : ℝ) (Y : Vec) {v : ℝ}
    (h : crossingLabel p t Y = 0) (ht : HasDerivAt (fun s => p.H s (Y 1)) v t) :
    ParticleJump (track p) t Y (trackVelocity p false Y v) (trackVelocity p true Y v) := by
  obtain ⟨hl,hr,hn⟩ := track_time_jump p t Y h ht
  exact ⟨hl,hr,track_velocity_drop p Y v,hn,track_material_corner p t Y h⟩

variable (r : Rig) (f : Profile) (b i : Bool) (t : ℝ) (Y : Vec)

theorem particle_kinematics (hy : Y 1 ∈ layerBand b) (h : Y 0 + r.o.speed * t ≠ 0) :
    let x := particleAt r b i t Y
    let B := (select (mesh r f) x).phase i
    ParticleJet (particle r b i) t Y B r.o.ρ (B.F x) := by
  dsimp only
  rw [particle_selected r f b i t Y hy]
  let j := layerSide r t Y
  let x := particleAt r b i t Y
  let p := layerData r b i
  have hm := layer_mass r b i j x
  refine ⟨?_,⟨trackLinear (stretchJ r j) t 0 (angle r.d x),?_,layer_gradient r b i j t x⟩,
    hm.1,hm.2⟩
  · have hv := track_derivative p t Y h (shearShift_time r b i t Y)
    exact (layer_velocity r b i j t Y) ▸ hv
  exact track_fderivative p t Y h (hasDerivAt_const _ r.o.speed) (shearShift_label r b i t Y)

theorem particle_active (hy : Y 1 ∈ layerBand b) (h : Y 0 + r.o.speed * t ≠ 0)
    (ht : 0 < t) (hc : r.d.k * t < r.d.ν) :
    let x := particleAt r b i t Y
    let m := select (mesh r f) x
    let B := m.phase i
    Flow.Interior m x ∧ ParticleJet (particle r b i) t Y B r.o.ρ (B.F x) ∧
    0 < entries (fderiv ℝ (particle r b i t) Y) 2 1 ∧
    0 < viscosity B x ∧ 0 < PhaseDrag.heat (velocities m x) (m.resistance x) i ∧
    PhaseDrag.lap (m.exchange x) (fun k => (m.phase k).θ x) i ≠ 0 ∧
    (b = true → 0 < B.W (B.F x)) := by
  have hb := layer_bounds b hy
  have hx : particleAt r b i t Y ∈ domain r.d := ⟨ht,hc,hb.2⟩
  have hd := particle_kinematics r f b i t Y hy h
  dsimp only
  refine ⟨actual r f _ hx,hd,?_⟩
  rw [particle_gradient hd,particle_selected r f b i t Y hy]
  let j := layerSide r t Y
  have hv := invariants r.d (phase r b j) (speed r j) (stretchJ r j) b i _ hx hb.1
  refine ⟨mul_pos (mul_pos r.d.shear ht) hb.1,hv.2.1,hv.1,hv.2.2.2.2,?_⟩
  rintro rfl
  exact stored_pos r.d _ _ _ i _ ht hb.1

theorem particle_shock (h : Y 0 + r.o.speed * t = 0) :
    let x := particleAt r b i t Y
    let B := fun j => (layers r b j).phase i
    ParticleJump (particle r b i) t Y ((B false).v x) ((B true).v x) ∧
    (B false).v x 0 - (B true).v x 0 = r.o.piston ∧
    ∃ L R : Vec →L[ℝ] Vec,
      HasFDerivWithinAt (particle r b i t) L {Z | Z 0 + r.o.speed * t ≤ 0} Y ∧
      HasFDerivWithinAt (particle r b i t) R {Z | 0 ≤ Z 0 + r.o.speed * t} Y ∧
      entries L = (B false).F x ∧ entries R = (B true).F x := by
  let p := layerData r b i
  let x := particleAt r b i t Y
  have hv := particle_jump_of_track p t Y h (shearShift_time r b i t Y)
  have hg := track_material_traces p t Y h (hasDerivAt_const _ r.o.speed)
    (shearShift_label r b i t Y)
  dsimp only
  rw [← layer_velocity r b i false t Y,← layer_velocity r b i true t Y]
  refine ⟨hv,?_,_,_,hg.1,hg.2,layer_gradient r b i false t x,layer_gradient r b i true t x⟩
  rw [layer_velocity,layer_velocity]
  exact sub_sub_cancel (initial r) r.o.piston

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.particle_gradient
#print axioms Kasumi.Impact.Atlas.Rail.particle_jump_of_track
#print axioms Kasumi.Impact.Atlas.Rail.particle_kinematics
#print axioms Kasumi.Impact.Atlas.Rail.particle_active
#print axioms Kasumi.Impact.Atlas.Rail.particle_shock
