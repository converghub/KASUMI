import ImpactParticleKinematics

/-! The gas has an arbitrary positive transverse sound-speed profile.
Its Eulerian passive tensor has unit determinant. The material derivative
has a compressed first column downstream, as required for mass transport. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set
open Crossing (Profile up down)

variable (r : Rig) (f : Profile) (i j : Bool) (t : ℝ) (Y : Vec)

def gasData : ParticleData where
  D := r.D
  m := (down r.p).m
  A := fun y => r.p.M * f.u y
  H := fun _ _ => 0
  compression := Crossing.compression r.p
  positive := fun y => mul_pos (zero_lt_one.trans r.p.incident) (f.pos y)
  axial_cont := continuous_const.mul f.smooth.continuous
  shear_cont := continuous_const

def gasParticle := track (gasData r f) t Y
def gasPoint := chartPoint t (gasParticle r f t Y)
def gasHomeo := trackHomeo (gasData r f) t
def gasSide := crossingSide (gasData r f) t Y

def gasTensor (x : X) : Mat :=
  fun k l => ((air r j f).phase i).F x k l * (if l = 0 then (sideState r j).m⁻¹ else 1)

theorem gas_particle_formula :
    let a := Y 0 + r.p.M * f.u (Y 1) * t
    gasParticle r f t Y = ![r.D * t + (if a ≤ 0 then a else a / (down r.p).m),Y 1,Y 2] := by
  simp [gasParticle,track,gasData,crossingLabel,squeeze]

theorem gas_particle_continuous :
    Continuous (fun w : ℝ × Vec => gasParticle r f w.1 w.2) ∧
    Continuous (fun w : ℝ × Vec => (gasHomeo r f w.1).symm w.2) :=
  ⟨track_continuous (gasData r f),retrace_continuous (gasData r f)⟩

theorem gas_particle_bijective :
    Function.Bijective (gasParticle r f t) ∧
    gasParticle r f t '' {Y : Vec | Y 1 < 0} = {x : Vec | x 1 < 0} ∧
    ∀ x : Vec, x 1 < 0 → ∃! Z : Vec, Z 1 < 0 ∧ gasParticle r f t Z = x :=
  ⟨track_bijective (gasData r f) t,track_image (gasData r f) t (Iio 0),
    track_unique (gasData r f) t (Iio 0)⟩

theorem gas_particle_crossing :
    level (Curved.shock r.D) (gasPoint r f t Y) = 0 ↔
      t = -(Y 0) / (r.p.M * f.u (Y 1)) := crossing_time (gasData r f) t Y

theorem gas_particle_selected (hy : Y 1 ≤ 0) :
    select (mesh r f) (gasPoint r f t Y) = air r (gasSide r f t Y) f := by
  have he : level (Curved.shock r.D) (gasPoint r f t Y) ≤ 0 ↔
      crossingLabel (gasData r f) t Y ≤ 0 := track_side (gasData r f) t Y
  have hx : gasPoint r f t Y 2 ≤ 0 := hy
  simp only [mesh,select,he,gasSide,crossingSide,stack,plane_level,sub_nonpos,if_pos hx]
  split <;> rfl

theorem gas_scale : branchScale (gasData r f) j = (sideState r j).m⁻¹ := by
  cases j
  · exact (inv_one (G := ℝ)).symm
  rfl

theorem gas_coefficient :
    branchScale (gasData r f) j * r.p.M = (sideState r j).a := by
  cases j
  · exact one_mul _
  change (down r.p).m⁻¹ * r.p.M = (down r.p).a
  rw [inv_mul_eq_div,div_eq_iff (down r.p).density.ne',mul_comm,Crossing.mass_coeff]

theorem gas_particle_velocity :
    trackVelocity (gasData r f) j Y 0 = ((air r j f).phase i).v (gasPoint r f t Y) := by
  have hv : r.D + branchScale (gasData r f) j * (r.p.M * f.u (Y 1)) =
      (sideState r j).a * f.u (Y 1) + r.D := by
    rw [←mul_assoc,gas_coefficient,add_comm]
  change axial (r.D + branchScale (gasData r f) j * (r.p.M * f.u (Y 1))) 0 =
    fun k => ((sideState r j).a * f.u (Y 1) + r.D) * Crossing.ν k
  rw [hv]
  funext k
  fin_cases k <;> simp [axial,Crossing.ν]

theorem gas_particle_gradient (x : X) :
    entries (trackLinear (branchScale (gasData r f) j) (x 0) (r.p.M * deriv f.u (x 2)) 0) =
      gasTensor r f i j x := by
  have he : branchScale (gasData r f) j * (x 0 * (r.p.M * deriv f.u (x 2))) =
      x 0 * ((sideState r j).a * deriv f.u (x 2)) := by
    rw [mul_left_comm,←mul_assoc _ r.p.M,gas_coefficient]
  rw [track_entries]
  funext k l
  fin_cases k <;> fin_cases l <;>
    simp +decide [trackTensor,he,gas_scale,gasTensor,air,Film.mirror,Crossing.branch,
      shearMap,shearGrad,eye,Crossing.slope]
  rw [gas_scale] at he
  exact he

theorem gas_particle_jac (x : X) :
    jac (gasTensor r f i j x) = (sideState r j).m⁻¹ := by
  rw [← gas_particle_gradient,track_entries,track_jac,gas_scale]

theorem gas_passive (x : X) :
    gasTensor r f i false x = ((air r false f).phase i).F x ∧
    gasTensor r f i true x ≠ ((air r true f).phase i).F x := by
  constructor
  · funext k l
    simp [gasTensor,sideState,up]
  intro e
  have h := gas_particle_jac r f i true x
  rw [e] at h
  change jac (shearMap _) = (down r.p).m⁻¹ at h
  rw [shear_volume] at h
  exact (inv_lt_one_of_one_lt₀ (Crossing.compression r.p)).ne' h

theorem gas_particle_mass (x : X) :
    ((air r j f).phase i).ρ x * jac (gasTensor r f i j x) = 1 / f.u (x 2) ^ 2 := by
  rw [gas_particle_jac]
  change (sideState r j).m / f.u (x 2) ^ 2 * (sideState r j).m⁻¹ = _
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ (sideState r j).density.ne']

theorem gas_particle_kinematics (hy : Y 1 ≤ 0) (h : Y 0 + r.p.M * f.u (Y 1) * t ≠ 0) :
    let x := gasPoint r f t Y
    let B := (select (mesh r f) x).phase i
    ParticleJet (gasParticle r f) t Y B (1 / f.u (Y 1) ^ 2) (gasTensor r f i (gasSide r f t Y) x) := by
  dsimp only
  rw [gas_particle_selected r f t Y hy]
  let j := gasSide r f t Y
  let x := gasPoint r f t Y
  let p := gasData r f
  have ha : HasDerivAt p.A (r.p.M * deriv f.u (Y 1)) (Y 1) :=
    (f.smooth.differentiable (by norm_num) _).hasDerivAt.const_mul _
  have hj : 0 < jac (gasTensor r f i j x) := by
    rw [gas_particle_jac]
    exact inv_pos.mpr (sideState r j).density
  refine ⟨?_,⟨_,track_fderivative p t Y h ha (hasDerivAt_const _ 0),
    gas_particle_gradient r f i j x⟩,hj,gas_particle_mass r f i j x⟩
  have hv := track_derivative p t Y h (hasDerivAt_const _ 0)
  exact (gas_particle_velocity r f i j t Y) ▸ hv

theorem gas_particle_shock (h : Y 0 + r.p.M * f.u (Y 1) * t = 0) :
    let x := gasPoint r f t Y
    ParticleJump (gasParticle r f) t Y
      (((air r false f).phase i).v x) (((air r true f).phase i).v x) := by
  dsimp only
  rw [← gas_particle_velocity,← gas_particle_velocity]
  exact particle_jump_of_track (gasData r f) t Y h (hasDerivAt_const _ 0)

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_formula
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_continuous
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_bijective
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_crossing
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_selected
#print axioms Kasumi.Impact.Atlas.Rail.gas_scale
#print axioms Kasumi.Impact.Atlas.Rail.gas_coefficient
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_velocity
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_gradient
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_jac
#print axioms Kasumi.Impact.Atlas.Rail.gas_passive
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_mass
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_kinematics
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_shock
