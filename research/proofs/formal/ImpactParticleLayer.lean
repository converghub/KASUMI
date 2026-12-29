import ImpactParticleShock

/-! Lagrangian charts for the two thermoviscous layers. Both constituents
of each layer have their own label map. The accumulated drift is bounded
for positive times and the shear is quadratic in the transverse label. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set
open Crossing (Profile)

variable (r : Rig) (f : Profile) (b i j : Bool) (t : ℝ) (Y : Vec)

def shearShift (d : Drive) (b i : Bool) (t y : ℝ) :=
  d.α * (y^2 * t / 2 + d.ν * t^2 / 2) + offset d b * t +
    Film.sign i * d.W * (1 - Real.exp (-t))

def layerData : ParticleData where
  D := r.D
  m := r.o.r
  A := fun _ => r.o.speed
  H := shearShift r.d b i
  compression := r.o.r_gt
  positive := fun _ => div_pos r.o.Z_pos r.o.density
  axial_cont := continuous_const
  shear_cont := by unfold shearShift; fun_prop

def particle := track (layerData r b i) t Y
def particleAt := chartPoint t (particle r b i t Y)
def particleHomeo := trackHomeo (layerData r b i) t
def layerBand (b : Bool) : Set ℝ := if b then Ioo 1 2 else Ioo 0 1
def layerSide := if Y 0 + r.o.speed * t ≤ 0 then false else true

theorem particle_formula :
    particle r b i t Y =
      ![r.D * t + (if Y 0 + r.o.speed * t ≤ 0 then Y 0 + r.o.speed * t
        else (Y 0 + r.o.speed * t) / r.o.r),Y 1,Y 2 + shearShift r.d b i t (Y 1)] := rfl

theorem particle_initial :
    particle r b i 0 Y = ![squeeze r.o.r (Y 0),Y 1,Y 2] := by
  simp [particle_formula,shearShift,squeeze]

theorem particle_continuous :
    Continuous (fun w : ℝ × Vec => particle r b i w.1 w.2) ∧
    Continuous (fun w : ℝ × Vec => (particleHomeo r b i w.1).symm w.2) :=
  ⟨track_continuous (layerData r b i),retrace_continuous (layerData r b i)⟩

theorem particle_bijective :
    Function.Bijective (particle r b i t) ∧
    particle r b i t '' {Y : Vec | Y 1 ∈ layerBand b} = {x : Vec | x 1 ∈ layerBand b} ∧
    ∀ x : Vec, x 1 ∈ layerBand b → ∃! Z : Vec, Z 1 ∈ layerBand b ∧ particle r b i t Z = x :=
  ⟨track_bijective (layerData r b i) t,track_image (layerData r b i) t _,
    track_unique (layerData r b i) t _⟩

theorem particle_crossing :
    level (Curved.shock r.D) (particleAt r b i t Y) = 0 ↔ t = -(Y 0) / r.o.speed :=
  crossing_time (layerData r b i) t Y

theorem layer_bounds {y : ℝ} (hy : y ∈ layerBand b) : 0 < y ∧ y < 2 := by
  cases b
  · exact ⟨hy.1,hy.2.trans one_lt_two⟩
  exact ⟨zero_lt_one.trans hy.1,hy.2⟩

theorem layer_selection (x : X) (hy : x 2 ∈ layerBand b) :
    select (stack r f j) x = layers r b j := by
  have hp := (layer_bounds b hy).1
  simp only [stack,top,select,plane_level,sub_nonpos,if_neg (not_le.mpr hp)]
  cases b
  · exact if_pos hy.2.le
  exact if_neg (not_le.mpr hy.1)

theorem particle_selected (hy : Y 1 ∈ layerBand b) :
    select (mesh r f) (particleAt r b i t Y) = layers r b (layerSide r t Y) := by
  have he : level (Curved.shock r.D) (particleAt r b i t Y) ≤ 0 ↔
      Y 0 + r.o.speed * t ≤ 0 := track_side (layerData r b i) t Y
  simp only [mesh,select,he,layerSide]
  split <;> exact layer_selection r f b _ _ hy

theorem shearShift_time :
    HasDerivAt (fun s => shearShift r.d b i s (Y 1))
      (shearSpeed r.d b i (particleAt r b i t Y)) t := by
  have ht := hasDerivAt_id' t
  have h₁ := (((ht.const_mul ((Y 1)^2)).div_const 2).add
    (((ht.pow 2).const_mul r.d.ν).div_const 2)).const_mul r.d.α
  have h₂ := (ht.neg.exp.const_sub 1).const_mul (Film.sign i * r.d.W)
  convert (h₁.add (ht.const_mul (offset r.d b))).add h₂ using 1
  simp [shearSpeed,particleAt,chartPoint,particle,track,drift]
  ring

theorem shearShift_label :
    HasDerivAt (shearShift r.d b i t) (angle r.d (particleAt r b i t Y)) (Y 1) := by
  have h := ((((hasDerivAt_id' (Y 1)).pow 2).mul_const t).div_const 2).add_const (r.d.ν * t^2 / 2)
  convert (((h.const_mul r.d.α).add_const (offset r.d b * t)).add_const
    (Film.sign i * r.d.W * (1 - Real.exp (-t)))) using 1
  simp [angle,particleAt,chartPoint,particle,track]
  ring

theorem layer_speed :
    r.D + stretchJ r j * r.o.speed = speed r j := by
  cases j
  · exact congrArg (r.D + ·) (one_mul r.o.speed)
  have hm := (r.material false).mass r.o.rise.le
  rw [(r.fits false).r,(r.fits false).s,(r.fits false).v] at hm
  have he : r.o.r⁻¹ * r.o.speed = r.o.speed - r.o.piston := by
    rw [inv_mul_eq_div,div_eq_iff (zero_lt_one.trans r.o.r_gt).ne',mul_comm,hm]
  change r.D + r.o.r⁻¹ * r.o.speed = r.D + r.o.speed - r.o.piston
  rw [he,add_sub_assoc]

theorem layer_velocity :
    trackVelocity (layerData r b i) j Y (shearSpeed r.d b i (particleAt r b i t Y)) =
      ((layers r b j).phase i).v (particleAt r b i t Y) := by
  change axial (r.D + stretchJ r j * r.o.speed) _ = axial (speed r j) _
  rw [layer_speed]

theorem layer_gradient (x : X) :
    entries (trackLinear (stretchJ r j) t 0 (angle r.d x)) = ((layers r b j).phase i).F x := by
  rw [track_entries]
  simp [trackTensor,layers,pair,body,tilt]

theorem layer_mass (x : X) :
    let B := (layers r b j).phase i
    0 < jac (B.F x) ∧ B.ρ x * jac (B.F x) = r.o.ρ := by
  simp only [layers,pair,body,tilt_jac,phase_density]
  exact ⟨stretch_pos r j,phase_mass r j⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.particle_formula
#print axioms Kasumi.Impact.Atlas.Rail.particle_initial
#print axioms Kasumi.Impact.Atlas.Rail.particle_continuous
#print axioms Kasumi.Impact.Atlas.Rail.particle_bijective
#print axioms Kasumi.Impact.Atlas.Rail.particle_crossing
#print axioms Kasumi.Impact.Atlas.Rail.layer_bounds
#print axioms Kasumi.Impact.Atlas.Rail.layer_selection
#print axioms Kasumi.Impact.Atlas.Rail.particle_selected
#print axioms Kasumi.Impact.Atlas.Rail.shearShift_time
#print axioms Kasumi.Impact.Atlas.Rail.shearShift_label
#print axioms Kasumi.Impact.Atlas.Rail.layer_speed
#print axioms Kasumi.Impact.Atlas.Rail.layer_velocity
#print axioms Kasumi.Impact.Atlas.Rail.layer_gradient
#print axioms Kasumi.Impact.Atlas.Rail.layer_mass
