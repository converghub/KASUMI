import ImpactParticleTransport

/-! Conservation of mass for each material parcel and each constituent,
in any inertial frame. Label sets need not lie on one side of the shock.
The integral is nonnegative and can also represent an unbounded parcel. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set MeasureTheory
open scoped ENNReal
open Crossing (Profile)

variable (c : Vec) (r : Rig) (f : Profile) (b i : Bool) (t : ℝ) (Y : Vec)
  (g : Vec → ℝ≥0∞) {S : Set Vec}

def particleDensity (x : Vec) :=
  let z := chartPoint t x
  ((select (Boost.mesh c (mesh r f)) z).phase i).ρ z

theorem particle_density_on_path (u : ℝ → Vec → Vec) :
    particleDensity c r f i t (boostPath c u t Y) =
      ((select (mesh r f) (chartPoint t (u t Y))).phase i).ρ (chartPoint t (u t Y)) := by
  simp only [particleDensity,boost_path_selection,Boost.state,Boost.body,
    Function.comp_apply,boost_path_pull]

theorem layer_reference (hy : Y 1 ∈ layerBand b) :
    particleDensity c r f i t (boostPath c (particle r b i) t Y) *
      stretchJ r (layerSide r t Y) = r.o.ρ := by
  rw [particle_density_on_path]
  change ((select (mesh r f) (particleAt r b i t Y)).phase i).ρ _ * _ = _
  rw [particle_selected r f b i t Y hy]
  change (phase r b (layerSide r t Y)).ρ * _ = _
  rw [phase_density,phase_mass]

theorem gas_reference (hy : Y 1 ≤ 0) :
    particleDensity c r f i t (boostPath c (gasParticle r f) t Y) *
      branchScale (gasData r f) (gasSide r f t Y) = 1 / f.u (Y 1)^2 := by
  rw [particle_density_on_path]
  change ((select (mesh r f) (gasPoint r f t Y)).phase i).ρ (gasPoint r f t Y) * _ = _
  rw [gas_particle_selected r f t Y hy,gas_scale,← gas_particle_jac r f i _ (gasPoint r f t Y),
    gas_particle_mass]
  rfl

theorem particle_transport (hs : MeasurableSet S) (hy : ∀ Z ∈ S, Z 1 ∈ layerBand b) :
    let u := boostPath c (particle r b i) t
    ∫⁻ x in u '' S, ENNReal.ofReal (particleDensity c r f i t x) * g x =
      ∫⁻ Z in S, ENNReal.ofReal r.o.ρ * g (u Z) := by
  let p := layerData r b i
  have hh : Differentiable ℝ (p.H t) := by
    intro y
    exact (shearShift_label r b i t ![0,y,0]).differentiableAt
  exact track_transport c p t (particleDensity c r f i t) (fun _ => r.o.ρ) g
    (differentiable_const r.o.speed) hh hs (fun Z h => layer_reference c r f b i t Z (hy Z h))

theorem gas_particle_transport (hs : MeasurableSet S) (hy : ∀ Z ∈ S, Z 1 ≤ 0) :
    let u := boostPath c (gasParticle r f) t
    ∫⁻ x in u '' S, ENNReal.ofReal (particleDensity c r f i t x) * g x =
      ∫⁻ Z in S, ENNReal.ofReal (1 / f.u (Z 1)^2) * g (u Z) := by
  let p := gasData r f
  have ha : Differentiable ℝ p.A := (f.smooth.differentiable (by norm_num)).const_mul r.p.M
  exact track_transport c p t (particleDensity c r f i t) (fun Z => 1 / f.u (Z 1)^2) g
    ha (differentiable_const 0) hs (fun Z h => gas_reference c r f i t Z (hy Z h))

def parcelMass (u : ℝ → Vec → Vec) (S : Set Vec) :=
  ∫⁻ x in boostPath c u t '' S, ENNReal.ofReal (particleDensity c r f i t x)

theorem particle_parcel (s : ℝ) (hs : MeasurableSet S) (hy : ∀ Z ∈ S, Z 1 ∈ layerBand b) :
    parcelMass c r f i s (particle r b i) S = parcelMass c r f i t (particle r b i) S := by
  have he (a : ℝ) : parcelMass c r f i a (particle r b i) S =
      ∫⁻ _Z in S, ENNReal.ofReal r.o.ρ := by
    simpa only [parcelMass,mul_one] using particle_transport c r f b i a (fun _ => 1) hs hy
  exact (he s).trans (he t).symm

theorem gas_particle_parcel (s : ℝ) (hs : MeasurableSet S) (hy : ∀ Z ∈ S, Z 1 ≤ 0) :
    parcelMass c r f i s (gasParticle r f) S = parcelMass c r f i t (gasParticle r f) S := by
  have he (a : ℝ) : parcelMass c r f i a (gasParticle r f) S =
      ∫⁻ Z in S, ENNReal.ofReal (1 / f.u (Z 1)^2) := by
    simpa only [parcelMass,mul_one] using gas_particle_transport c r f i a (fun _ => 1) hs hy
  exact (he s).trans (he t).symm

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.particle_density_on_path
#print axioms Kasumi.Impact.Atlas.Rail.layer_reference
#print axioms Kasumi.Impact.Atlas.Rail.gas_reference
#print axioms Kasumi.Impact.Atlas.Rail.particle_transport
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_transport
#print axioms Kasumi.Impact.Atlas.Rail.particle_parcel
#print axioms Kasumi.Impact.Atlas.Rail.gas_particle_parcel
