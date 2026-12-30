import ImpactArmourBoundUniform
import ImpactArmourWindow

/-! A computable formula for one material on the full drive window.
Both the reinforcement and the uniform acoustic margin use only the
drive and the initial fluid, independently of jump, position and label. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

variable (d : Drive) (f : Fluid)

def explicitWeight := certifiedWeight d.k (f.P * f.ρ⁻¹) (minStretch f) (maxAngle d)
def explicitMargin := certifiedMargin d.k (f.P * f.ρ⁻¹) (minStretch f) 1 (maxAngle d)

/-- Exact evaluation for rational data, in the order stiffness,
viscosity, shear, pressure, density and adiabatic exponent. -/
def rationalBounds (k ν α P ρ γ : ℚ) : ℚ × ℚ :=
  let K := P * ρ⁻¹
  let j := (γ - 1) / (γ + 1)
  let M := α * (ν / k) * 2
  (certifiedWeight k K j M, certifiedMargin k K j 1 M)

theorem rational_bounds_spec (k ν α P ρ γ : ℚ) (hk : d.k = k) (hν : d.ν = ν)
    (hα : d.α = α) (hP : f.P = P) (hρ : f.ρ = ρ) (hγ : f.g.γ = γ) :
    let r := rationalBounds k ν α P ρ γ
    (r.1 : ℝ) = explicitWeight d f ∧ (r.2 : ℝ) = explicitMargin d f := by
  simp [rationalBounds,explicitWeight,explicitMargin,maxAngle,minStretch,hk,hν,hα,hP,hρ,hγ,
    certifiedWeight,certifiedMargin,weightCeiling,strainCost,strainFactor,frameFactor,
    pullFactor,targetFactor]

theorem explicit_weight_spec : 0 < explicitWeight d f ∧ 0 < explicitMargin d f ∧
    Supports (explicitWeight d f) (explicitMargin d f) d.k f (maxAngle d) :=
  explicit_uniform d.stiffness (mul_pos f.P_pos (inv_pos.mpr f.density)) (stretch_range f).1
    1 (maxAngle d)

theorem explicit_full_traces {x : X} (hx : x ∈ domain d) (hy : 0 ≤ x 2) {δ : ℝ} (hd : 0 < δ) :
    RankStrong (explicitWeight d f) f d.k 1 (angle d x) f.ρ ∧
    RankStrong (explicitWeight d f) (f.post δ hd.le) d.k (f.r δ)⁻¹ (angle d x) f.ρ := by
  obtain ⟨_,hm,hs⟩ := explicit_weight_spec d f
  exact both_traces hm hs le_rfl (angle_bound d hx hy) hd

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rational_bounds_spec
#print axioms Kasumi.Impact.Atlas.Rail.Armour.explicit_weight_spec
#print axioms Kasumi.Impact.Atlas.Rail.Armour.explicit_full_traces
