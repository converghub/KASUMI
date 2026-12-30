import ImpactReinforcedMetric

/-! A stronger uniform estimate than directional positivity. The
constant controls both deformation and entropy amplitudes with no upper
limit on the positive pressure jump. The heat-capacity factor is at
least one throughout the solid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail CrystalStability
open Rail.Armour (pullFactor maxAngle explicitWeight explicitMargin)

def entropyModulus (f : Fluid) := f.P * f.ρ⁻¹ / (f.g.γ-1)

theorem entropy_modulus_pos (f : Fluid) : 0 < entropyModulus f :=
  div_pos (mul_pos f.P_pos (inv_pos.mpr f.density)) (sub_pos.mpr f.g.exponent)

theorem entropy_modulus_grows (f : Fluid) {δ : ℝ} (hδ : 0 < δ) :
    entropyModulus f < entropyModulus (f.post δ hδ.le) := by
  have hK : f.P < f.K δ - δ := by
    have h₁ : f.P < f.A := lt_mul_of_one_lt_left f.P_pos f.g.exponent
    have h₂ : δ < f.B*δ := lt_mul_of_one_lt_left hδ f.B_gt
    rw [Fluid.K]
    linarith
  have hp : f.P * f.r δ < f.P + δ := by
    rw [Fluid.r,←mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (f.K_gt hδ.le))]
    linarith only [mul_lt_mul_of_pos_right hK hδ]
  unfold entropyModulus
  apply div_lt_div_of_pos_right _ (sub_pos.mpr f.g.exponent)
  rw [f.post_P hδ.le,show (f.post δ hδ.le).ρ = f.ρ * f.r δ from rfl,
    mul_inv_rev,←mul_assoc]
  exact mul_lt_mul_of_pos_right
    (lt_mul_inv_iff₀ (f.r_pos hδ.le) |>.mpr hp) (inv_pos.mpr f.density)

def jointMargin (d : Drive) (f : Fluid) :=
  combinedMargin (explicitMargin d f) (pullFactor (minStretch f) (maxAngle d))
    (entropyModulus f) f.g.γ f.g.cv

theorem joint_margin_pos (d : Drive) (f : Fluid) : 0 < jointMargin d f :=
  combined_pos (Armour.explicit_weight_spec d f).2.1 (Armour.pull_factor_pos _ _)
    (entropy_modulus_pos f) f.g.capacity

def rationalJoint (k ν α P ρ γ cv : ℚ) :=
  combinedMargin (Armour.rationalBounds k ν α P ρ γ).2
    (pullFactor ((γ - 1) / (γ + 1)) (α * (ν / k) * 2)) (P * ρ⁻¹ / (γ-1)) γ cv

theorem rational_joint_spec (d : Drive) (f : Fluid) (k ν α P ρ γ cv : ℚ) (hk : d.k = k)
    (hν : d.ν = ν) (hα : d.α = α) (hP : f.P = P) (hρ : f.ρ = ρ) (hγ : f.g.γ = γ)
    (hc : f.g.cv = cv) : (rationalJoint k ν α P ρ γ cv : ℝ) = jointMargin d f := by
  have he := (Armour.rational_bounds_spec d f k ν α P ρ γ hk hν hα hP hρ hγ).2
  simp [jointMargin,entropyModulus,minStretch,rationalJoint,combinedMargin,pullFactor,maxAngle,
    he,hk,hν,hα,hP,hρ,hγ,hc]

theorem mixed (d : Drive) (f z : Fluid) {w J G h : ℝ}
    (hw : explicitWeight d f ≤ w) (hJ : J ∈ Icc (minStretch f) 1) (hG : |G| ≤ maxAngle d)
    (hz : z.g = f.g) (hE : f.P*f.ρ⁻¹ ≤ volumeModulus z J)
    (hM : entropyModulus f ≤ entropyModulus z)
    (hρ : z.ρ * J = f.ρ) (hh : 1 ≤ h) (a b : Vec) (c : ℝ) :
    jointMargin d f * (dot a a * dot b b + c^2) ≤
      deriv (deriv (Armour.rankLine w z (zero_lt_one.trans_le hh) d.k J G f.ρ a b c)) 0 := by
  obtain ⟨_,hm,hs⟩ := Armour.explicit_weight_spec d f
  have hj := (stretch_range f).1
  have hh' := zero_lt_one.trans_le hh
  have ha : 0 ≤ dot a a := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hb : 0 ≤ dot b b := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have h₁ := combined_bound (γ := f.g.γ) hm (Armour.pull_factor_pos _ _)
    (entropy_modulus_pos f) f.g.capacity (mul_nonneg ha hb) (rate_bound hj hJ.1 hG a b) hh c
  apply h₁.trans
  apply le_trans _ (Armour.rank_bound w z hh' (hj.trans_le hJ.1) hρ (hs w hw _ hJ _ hG _ hE) a b c)
  change _ ≤ _ + entropyModulus z * (c*h/z.g.cv - (z.g.γ-1)*(jacRate (tilt J G) a b / J))^2
  rw [hz]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (sq_nonneg _))

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.entropy_modulus_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.entropy_modulus_grows
#print axioms Kasumi.Impact.Atlas.Reinforced.joint_margin_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.rational_joint_spec
#print axioms Kasumi.Impact.Atlas.Reinforced.mixed
