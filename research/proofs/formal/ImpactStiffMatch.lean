import ImpactStiffReceiver

/-! No uniform inverse gain near impedance match, even using both sensors.
Keep the receiving equation of state fixed. Varying the positive density
alone makes the joint pressure contrast arbitrarily small for any fixed
pair of distinct compatible gases. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable {o : Shot} {a b : Fluid} {ε η : ℝ}

theorem stiff_margin_formula (o : Shot) (L : Load) :
    stiffMargin o L = o.piston*((L.Z o.d-o.Z)/L.Z o.d) := by
  have hp := L.Z_pos o.rise.le
  have hz := o.Z_pos
  rw [stiffMargin,Shot.piston,Load.v]
  field_simp
  ring

theorem stiff_near_match (o : Shot) (R : Fluid) (hε : 0 < ε) (hη : 0 < η) :
    ∃ ρ, ∃ hρ : 0 < ρ,
      let V := receiver R ρ hρ
      o.Z < V.load.Z o.d ∧ V.load.Z o.d < o.Z+ε ∧ stiffMargin o V.load < η := by
  have hz := add_pos o.Z_pos hε
  have hp := div_pos o.rise hz
  have ht : o.d/(o.Z+ε) < o.piston :=
    div_lt_div_of_pos_left o.rise o.Z_pos (lt_add_of_pos_right _ hε)
  obtain ⟨μ,hμ,hu⟩ := exists_between (lt_min (sub_pos.mpr ht) hη)
  have hv : o.d/(o.Z+ε) < o.piston-μ := by linarith only [(lt_min_iff.mp hu).1]
  let ρ := required R o.d (o.piston-μ)
  have hρ : 0 < ρ := required_pos R o.rise (hp.trans hv)
  let V := receiver R ρ hρ
  have he : V.load.v o.d = o.piston-μ := (loading R o.rise (hp.trans hv) hρ).mpr rfl
  have h₁ : V.load.v o.d < o.piston := he.trans_lt (sub_lt_self _ hμ)
  have h₂ := hv.trans_eq he.symm
  rw [Load.v,Shot.piston,div_lt_div_iff₀ (V.load.Z_pos o.rise.le) o.Z_pos,
    mul_lt_mul_iff_of_pos_left o.rise] at h₁
  rw [Load.v,div_lt_div_iff₀ hz (V.load.Z_pos o.rise.le),
    mul_lt_mul_iff_of_pos_left o.rise] at h₂
  refine ⟨ρ,hρ,h₁,h₂,?_⟩
  change stiffMargin o V.load < η
  rw [stiffMargin,he,sub_sub_cancel]
  exact (lt_min_iff.mp hu).2

def stiffJoint (o : Shot) (a b R : Fluid) (L : Load) :=
  |(incident o b).star R.load-(incident o a).star R.load| + |read o b R L-read o a R L|

theorem stiff_joint_bound (ha : Fits o a) (hb : Fits o b) {R : Fluid}
    (hz : o.Z < R.load.Z o.d) (L : Load) :
    stiffJoint o a b R L ≤ (1+stiffReferenceGain o R L) * stiffForward o * |b.g.γ-a.g.γ| *
      stiffMargin o R.load := by
  have hp := stiff_reference_gain_pos o R L
  refine (add_le_add_left (stiff_read_forward ha hb hz L) _).trans ?_
  rw [←one_add_mul]
  refine (mul_le_mul_of_nonneg_left (stiff_forward hb ha hz)
    (add_pos zero_lt_one hp).le).trans_eq ?_
  ring

theorem stiff_joint_limit (ha : Fits o a) (hb : Fits o b) (R : Fluid) (L : Load)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ ρ, ∃ hρ : 0 < ρ,
      let V := receiver R ρ hρ
      o.Z < V.load.Z o.d ∧ V.load.Z o.d < o.Z+ε ∧ stiffJoint o a b V L < η := by
  let K := (1+stiffReferenceGain o R L) * stiffForward o * |b.g.γ-a.g.γ|
  have hk : 0 ≤ K := mul_nonneg (mul_pos (add_pos zero_lt_one
    (stiff_reference_gain_pos o R L)) (stiff_forward_pos o)).le (abs_nonneg _)
  have hp := add_pos_of_nonneg_of_pos hk zero_lt_one
  obtain ⟨ρ,hρ,hz,hu,hm⟩ := stiff_near_match o R hε (div_pos hη hp)
  let V := receiver R ρ hρ
  have hs : stiffJoint o a b V L ≤ K * stiffMargin o V.load :=
    stiff_joint_bound ha hb hz L
  refine ⟨ρ,hρ,hz,hu,hs.trans_lt ?_⟩
  exact (mul_le_mul_of_nonneg_right (lt_add_one K).le
    (stiff_margin_pos hz).le).trans_lt ((lt_div_iff₀' hp).mp hm)

/-- The same experiment violates any proposed absolute gain for both
the exponent and the initial heat. The load L may be any known solid. -/
theorem stiff_no_uniform (ha : Fits o a) (hb : Fits o b) (hne : a ≠ b) (R : Fluid)
    (L : Load) (C : ℝ) (hε : 0 < ε) :
    ∃ ρ, ∃ hρ : 0 < ρ,
      let V := receiver R ρ hρ
      o.Z < V.load.Z o.d ∧ V.load.Z o.d < o.Z+ε ∧
      C*stiffJoint o a b V L < min |b.g.γ-a.g.γ| |b.heat o.d-a.heat o.d| := by
  have hg : 0 < |b.g.γ-a.g.γ| :=
    abs_pos.mpr (sub_ne_zero.mpr (fun he => hne (ha.unique hb he.symm)))
  have hh : 0 < |b.heat o.d-a.heat o.d| :=
    abs_pos.mpr (sub_ne_zero.mpr (fun he => hne ((ha.heat_iff hb).mp he.symm)))
  have hc := add_pos_of_nonneg_of_pos (abs_nonneg C) zero_lt_one
  obtain ⟨ρ,hρ,hz,hu,hm⟩ := stiff_joint_limit ha hb R L hε (div_pos (lt_min hg hh) hc)
  have hp : 0 ≤ stiffJoint o a b (receiver R ρ hρ) L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact ⟨ρ,hρ,hz,hu,(mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (lt_add_one _).le) hp).trans_lt ((lt_div_iff₀' hc).mp hm)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_margin_formula
#print axioms Kasumi.Impact.Echo.stiff_near_match
#print axioms Kasumi.Impact.Echo.stiff_joint_bound
#print axioms Kasumi.Impact.Echo.stiff_joint_limit
#print axioms Kasumi.Impact.Echo.stiff_no_uniform
