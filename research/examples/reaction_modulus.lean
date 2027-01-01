import reaction_limit

/-! At a frozen configuration change only the shear modulus.
Mass, pressure and the placement remain fixed. Two distinct admissible
multipliers determine the entire instantaneous response line. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled Reaction MeasureTheory
open scoped RealInnerProductSpace NNReal

def scaleRigidity (b : Body) (r : ℝ≥0) : Body := { b with rigidity := r * b.rigidity }

theorem scale_shear (b : Body) (r : ℝ≥0) :
    (scaleRigidity b r).shear = r • b.shear := by
  simp only [scaleRigidity,Body.shear,mul_smul,Body.vol,Body.solid]

variable {m : Motion} {b : Body} {c t : ℝ} {r s : ℝ≥0} {a d : m.Acc b t}

theorem changed_stress (b : Body) (c t : ℝ) (r : ℝ≥0) (f : Probe) :
    m.forcing (scaleRigidity b r) c t f =
      -(r:ℝ)*(∫ x, m.tension f.val t x ∂b.shear) +
        ∫ x, m.traction b c f.val t x ∂b.vol := by
  rw [forcing,scale_shear,integral_smul_nnreal_measure,neg_mul]
  rfl

theorem response_difference (hp : Continuous (m.pos t))
    (ha : responds hp (scaleRigidity b r) c a) (hd : responds hp (scaleRigidity b s) c d)
    (f : Probe) :
    ⟪a-d,probe hp b f⟫ = ((s:ℝ)-r)*(∫ x, m.tension f.val t x ∂b.shear) := by
  have h₁ : ⟪a,probe hp b f⟫ = m.forcing (scaleRigidity b r) c t f := ha.2 f
  have h₂ : ⟪d,probe hp b f⟫ = m.forcing (scaleRigidity b s) c t f := hd.2 f
  rw [inner_sub_left,h₁,h₂,changed_stress,changed_stress]
  ring

theorem modulus_line (hp : Continuous (m.pos t)) (hi : m.stressFinite b c t)
    (ha : responds hp (scaleRigidity b r) c a) (hd : responds hp (scaleRigidity b s) c d)
    (hne : s ≠ r) (q : ℝ≥0) :
    responds hp (scaleRigidity b q) c (a + (((q:ℝ)-r)/((s:ℝ)-r)) • (d-a)) := by
  constructor
  · intro f
    refine ⟨?_,(hi f).2⟩
    rw [scale_shear]
    exact (hi f).1.smul_measure_nnreal
  intro f
  change ⟪a + (((q:ℝ)-r)/((s:ℝ)-r)) • (d-a),probe hp b f⟫ = _
  have h₁ : ⟪a,probe hp b f⟫ = m.forcing (scaleRigidity b r) c t f := ha.2 f
  have hn : (s:ℝ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [inner_add_left,real_inner_smul_left,response_difference hp hd ha f,h₁,
    changed_stress,changed_stress]
  field_simp
  ring

theorem modulus_norm (hp : Continuous (m.pos t))
    (ha : responds hp (scaleRigidity b r) c a) (hd : responds hp (scaleRigidity b s) c d) :
    |((s:ℝ)-r)*(4*m.stored b t)| ≤ ‖a-d‖ * ‖probe hp b ⟨id,contDiff_id⟩‖ := by
  let f : Probe := ⟨id,contDiff_id⟩
  have h₁ := abs_real_inner_le_norm (a-d) (probe hp b f)
  rw [response_difference hp ha hd] at h₁
  simpa only [f,tension_id,integral_const_mul,stored] using h₁

theorem shear_changes_response (hp : Continuous (m.pos t))
    (ha : responds hp (scaleRigidity b r) c a) (hd : responds hp (scaleRigidity b s) c d)
    (hne : s ≠ r) (he : 0 < m.stored b t) : a ≠ d := by
  intro h
  have hn : (s:ℝ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hl := modulus_norm hp ha hd
  rw [h,sub_self,norm_zero,zero_mul] at hl
  exact (not_lt_of_ge hl) (abs_pos.mpr (mul_ne_zero hn (by positivity)))

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.scale_shear
#print axioms Kasumi.FreeBoundary.Motion.changed_stress
#print axioms Kasumi.FreeBoundary.Motion.response_difference
#print axioms Kasumi.FreeBoundary.Motion.modulus_line
#print axioms Kasumi.FreeBoundary.Motion.modulus_norm
#print axioms Kasumi.FreeBoundary.Motion.shear_changes_response
