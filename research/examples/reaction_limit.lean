import reaction_material

/-! Compatibility need only be checked on finite collections with the
same bound. The collections range over all tests. A single finite
collection gives a lower bound, not the missing uniform estimate. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled Reaction
open scoped RealInnerProductSpace

variable {m : Motion} {b : Body} {c t : ℝ} {C : ℝ}

def finiteFits (hp : Continuous (m.pos t)) (b : Body) (c C : ℝ) :=
  ∀ S : Finset Probe, ∃ a : m.Acc b t, ‖a‖ ≤ C ∧
    ∀ f ∈ S, ⟪a, probe hp b f⟫ = m.forcing b c t f

theorem finite_criterion (hp : Continuous (m.pos t)) (hc : 0 ≤ C) :
    m.stressFinite b c t ∧ finiteFits hp b c C ↔
      ∃! a : m.Acc b t, ‖a‖ ≤ C ∧ responds hp b c a := by
  constructor
  · rintro ⟨hi,hf⟩
    apply (instantaneous hp hc).mp
    refine ⟨hi,fun u => ?_⟩
    obtain ⟨a,hn,he⟩ := hf u.support
    have hb := (abs_real_inner_le_norm a (u.sum fun j r => r • probe hp b j)).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    simp only [Finsupp.sum,inner_sum,real_inner_smul_right] at hb
    have hz := Finset.sum_congr (s₁ := u.support) (s₂ := u.support) rfl
      (fun j hj => congrArg (fun r => u j * r) (he j hj))
    rw [hz] at hb
    exact hb
  · rintro ⟨a,⟨hn,hi,he⟩,_⟩
    exact ⟨hi,fun _ => ⟨a,hn,fun f _ => he f⟩⟩

/-- A finite combination is an approximation in current mass L².
The work is computed from the stresses, independently of the acceleration. -/
theorem acceleration_enclosure (hp : Continuous (m.pos t)) {a : m.Acc b t}
    (ha : responds hp b c a) (hn : ‖a‖ ≤ C) (u : Probe →₀ ℝ) :
    let d := u.sum fun f r => r • probe hp b f
    let W := u.sum fun f r => r * m.forcing b c t f
    ‖a-d‖^2 ≤ C^2 + ‖d‖^2 - 2*W := by
  dsimp only
  rw [norm_sub_sq_real]
  simp only [Finsupp.sum,inner_sum,real_inner_smul_right,ha.2]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]

theorem force_obstruction (hp : Continuous (m.pos t))
    (h : ∀ C : ℝ, 0 ≤ C → ∃ f : Probe,
      C * ‖probe hp b f‖ < |m.forcing b c t f|) :
    ¬∃ a : m.Acc b t, responds hp b c a := by
  rintro ⟨a,_,he⟩
  obtain ⟨f,hf⟩ := h ‖a‖ (norm_nonneg a)
  rw [← he f] at hf
  exact (not_lt_of_ge (abs_real_inner_le_norm _ _)) hf

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.finite_criterion
#print axioms Kasumi.FreeBoundary.Motion.acceleration_enclosure
#print axioms Kasumi.FreeBoundary.Motion.force_obstruction
