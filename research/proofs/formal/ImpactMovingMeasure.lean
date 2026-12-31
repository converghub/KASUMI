import ImpactBoost

/-! Fubini coordinates split time from space. Each time fibre is translated
with no change of measure. The same argument covers a graph's parameter
space, which contains time and two spatial coordinates. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

variable {n : ℕ}

def shear (d : Fin n → ℝ) (u : Fin (n+1) → ℝ) (k : Fin (n+1)) :=
  u k - Fin.cases 0 d k * u 0

theorem shear_volume (d : Fin n → ℝ) : MeasurePreserving (shear d) := by
  let Y := Fin n → ℝ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  let f : ℝ × Y → ℝ × Y := fun p => (p.1,p.2 - p.1 • d)
  have hf : MeasurePreserving f := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t y => y - t • d) ?_ ?_
    · exact (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable
    exact Filter.Eventually.of_forall fun t => (measurePreserving_sub_right volume (t • d)).map_eq
  have eq : shear d = e.symm ∘ f ∘ e := by
    funext u
    apply e.injective
    rw [Function.comp_apply,e.apply_symm_apply]
    apply Prod.ext
    · change u 0 - Fin.cases 0 d 0 * u 0 = u 0
      simp
    funext j
    change shear d u (Fin.succAbove 0 j) = u (Fin.succAbove 0 j) - u 0 * d j
    rw [Fin.zero_succAbove,shear,Fin.cases_succ,mul_comm]
  rw [eq]
  exact (he.symm e).comp (hf.comp he)

variable (c : Vec)

theorem pull_volume : MeasurePreserving (pull c) := shear_volume c

theorem pull_embedding : MeasurableEmbedding (pull c) :=
  (pull_smooth c).continuous.measurableEmbedding
    (Function.LeftInverse.injective (g := pull (-c)) (pull_cancel c))

theorem pull_integral (f : Scalar) :
    (∫ x, f (pull c x)) = ∫ x, f x :=
  (pull_volume c).integral_comp (pull_embedding c) f

def frameMap (c : Vec) : X ≃ₜ X where
  toFun := pull c
  invFun := pull (-c)
  left_inv := pull_cancel c
  right_inv := pull_neg c
  continuous_toFun := (pull_smooth c).continuous
  continuous_invFun := (pull_smooth (-c)).continuous

theorem probe_test {φ : Scalar} (h : Test φ) : Test (φ ∘ pull c) :=
  ⟨h.smooth.comp (pull_smooth c),h.cpt.comp_homeomorph (frameMap c)⟩

theorem probe_support {φ : Scalar} {A : Set X} (h : Function.support φ ⊆ A) :
    Function.support (φ ∘ pull c) ⊆ pull c ⁻¹' A :=
  fun _ hx => h hx

theorem probe_compact {A : Set X} (h : IsCompact (closure A)) :
    IsCompact (closure (pull c ⁻¹' A)) := by
  have eq : pull c ⁻¹' A = frameMap c ⁻¹' A := rfl
  rw [eq,←Homeomorph.preimage_closure]
  exact (frameMap c).isCompact_preimage.mpr h

theorem restrict_pull (A : Set X) (φ : Scalar) :
    (pull c ⁻¹' A).indicator (φ ∘ pull c) = (A.indicator φ) ∘ pull c :=
  funext fun _ => indicator_comp_right _

theorem probe_cancel (φ : Scalar) : (φ ∘ pull (-c)) ∘ pull c = φ := by
  funext x
  simp only [Function.comp_apply,pull_cancel]

theorem preimage_cancel (A : Set X) : pull (-c) ⁻¹' (pull c ⁻¹' A) = A := by
  ext x
  simp only [mem_preimage,pull_neg]

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.shear_volume
#print axioms Kasumi.Impact.Atlas.Boost.pull_volume
#print axioms Kasumi.Impact.Atlas.Boost.pull_embedding
#print axioms Kasumi.Impact.Atlas.Boost.pull_integral
#print axioms Kasumi.Impact.Atlas.Boost.probe_test
#print axioms Kasumi.Impact.Atlas.Boost.probe_support
#print axioms Kasumi.Impact.Atlas.Boost.probe_compact
#print axioms Kasumi.Impact.Atlas.Boost.restrict_pull
#print axioms Kasumi.Impact.Atlas.Boost.probe_cancel
#print axioms Kasumi.Impact.Atlas.Boost.preimage_cancel
