import ImpactCurvedObserve
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Enforcing finitely many bounded linear observations does not remove
an unbounded derivative. Correct each perturbation by a continuous linear
section over the finite-dimensional observation range, then normalize. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine
open scoped Topology

theorem invisible_unit {B Y : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : B →ₗ[ℝ] Y) (hA : Continuous A) (L : B →ₗ[ℝ] ℝ)
    (hu : ∀ δ : ℝ, 0 < δ → ∃ x, ‖x‖ < δ ∧ L x = 1)
    (d ε : ℝ) (he : 0 < ε) :
    ∃ v, A v = 0 ∧ L v = d ∧ ‖v‖ < ε := by
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hleft : Function.LeftInverse A.rangeRestrict R := LinearMap.congr_fun hR
  let P := R.comp A.rangeRestrict
  have ha : Continuous A.rangeRestrict := hA.subtype_mk _
  have hp : Continuous P := R.continuous_of_finiteDimensional.comp ha
  have hl : Continuous (fun x => L (P x)) :=
    (L.comp R).continuous_of_finiteDimensional.comp ha
  have hproj (x : B) : A (P x) = A x := congrArg Subtype.val (hleft (A.rangeRestrict x))
  let b := fun x => 1 - L (P x)
  have hb : Continuous b := continuous_const.sub hl
  have hn : b 0 ≠ 0 := by simp [b]
  let F := fun x => (d / b x) • (x - P x)
  have hf : ContinuousAt F 0 := (continuousAt_const.div hb.continuousAt hn).smul
    (continuousAt_id.sub hp.continuousAt)
  have ht : ∀ᶠ x in 𝓝 (0 : B), ‖F x‖ < ε ∧ b x ≠ 0 :=
    (hf.norm.eventually (eventually_lt_nhds (by simpa [F] using he))).and
      (hb.continuousAt.eventually_ne hn)
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨x,hx,h1⟩ := hu δ hd
  obtain ⟨hv,hb'⟩ := hball (show x ∈ Metric.ball 0 δ by simpa using hx)
  refine ⟨F x,?_,?_,hv⟩
  · simp [F,hproj]
  rw [show F x = (d / b x) • (x - P x) from rfl,map_smul,map_sub,h1,smul_eq_mul]
  exact div_mul_cancel₀ d hb'

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.invisible_unit
