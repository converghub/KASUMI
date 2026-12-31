import ImpactPopulationSup
import ImpactPopulationHistory

/-! Joint minimax law for the moving control volume. Every coefficient, estimator and pressure-work trade is evaluated on the same branch. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control Film

variable (V : Region E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable (P : Protocol E) {N : Type} [Fintype N]
variable (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ)
variable {r s ε D : ℝ}

def planPrice (c : Index P → ℝ) := charge B 0 c

theorem joint_minimax (hp : solvable P (capture V)) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (D : ℝ) :
    ∃ c, rateOK P (capture V) c ∧
    usesSites P (decode P (capture V) c) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ico (0:ℝ) δ,
      let Y := estimate V P c D (instruments P E.F) E.F
      let T := posterior V P B D r s ε
      let H := ε * planPrice P B c
      encloses T Y (max H (r+s)) ∧
      (∀ d, (∃ m, encloses T m d) ↔ max H (r+s) ≤ d) ∧
      (∀ w a d, covers T w a d ↔ |a - w ⬝ᵥ Y| + radius w H r s ≤ d) ∧
      (∀ y d, encloses T y d ↔ ∀ i, |y i - Y i| + widths H r s i ≤ d) := by
  obtain ⟨c,hc,_,δ,hδ,ht⟩ := exact_set V P B hp D r s
  refine ⟨c,hc,uses_finitely P (capture V) c,δ,hδ,fun ε he => ?_⟩
  let H := ε * planPrice P B c
  have hh : 0 ≤ H := mul_nonneg he.1 (fee_nonneg _)
  have hb := best V D (display (capture V) E.F) hh hr hs
  simp only [estimate,←eq_decode P (capture V) (base_observable E) hc,ht ε he]
  exact ⟨hb.1,hb.2,fun w => weighted_iff V D _ w hh hr hs,components V D _ hh hr hs⟩

theorem ambiguity_floor (hn : ¬solvable P (capture V)) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (D : ℝ) : ∃ h : ℝ, 0 < h ∧ ∀ ε ≥ (0:ℝ), ∀ w a d,
      covers (posterior V P B D r s ε) w a d → radius w h r s ≤ d := by
  obtain ⟨h,hh,hp⟩ := persistent_floor P (capture V) B 0 hn
  refine ⟨h,hh,fun ε he w a d hc => ?_⟩
  suffices covers (surround V D (display (capture V) E.F) h r s) w a d from
    (le_add_of_nonneg_left (abs_nonneg _)).trans ((weighted_iff V D _ w hh.le hr hs a d).mp this)
  rintro _ ⟨x,u,v,hx,hu,hv,rfl⟩
  have hi : display (capture V) E.F + x ∈ band (capture V) h 1 := by
    rw [abs_le] at hx
    constructor <;> linarith only [hx.1,hx.2]
  obtain ⟨G,e,hg,he',hp',hy⟩ := hp ε he hi
  simp only [wanted,LinearMap.zero_apply,add_zero] at hy
  refine hc _ ⟨G,e,D+u,v-u,-v,hg,he',hp',error_coordinates.mpr ⟨u,v,hu,hv,rfl,rfl,rfl⟩,?_⟩
  rw [restore V hg,hy]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.joint_minimax
#print axioms Kasumi.Impact.Atlas.Calorimetry.ambiguity_floor
