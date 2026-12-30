import ImpactLensExactSurvey
import ImpactLensExactExamples
import ImpactLensExactChecks
import ImpactLensExactAsymptotic
import ImpactCylinderRimPhase

/-! Exact finite attainment. The real minimax threshold and the necessary number of views are the same for the rational search and arbitrary adaptive, globally capped surveys. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def optimal (h : legal t) (hp : 0 < p) (r : Rig) (f : Profile) (v : Vec) (T : ℝ)
    (hb : Band c a b) (K : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w,
    0 < N → Relax.Admissible 1 w N → implicitUnit T N ≤ |w N| →
    globalRisk r f c v p T a b ε N w
      (fun y => surveyRun y (instrument h v hp hb T N (w N))) (K*ε) ∧
    ∀ F R, globalRisk r f c v p T a b ε N w F R → K*ε ≤ R

theorem broad_geometry : geometry broad =
    ⟨27/40,423/1000,16677/35000,11/40,2179/5000,17527/35000,19/40,2147/2500⟩ := by
  unfold geometry coeff
  dsimp only
  rw [Modes.mk.injEq]
  decide +kernel

theorem broad_optimal (hr : InteriorRun r c T) (hb : Band c a b) :
    optimal broad_legal (by norm_num : (0:ℝ) < 3) r f v T hb (5/3) := by
  rw [show (5/3:ℝ) = 1+2/3 by norm_num]
  exact optimum broad_legal f v _ (broad_width le_rfl) hr hb

theorem fine_optimal (hr : InteriorRun r c T) (hb : Band c a b) :
    optimal fine_legal (by norm_num : (0:ℝ) < 5/2) r f v T hb (9/5) := by
  rw [show (9/5:ℝ) = 1+2/(5/2) by norm_num]
  exact optimum fine_legal f v _ (fine_width le_rfl) hr hb

theorem real_optimal (hr : InteriorRun r c T) (hb : Band c a b)
    (fit : (clearance t : ℝ) ≤ p) :
    optimal h hp r f v T hb (globalFloor p) := by
  rw [(global_floor_iff hp).mpr ((strict_limit h).le.trans fit)]
  exact optimum h f v hp fit hr hb

theorem design_spec (q : ℚ) (hq : 0 < (q:ℝ)) (hr : InteriorRun r c T) (hb : Band c a b) :
    (∃ n, design q = some n ∧ ∃ j : legal (trial n),
      optimal j hq r f v T hb (globalFloor q)) ↔ 2/contrast-2 < (q:ℝ) := by
  constructor
  · rintro ⟨n,he,_⟩
    by_contra! hle
    rw [(rejected q).mpr hle] at he
    contradiction
  intro hq'
  obtain ⟨n,he,j,j'⟩ := succeeds hq'
  exact ⟨n,he,j,real_optimal j f v hq hr hb j'⟩

theorem phase_test (q : ℚ) (hq : 0 < (q:ℝ)) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N w,
      0 < N → Relax.Admissible 1 w N → implicitUnit T N ≤ |w N| → ∀ n,
      (∃ s : Survey (CappedView c (q:ℝ) a b) n,
        globalRisk r f c v (q:ℝ) T a b ε N w (fun y => surveyRun y s) (globalFloor q*ε)) ↔
        design q ≠ none ∧ 5 ≤ n := by
  obtain ⟨δ,hδ,hd⟩ := finite_phase f v hq hr hb
  refine ⟨δ,hδ,fun ε hε n w hn hw hs m => ?_⟩
  rw [hd ε hε n w hn hw hs m,ne_eq,rejected,not_le]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_geometry
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.broad_optimal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.fine_optimal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.real_optimal
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.design_spec
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.phase_test
