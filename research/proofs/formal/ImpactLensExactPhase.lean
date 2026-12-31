import ImpactLensExactCountable
import ImpactLensExactUpper
import ImpactLensExactObstruction

/-! Full sharp attainment phase for arbitrary normalized admissible solvers. The contractive-history result is the unit-penalty case. Noise windows are independent of step count, history and survey. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

theorem all_paths (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
      globalRisk r f c v p T a b ε N w (limitBook v hp hb T N (w N))
        (demand p (penalty T N (w N))*ε) ∧
      ∀ F R, globalRisk r f c v p T a b ε N w F R → demand p (penalty T N (w N))*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := countable_lower f v hp hr hb
  exact ⟨δ,hδ,fun ε hε N w hn hw =>
    ⟨countable_upper f v hp hb hε.1 hn hw,hd ε hε N w hn hw⟩⟩

theorem equipped (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (fit : (clearance t : ℝ) ≤ aperture p (penalty T N (w N))) :
    globalRisk r f c v p T a b ε N w
      (fun y => surveyRun y (instrument h v hp hb T N (w N))) (demand p (penalty T N (w N))*ε) := by
  rw [←priced h hp (unit_le T N (w N)) fit]
  exact survey_bound h f v hp hb hn hw

theorem finite_all_paths (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N → ∀ n,
      (∃ s : Survey (CappedView c p a b) n, globalRisk r f c v p T a b ε N w
        (fun y => surveyRun y s) (demand p (penalty T N (w N))*ε)) ↔
        2/contrast-2 < aperture p (penalty T N (w N)) ∧ 5 ≤ n := by
  obtain ⟨u,hu,hg⟩ := finite_gap f v hp hr hb
  obtain ⟨z,hz,hd⟩ := insufficient f v hp hr hb
  refine ⟨min u z,lt_min hu hz,fun e he n w hn hw m => ?_⟩
  constructor
  · rintro ⟨s,hF⟩
    have hk := hg e ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ n w hn hw m s _ hF
    have hj := (mul_lt_mul_iff_of_pos_right he.1).mp hk
    rw [demand_eq hp (unit_le T n (w n))] at hj
    exact ⟨(threshold_shift hp (penalty_pos T n (w n))).mp
      ((lt_max_iff.mp hj).resolve_right (lt_irrefl _)),
      hd e ⟨he.1,he.2.trans_le (min_le_right _ _)⟩ n w hn hw m s hF⟩
  rintro ⟨hl,hm⟩
  obtain ⟨i,j,hj⟩ := (search_limit _ hl).exists
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨extendSurvey (position j v hp hb 0) l (instrument j v hp hb T n (w n)),?_⟩
  intro q g hq y hy
  dsimp only
  rw [extended_run]
  exact equipped j f v hp hb hn hw hj.le q g hq y hy

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.all_paths
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.equipped
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.finite_all_paths
