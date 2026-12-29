import ImpactCylinderRimDimension

/-! Exact finite versus countable attainment. For every width budget,
five finite queries approach the sharp joint risk arbitrarily closely.
Attaining it at positive noise is possible in finitely many queries
precisely past a strict threshold, and then five are necessary. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p k T a b ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

def finiteDevice (hp : 0 < p) (hb : Band c a b) (m : ℕ) (T : ℝ) (N : ℕ) (s : ℝ) :=
  staticSurvey (sampledView v hp hb m) fun y =>
    liftHeat T N s (Function.invFun (lensDesign c (cutDesign hp m)) y)

theorem finite_survey (hp : 0 < p) (hb : Band c a b) (hk : dragFloor p < k)
    (hN : 0 < N) (hw : Relax.Admissible 1 w N) (hs : implicitUnit T N ≤ |w N|) (n : ℕ)
    (hn : 5 ≤ n) :
    ∃ s : Survey (CappedView c p a b) n, ∀ ε,
      globalRisk r f c v p T a b ε N w (fun y => surveyRun y s) (max (1+2/p) k*ε) := by
  obtain ⟨m,hm,_⟩ := (finite_design hp c hk).exists
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨extendSurvey (sampledView v hp hb m 0) l (finiteDevice v hp hb m T N (w N)),?_⟩
  intro ε q g hq y hy
  dsimp only
  rw [extended_run,finiteDevice,static_run]
  exact finite_upper f v hp hb hk hm hN hw hs q g hq y hy

theorem arbitrarily_close (hp : 0 < p) (hb : Band c a b)
    (hN : 0 < N) (hw : Relax.Admissible 1 w N) (hs : implicitUnit T N ≤ |w N|)
    {K : ℝ} (hK : globalFloor p < K) :
    ∃ s : Survey (CappedView c p a b) 5, ∀ ε,
      globalRisk r f c v p T a b ε N w (fun y => surveyRun y s) (K*ε) := by
  have hk := (max_lt_iff.mp hK).2
  simpa only [max_eq_right (max_lt_iff.mp hK).1.le] using
    finite_survey (r:=r) f v hp hb hk hN hw hs 5 le_rfl

theorem finite_phase (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N w,
      0 < N → Relax.Admissible 1 w N → implicitUnit T N ≤ |w N| → ∀ n,
      (∃ s : Survey (CappedView c p a b) n,
        globalRisk r f c v p T a b ε N w (fun y => surveyRun y s) (globalFloor p*ε)) ↔
        2/contrast-2 < p ∧ 5 ≤ n := by
  obtain ⟨u,hu,hg⟩ := adaptive_gap f v hp hr hb
  obtain ⟨z,hz,hd⟩ := dimension_gap f v hp hr hb
  have hF : 0 < globalFloor p := (drag_floor_pos hp).trans_le (le_max_right _ _)
  refine ⟨min u (z/globalFloor p),lt_min hu (div_pos hz hF),?_⟩
  intro e he n w hn hw hs m
  constructor
  · rintro ⟨s,h⟩
    have hL := hg e ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ n w m s _ h
    have hU := (lt_div_iff₀ hF).mp (he.2.trans_le (min_le_right _ _))
    have h' := (mul_lt_mul_iff_of_pos_right he.1).mp hL
    refine ⟨(width_threshold hp).mp ?_,?_⟩
    · exact (lt_max_iff.mp h').resolve_right (lt_irrefl _)
    by_contra! hm
    have h₀ := hd e he.1.le n w m s _ hm h
    linarith
  rintro ⟨hl,hm⟩
  have hk := (width_threshold hp).mpr hl
  obtain ⟨s,h⟩ := finite_survey (r:=r) f v hp hb hk hn hw hs m hm
  refine ⟨s,?_⟩
  simpa only [globalFloor,max_eq_left hk.le,max_self] using h e

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.finite_survey
#print axioms Kasumi.Impact.Atlas.Cylinder.arbitrarily_close
#print axioms Kasumi.Impact.Atlas.Cylinder.finite_phase
