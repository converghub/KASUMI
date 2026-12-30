import ImpactCylinderRimHistory

/-! A single moving band, a single duration and one normalized drag
solver. All counts and radii below concern the same eight terms. The
first risk class has a global width cap. The second also receives exact
input amplitude and is allowed arbitrary widths away from the seam. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def recoversBook (p T a b : ℝ) (N n : ℕ) :=
  ∃ s : Survey (View c p a b) n, ∀ q g, Alternative r f c v T q g →
    surveyRun (scan q g c p T a b) s = allocation q g c v T a b N

def recoversWithInput (p T a b : ℝ) (N n : ℕ) :=
  ∃ s : ℝ → Survey (View c p a b) n, ∀ q g, Alternative r f c v T q g →
    surveyRun (scan q g c p T a b) (s (amplitude q a b)) = allocation q g c v T a b N

def attainable (p T a b ε : ℝ) (N : ℕ) (R : ℝ) :=
  ∃ F, globalRisk r f c v p T a b ε N (unitStop T N) F R

def attainableWithInput (p T a b ε : ℝ) (N : ℕ) (R : ℝ) :=
  ∃ F, solverRisk r f c v p T a b ε N (unitStop T N) F R

def finiteAttainment (p T a b ε : ℝ) (N n : ℕ) :=
  ∃ s : Survey (CappedView c p a b) n,
    globalRisk r f c v p T a b ε N (unitStop T N) (fun y => surveyRun y s) (globalFloor p*ε)

structure Experiment (p T a b : ℝ) : Prop where
  exactCount : ∀ N, 0 < N → ∀ n,
    (recoversBook r f c v p T a b N n ↔ 5 ≤ n) ∧
    (recoversWithInput r f c v p T a b N n ↔ 4 ≤ n)
  verified : ∃ n, ∀ N ≥ n,
    accepted r f c v T a b N ∧
    ∀ (hp : 0 < p) (hb : Band c a b),
      let x := allocation r f c v T a b N
      let s := unitStop T N N
      x = estimateBook v hp hb T N s (scan r f c p T a b) ∧
      x = knownBook v hp hb T N s (amplitude r a b) (scan r f c p T a b)
  noisy : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ N, 0 < N →
    IsLeast {R | attainable r f c v p T a b ε N R} (globalFloor p*ε) ∧
    IsLeast {R | attainableWithInput r f c v p T a b ε N R} ((1+2/p)*ε) ∧
    ∀ n, finiteAttainment r f c v p T a b ε N n ↔ 2/contrast-2 < p ∧ 5 ≤ n

variable {r c} {T p a b : ℝ}

theorem band_experiment (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    Experiment r f c v p T a b := by
  constructor
  · intro N hN n
    have hw := (normalized_stop hr.start hN).1
    simpa only [recoversBook,recoversWithInput,stopped_book] using
      And.intro (survey_five f v hp hr hb hN hw n) (survey_four f v hp hr hb hN hw n)
  · obtain ⟨n,h⟩ := stopped_certified f v hp hr hb
    refine ⟨n,fun N hN => ?_⟩
    obtain ⟨ha,h₁,h₂,_⟩ := h N hN
    exact ⟨ha,fun _ _ => ⟨h₁,h₂⟩⟩
  obtain ⟨u,hu,h₁⟩ := capped_minimax f v hp hr hb
  obtain ⟨s,hs,h₂⟩ := optimal_four f v hp hr hb
  obtain ⟨t,ht,h₃⟩ := finite_phase f v hp hr hb
  refine ⟨min u (min s t),lt_min hu (lt_min hs ht),?_⟩
  intro ε hε N hN
  obtain ⟨hw,hl⟩ := normalized_stop hr.start hN
  obtain ⟨hU,hS,hT⟩ := (show ε < u ∧ ε < s ∧ ε < t by simpa only [lt_min_iff] using hε.2)
  obtain ⟨ha,hb'⟩ := h₁ ε ⟨hε.1.le,hU.le⟩ N _ hN hw hl
  obtain ⟨hc,hd⟩ := h₂ ε ⟨hε.1.le,hS.le⟩ N _ hN hw
  exact ⟨⟨⟨_,ha⟩,fun R ⟨F,h⟩ => hb' F R h⟩,⟨⟨_,hc⟩,fun R ⟨F,h⟩ => hd F R h⟩,
    h₃ ε ⟨hε.1,hT⟩ N _ hN hw hl⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.band_experiment
