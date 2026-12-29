import ImpactCylinderRimFactor

/-! Lift any signed objective on eight terms back to the five heat
measurements. Time and iteration errors can cancel part of the drag
sensitivity and are therefore combined before evaluating the error bar. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def evaluateEight (α x : EightVector) := ∑ i, α i * x i

def pullEight (T : ℝ) (N : ℕ) (s : ℝ) (α : EightVector) : Channels :=
  ![α 0,α 1 + α 5 + α 6*timeGain T N + α 7*solveGain T N s,α 2,α 3,α 4]

theorem lift_duality (T : ℝ) (N : ℕ) (s : ℝ) (α : EightVector) (x : Channels) :
    evaluateEight α (liftHeat T N s x) = target (pullEight T N s α) x := by
  simp [evaluateEight,liftHeat,target,pullEight,Fin.sum_univ_succ]
  ring

def solveRisk (p : ℝ) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc) (v : Vec)
    (T a b : ℝ) (N : ℕ) (w : ℕ → ℝ) (α : EightVector) (d : Channels) (F : Channels → ℝ) (R : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : Channels,
    (∀ j, |y j - capture p hp q g c v T a b j| ≤ d j) →
      |F y - evaluateEight α (solveBook q g c v T a b N w)| ≤ R

variable {r c} {p T a b : ℝ} {N : ℕ} {w : ℕ → ℝ}

theorem solved_iff (hp : 0 < p) (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (α : EightVector) (d : Channels) (F : Channels → ℝ) (R : ℝ) :
    solveRisk p hp r f c v T a b N w α d F R ↔
    heatRisk p hp r f c v T a b (pullEight T N (w N) α) d F R := by
  have he (q g) (hq : Alternative r f c v T q g) :
      evaluateEight α (solveBook q g c v T a b N w) =
      target (pullEight T N (w N) α) (physicalChannels (report q g c v T a b)) := by
    have hh := hq.admissible
    rw [(solver_book g v hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _)) hn hw).2,
      lift_duality]
  constructor
  · intro h q g hq y hy
    rw [← he q g hq]
    exact h q g hq y hy
  intro h q g hq y hy
  rw [he q g hq]
  exact h q g hq y hy

theorem solve_minimax (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ (α : EightVector) (d : Channels), 0 ≤ d → (∀ j, d j ≤ δ) →
      let β := pullEight T N (w N) α
      solveRisk p hp r f c v T a b N w α d (target β ∘ recoverHeat p) (noiseCost p β d) ∧
      ∀ F R, solveRisk p hp r f c v T a b N w α d F R → noiseCost p β d ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := heat_minimax f v hp hr hb
  refine ⟨δ,hδ,fun N w hn hw α d h₁ h₂ => ?_⟩
  intro β
  have h := hd β d h₁ h₂
  exact ⟨(solved_iff f v hp hb hn hw α d _ _).mpr h.1,fun F R hF =>
    h.2 F R ((solved_iff f v hp hb hn hw α d F R).mp hF)⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.lift_duality
#print axioms Kasumi.Impact.Atlas.Cylinder.solved_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.solve_minimax
