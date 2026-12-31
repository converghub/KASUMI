import ImpactLensExactPhysical
import ImpactCylinderRimGlobal

/-! A static five-view survey using one frame and the full band. Competing estimators may have all capped views, unrestricted computation and a different frame for every query. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def position (h : legal t) (v : Vec) (hp : 0 < p) (hb : Band c a b)
    (i : Fin 5) : CappedView c p a b :=
  ⟨⟨layout (shape h) hp i,v,a,b,hb,le_rfl,capped (shape h) hp i 1⟩,capped (shape h) hp i⟩

def instrument (h : legal t) (v : Vec) (hp : 0 < p) (hb : Band c a b)
    (T : ℝ) (N : ℕ) (s : ℝ) : Survey (CappedView c p a b) 5 :=
  staticSurvey (position h v hp hb) (recover t p T N s)

theorem reliable (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (hs : implicitUnit T N ≤ |w N|) :
    globalRisk r f c v p T a b ε N w
      (fun y => surveyRun y (instrument h v hp hb T N (w N)))
      (amplification (modes (shape h)) p*ε) := by
  intro q g hq y hy
  dsimp only
  rw [instrument,static_run]
  have hh := hq.admissible
  exact controlled h g v hp hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _))
    hn hw hs (y ∘ position h v hp hb) (fun i => hy (position h v hp hb i))

theorem optimum (hfit : (clearance t : ℝ) ≤ p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w,
      0 < N → Relax.Admissible 1 w N → implicitUnit T N ≤ |w N| →
      globalRisk r f c v p T a b ε N w
        (fun y => surveyRun y (instrument h v hp hb T N (w N))) ((1+2/p)*ε) ∧
      ∀ F R, globalRisk r f c v p T a b ε N w F R → (1+2/p)*ε ≤ R := by
  obtain ⟨δ,hδ,hL⟩ := global_lower f v hp hr hb
  refine ⟨δ,hδ,fun u hu n w hn hw hs => ⟨?_,?_⟩⟩
  · rw [← (shape_ceiling h hp).mpr hfit]
    exact reliable h f v hp hb hn hw hs
  exact fun F R hF => (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1).trans
    (hL u hu n w F R hF)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.reliable
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.optimum
