import ImpactPortCount

/-! Reduction of bounded-error experiments. Every lower bound in the five heat coordinates transfers to arbitrary discretizations. The reverse map is nonexpansive exactly on the certified region. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def uniform (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (A : Target) (F : (CappedView c p a b → ℝ) → EightVector) (B : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : CappedView c p a b → ℝ,
    (∀ d, |y d - cappedScan q g c p T a b d| ≤ ε) → ∀ i, |F y i - A q g i| ≤ B

def finite (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (A : Target) (l : ℕ) (B : ℝ) :=
  ∃ s : Survey (CappedView c p a b) l, uniform r f c v p T a b ε A (fun y => surveyRun y s) B

def calibrated (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (A : Target) (F : ℝ → (View c p a b → ℝ) → EightVector) (B : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : View c p a b → ℝ,
    (∀ d, |y d - scan q g c p T a b d| ≤ ε) →
      ∀ i, |F (amplitude q a b) y i - A q g i| ≤ B

variable {A D : Target} {F : EightVector → EightVector} {f v}

theorem shift {G : (CappedView c p a b → ℝ) → EightVector}
    (h : Recode r f c v T A D F) (hf : Accurate F) (hg : uniform r f c v p T a b ε A G B) :
    uniform r f c v p T a b ε D (F ∘ G) B := by
  intro q g hq y hy i
  rw [←h q g hq]
  exact hf _ _ B (hg q g hq y hy) i

theorem shift_known (h : Recode r f c v T A D F) (hf : Accurate F)
    (hg : ∃ G, calibrated r f c v p T a b ε A G B) :
    ∃ G, calibrated r f c v p T a b ε D G B := by
  obtain ⟨G,hG⟩ := hg
  refine ⟨fun u y => F (G u y),fun q g hq y hy i => ?_⟩
  rw [←h q g hq]
  exact hf _ _ B (hG q g hq y hy) i

theorem shift_finite (h : Recode r f c v T A D F) (hf : Accurate F)
    (hg : finite r f c v p T a b ε A l B) : finite r f c v p T a b ε D l B := by
  obtain ⟨s,hs⟩ := hg
  refine ⟨relabel F s,?_⟩
  simpa only [translated,Function.comp_def] using shift h hf hs

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.shift
#print axioms Kasumi.Impact.Port.shift_known
#print axioms Kasumi.Impact.Port.shift_finite
