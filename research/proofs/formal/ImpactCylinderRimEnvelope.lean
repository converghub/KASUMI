import ImpactCylinderRimAsymptotic

/-! All-capped observation model with no amplitude information.
The ideal bound can be attained using countably many physical views.
No convergence or independence is assumed for their errors. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Topology

abbrev CappedView (c : Arc) (p a b : ℝ) := {d : View c p a b // withinCap p d.chamber}

def cappedScan (r : Rig) (f : Profile) (c : Arc) (p T a b : ℝ) (d : CappedView c p a b) :=
  scan r f c p T a b d.val

def globalRisk (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ) (N : ℕ)
    (w : ℕ → ℝ) (F : (CappedView c p a b → ℝ) → EightVector) (R : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : CappedView c p a b → ℝ,
    (∀ d, |y d - cappedScan q g c p T a b d| ≤ ε) →
      ∀ i, |F y i - solveBook q g c v T a b N w i| ≤ R

variable {r c} {p T a b ε : ℝ}

def sampledView (hp : 0 < p) (hb : Band c a b) (n : ℕ) (j : Fin 5) : CappedView c p a b :=
  ⟨⟨cutDesign hp n j,v,a,b,hb,le_rfl,design_cap hp n j 1⟩,design_cap hp n j⟩

def limitSignal (hp : 0 < p) (hb : Band c a b) (y : CappedView c p a b → ℝ) : Channels :=
  fun j => limsup (fun n => y (sampledView v hp hb n j)) atTop

theorem limsup_accuracy {x y : ℕ → ℝ} {u : ℝ} (hx : Tendsto x atTop (𝓝 u))
    (hy : ∀ n, |y n - x n| ≤ ε) : |limsup y atTop-u| ≤ ε := by
  have hl : (fun n => x n-ε) ≤ᶠ[atTop] y := Eventually.of_forall fun n => by
    change x n - ε ≤ y n
    linarith only [(abs_le.mp (hy n)).1]
  have hu : y ≤ᶠ[atTop] (fun n => x n+ε) := Eventually.of_forall fun n => by
    change y n ≤ x n + ε
    linarith only [(abs_le.mp (hy n)).2]
  have h₁ := hx.sub_const ε
  have h₂ := hx.add_const ε
  have hh := limsup_le_limsup hl h₁.isCoboundedUnder_le (h₂.isBoundedUnder_le.mono_le hu)
  have ht := limsup_le_limsup hu (h₁.isBoundedUnder_ge.mono_ge hl).isCoboundedUnder_le
    h₂.isBoundedUnder_le
  rw [h₁.limsup_eq] at hh
  rw [h₂.limsup_eq] at ht
  rw [abs_le]
  constructor <;> linarith

theorem sampled_law (hp : 0 < p) (hb : Band c a b) (hr : InteriorRun r c T)
    (n : ℕ) (j : Fin 5) :
    cappedScan r f c p T a b (sampledView v hp hb n j) =
      lensDesign c (cutDesign hp n) (physicalChannels (report r f c v T a b)) j := by
  change thermalRead (cutDesign hp n j) r f c v T a b = _
  rw [shape_response f v _ hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _))]
  rfl

theorem limit_error (hp : 0 < p) (hb : Band c a b) (hr : InteriorRun r c T)
    {y : CappedView c p a b → ℝ} (hy : ∀ d, |y d - cappedScan r f c p T a b d| ≤ ε) (j : Fin 5) :
    |limitSignal v hp hb y j - idealSignal p (physicalChannels (report r f c v T a b)) j| ≤ ε := by
  apply limsup_accuracy (ideal_limit c hp _ _)
  intro n
  rw [← sampled_law f v hp hb hr]
  exact hy _

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.limsup_accuracy
#print axioms Kasumi.Impact.Atlas.Cylinder.sampled_law
#print axioms Kasumi.Impact.Atlas.Cylinder.limit_error
