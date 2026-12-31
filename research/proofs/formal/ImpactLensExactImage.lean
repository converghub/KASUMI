import ImpactLensExactOpen

/-! The full feasible ledger at a fixed reading. An arbitrary joint set can constrain both the five sensor errors and eight additive ledger corrections, including cross-correlations. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

abbrev Perturbation := Channels × EightVector

def compatible (h : legal t) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc)
    (v : Vec) (T a b : ℝ) (N : ℕ) (w : ℕ → ℝ) (y : Channels) (D : Set Perturbation) :
    Set EightVector :=
  {x | ∃ q g, Alternative r f c v T q g ∧ ∃ e ∈ D,
    readings h hp q g c v T a b + e.1 = y ∧ solveBook q g c v T a b N w + e.2 = x}

def predicted (t : Template) (p T : ℝ) (N : ℕ) (s : ℝ) (y : Channels)
    (e : Perturbation) : EightVector :=
  transfer t p T N s y - transfer t p T N s e.1 + e.2

theorem possible_images (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (y : Channels) (D : Set Perturbation) :
    compatible h hp r f c v T a b N w y D ⊆ predicted t p T N (w N) y '' D := by
  rintro x ⟨q,g,hq,e,he,hy,rfl⟩
  refine ⟨e,he,?_⟩
  rw [predicted,←hy,map_add,add_sub_cancel_right]
  have hj := hq.admissible
  exact congrArg (· + e.2) (exact_eight h g v hp hj.fixed hb hj.start
    (hj.duration.le.trans (min_le_left _ _)) hn hw)

theorem exact_images (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ (y : Channels) (D : Set Perturbation),
      (∀ e ∈ D, dist (y-e.1) (readings h hp r f c v T a b) ≤ δ) →
      compatible h hp r f c v T a b N w y D = predicted t p T N (w N) y '' D := by
  obtain ⟨δ,hδ,ha⟩ := neighbourhood h f v hp hr hb
  refine ⟨δ,hδ,fun n w hn hw y D hd => le_antisymm
    (possible_images h f v hp hb hn hw y D) ?_⟩
  rintro _ ⟨e,he,rfl⟩
  obtain ⟨q,g,hq,hy⟩ := ha (y-e.1) (hd e he)
  have hj := hq.admissible
  refine ⟨q,g,hq,e,he,(eq_sub_iff_add_eq.mp hy),?_⟩
  rw [predicted,←map_sub,←hy]
  exact congrArg (· + e.2) (exact_eight h g v hp hj.fixed hb hj.start
    (hj.duration.le.trans (min_le_left _ _)) hn hw).symm

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.possible_images
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.exact_images
