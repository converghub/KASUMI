import ImpactLensExactBox

/-! Exact local minimax for the chosen five sensors at any width. The result compares against every estimator on these readings, and the physical lower bound is simultaneous in the eight component tolerances. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def boxRisk (h : legal t) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc)
    (v : Vec) (T a b : ℝ) (N : ℕ) (w : ℕ → ℝ) (d : Channels)
    (F : Channels → EightVector) (R : EightVector) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : Channels,
    (∀ j, |y j-readings h hp q g c v T a b j| ≤ d j) →
      ∀ i, |F y i-solveBook q g c v T a b N w i| ≤ R i

theorem sharp_upper (hb : Band c a b) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    (d : Channels) :
    boxRisk h hp r f c v T a b N w d (recover t p T N (w N)) (margin t p T N (w N) d) := by
  intro q g hq y hy
  have hj := hq.admissible
  exact physical_box h g v hp hj.fixed hb hj.start (hj.duration.le.trans (min_le_left _ _)) hn hw hy

theorem sharp_lower (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ d : Channels, 0 ≤ d → (∀ j, d j ≤ δ) →
      ∀ F R, boxRisk h hp r f c v T a b N w d F R → margin t p T N (w N) d ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := neighbourhood h f v hp hr hb
  refine ⟨δ,hδ,fun n w hn hw d hu hk F R hF i => ?_⟩
  let y := readings h hp r f c v T a b
  let M := transfer t p T n (w n)
  have h₀ (e : Channels) (he : ∀ j, |e j| = d j) :
      |F y i-(M y i+M e i)| ≤ R i := by
    have hx : dist (y+e) y ≤ δ := by
      refine (dist_pi_le_iff hδ.le).mpr fun j => ?_
      rw [Real.dist_eq,Pi.add_apply,add_sub_cancel_left,he]
      exact hk j
    obtain ⟨q,g,hq,hg⟩ := hd _ hx
    have hj := hq.admissible
    have hy (j) : |y j-readings h hp q g c v T a b j| ≤ d j := by
      rw [hg,Pi.add_apply,sub_add_cancel_left,abs_neg,he]
    have heq : solveBook q g c v T a b n w = M (y+e) := by
      rw [←hg]
      exact (exact_eight h g v hp hj.fixed hb hj.start (hj.duration.le.trans (min_le_left _ _)) hn hw).symm
    have hh := hF q g hq y hy i
    rwa [heq,map_add,Pi.add_apply] at hh
  obtain ⟨e,he,hm⟩ := margin_exact hp t T n (w n) hu i
  have h₁ := abs_le.mp (h₀ e he)
  have h₂ := abs_le.mp (h₀ (-e) (fun j => by rw [Pi.neg_apply,abs_neg,he]))
  rw [map_neg,Pi.neg_apply] at h₂
  rw [←hm]
  change |M e i| ≤ R i
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem sharp_box (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ d : Channels, 0 ≤ d → (∀ j, d j ≤ δ) → ∀ R,
      (∃ F, boxRisk h hp r f c v T a b N w d F R) ↔ margin t p T N (w N) d ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := sharp_lower h f v hp hr hb
  refine ⟨δ,hδ,fun n w hn hw d hu hk R => ?_⟩
  constructor
  · rintro ⟨F,hF⟩
    exact hd n w hn hw d hu hk F R hF
  intro hs
  exact ⟨recover t p T n (w n),fun q g hq y hy i =>
    (sharp_upper h f v hp hb hn hw d q g hq y hy i).trans (hs i)⟩

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.sharp_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.sharp_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.sharp_box
