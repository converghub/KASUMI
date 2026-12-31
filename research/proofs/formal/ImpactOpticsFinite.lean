import ImpactOpticsDimension

/-! The adaptation and count thresholds hold for every grid, including coarse one-step runs. The finite optimizers use one fixed nonadaptive layout, also independent of the noise level. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

open Design (Grid)
open Filter


theorem choose_five (hp : 0 < p) (hb : Band c a b) {K : ℝ}
    (hs : 1+2/p ≤ K) (hk : dragFloor p < K) :
    ∃ n, ∃ hn : Fits n, ∀ ε,
      Simultaneous r f c v p T a b ε (synthesize T ∘ reconstruct v hn hp hb) (K*ε) := by
  have hu : p+2 ≤ K*p := by
    rw [←div_le_iff₀ hp,add_div,div_self hp.ne']
    exact hs
  have hR : 2/contrast < K*p := by
    rw [←div_lt_iff₀ hp,div_div,mul_comm contrast]
    exact hk
  obtain ⟨n,hn,hg⟩ := (eventually_fits.and (eventually_safe hR)).exists
  refine ⟨n,hn,fun ε => ?_⟩
  simpa only [max_eq_right hu,mul_div_cancel_right₀ _ hp.ne'] using
    simultaneous_five (r:=r) (T:=T) (ε:=ε) f v hp hb hn hg

theorem sharp_five (hp : 0 < p) (hb : Band c a b) (hl : 2/contrast-2 < p) (h : 5 ≤ l)
    (d : Grid) : finite r f c v p T a b ε (target c v T a b d.m d.n d.j) l (globalFloor p*ε) := by
  have hw := (width_threshold hp).mpr hl
  obtain ⟨n,hn,hs⟩ := choose_five (r:=r) (T:=T) f v hp hb (le_max_left _ (dragFloor p))
    (hw.trans_le (le_max_left _ _))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  let F := fun y => synthesize T (recoverHeat (adjusted (original n) (addon n) p) p y) d
  refine ⟨extendSurvey (view v hn hp hb 0) k (staticSurvey (view v hn hp hb) F),?_⟩
  intro q g hq y hy i
  dsimp only
  rw [extended_run,static_run]
  exact hs ε d q g hq y hy i

theorem sharp_four (hp : 0 < p) (hb : Band c a b) (h : 4 ≤ l) (d : Grid) :
    finiteKnown r f c v p T a b ε d l ((1+2/p)*ε) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  let F := fun u y => synthesize T (fixedHeat p (dissipated T*u^2) y) d
  refine ⟨fun u => extendSurvey (fourth v hp hb 0) k (staticSurvey (fourth v hp hb) (F u)),?_⟩
  intro q g hq y hy i
  dsimp only
  rw [extended_run,static_run]
  exact simultaneous_four f v hp hb d q g hq y hy i

theorem phase (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ d : Grid, ∀ l,
      (finite r f c v p T a b ε (target c v T a b d.m d.n d.j) l (globalFloor p*ε) ↔
        2/contrast-2 < p ∧ 5 ≤ l) ∧
      (finiteKnown r f c v p T a b ε d l ((1+2/p)*ε) ↔ 4 ≤ l) := by
  obtain ⟨u,hu,hs⟩ := (band_experiment f v hp hr hb).noisy
  obtain ⟨z,hz,hg⟩ := known_dimension f v hp hr hb
  have hk : 0 < 1+2/p := by positivity
  refine ⟨min u (z/(1+2/p)),lt_min hu (div_pos hz hk),?_⟩
  intro ε he d l
  have h := (hs ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ d.n d.steps).2.2 l
  refine ⟨⟨fun hF => h.mp ?_,fun hl => sharp_five f v hp hb hl.1 hl.2 d⟩,
    ⟨?_,fun hl => sharp_four f v hp hb hl d⟩⟩
  · exact shift_finite (to_control f v hb d.layers d.steps d.j) (accurate_trim hr.start d.steps) hF
  intro hF
  by_contra! hl
  have hx := hg ε he.1.le d l _ hl hF
  have ht := (lt_div_iff₀ hk).mp (he.2.trans_le (min_le_right _ _))
  linarith only [hx,ht]

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.choose_five
#print axioms Kasumi.Impact.Port.Optics.sharp_five
#print axioms Kasumi.Impact.Port.Optics.sharp_four
#print axioms Kasumi.Impact.Port.Optics.phase
