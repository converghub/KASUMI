import ImpactOpticsChecks
import ImpactCylinderRim

/-! Three competing ways to instrument one experiment, plus the condition under which the signed total can hide three strict errors. The geometry travels in a Galilean frame. -/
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


def perGrid (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) (d : Grid) : Prop :=
  let u := amplitude r a b
  let h := meshStep T d.n
  let z := numerical u (mesh d.m (strength r a b)) r.d.ν r.d.k T h (approx u h d.j)
  (∑ i, Port.budget r f c v T a b d.m d.n d.j i) =
    Balance.reading z d.n (report r f c v T a b) ∧
  (zero_total r f c v T a b d.m d.n d.j ↔ 0 < net h d.n d.j) ∧
  (2 ≤ d.j → zero_total r f c v T a b d.m d.n d.j) ∧
  (0 < d.j → ∃ δ : ℝ, 0 < δ ∧ ∀ w : Port.Triple, 0 ≤ w → (∀ i, w i ≤ δ) → ∀ B,
    (∃ F, risk (increments (r:=r) (c:=c) (T:=T) f v a b d.m d.n d.j)
      (errors f v a b d.m d.n d.j) w F B) ↔
      ∀ i, cost (rows h d.n d.j i) w ≤ B i)

theorem per_grid (hr : InteriorRun r c T) (hb : Band c a b) (d : Grid) :
    perGrid r f c v T a b d := by
  have hz := criterion f v hr hb d.layers d.steps d.j
  exact ⟨band_sum f v hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _))
    d.layers d.steps d.j,hz,fun h => hz.mpr
      (two_suffice (div_pos hr.start (Nat.cast_pos.mpr d.steps)) d.steps h),
    optimal_three f v hr hb d.layers d.steps⟩

def Study (r : Rig) (f : Profile) (c : Arc) (v : Vec) (hp : 0 < p) (T a b : ℝ) : Prop :=
  (∀ d, perGrid r f c v T a b d) ∧
  ∃ δ : ℝ, 0 < δ ∧
  (∀ ε ∈ Icc (0:ℝ) δ, OptimalTogether r f c v p T a b ε ∧
    ∀ d, OptimalAt r f c v p T a b ε d) ∧
  (∀ ε ∈ Ioo (0:ℝ) δ, ∀ d : Grid, ∀ l,
    (finite r f c v p T a b ε (target c v T a b d.m d.n d.j) l (globalFloor p*ε) ↔
      2/contrast-2 < p ∧ 5 ≤ l) ∧
    (finiteKnown r f c v p T a b ε d l ((1+2/p)*ε) ↔ 4 ≤ l)) ∧
  (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t ≤ δ → s ≤ δ →
    ∀ e, Design.refined t s ≤ e → e ≤ Design.charge t s →
    IsLeast (Design.market r f c v hp T a b e) (Design.ceiling p t s) ∧
    ∀ d, IsLeast {l | ∃ tree : Survey Design.Channel l,
      Design.performs r f c v hp T a b d tree e (Design.ceiling p t s)} 5)

theorem comparison (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    Study r f c v hp T a b := by
  obtain ⟨u,hu,hm⟩ := minimax f v hp hr hb
  obtain ⟨w,hw,hc⟩ := phase f v hp hr hb
  obtain ⟨z,hz,hf⟩ := Design.five f v hp hr hb
  refine ⟨per_grid f v hr hb,min u (min w z),lt_min hu (lt_min hw hz),?_,?_,?_⟩
  · exact fun ε h => hm ε ⟨h.1,h.2.trans (min_le_left _ _)⟩
  · exact fun ε h => hc ε ⟨h.1,h.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  intro t s ht hs htt hss e he he'
  have hl := (min_le_right u (min w z)).trans (min_le_right _ _)
  have h := hf t s ht hs (htt.trans hl) (hss.trans hl) e he he'
  exact ⟨h.1,fun d => (h.2 d).1⟩

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.per_grid
#print axioms Kasumi.Impact.Port.Optics.comparison
