import ImpactOpticsFinite

/-! The same small error threshold works for all observation grids and the whole family reported at once. No time-step condition is used. -/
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


def OptimalAt (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ) (d : Grid) : Prop :=
  let A := target c v T a b d.m d.n d.j
  IsLeast {B : ℝ | ∃ F, uniform r f c v p T a b ε A F B} (globalFloor p*ε) ∧
  IsLeast {B : ℝ | ∃ F, Port.calibrated r f c v p T a b ε A F B} ((1+2/p)*ε)

def OptimalTogether (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ) : Prop :=
  IsLeast {B : ℝ | ∃ F, Simultaneous r f c v p T a b ε F B} (globalFloor p*ε) ∧
  IsLeast {B : ℝ | ∃ F, Calibrated r f c v p T a b ε F B} ((1+2/p)*ε)

theorem minimax (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ,
      OptimalTogether r f c v p T a b ε ∧ ∀ d, OptimalAt r f c v p T a b ε d := by
  obtain ⟨u,hu,h₀⟩ := lower_all_steps f v hp hr hb
  obtain ⟨z,hz,h₁⟩ := calibrated_lower f v hp hr hb
  refine ⟨min u z,lt_min hu hz,?_⟩
  intro ε he
  have h₅ := simultaneous_long (r:=r) (T:=T) (ε:=ε) f v hp hb
  have h₄ := simultaneous_four (r:=r) (T:=T) (ε:=ε) f v hp hb
  have hlo := h₀ ε ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have hhi := h₁ ε ⟨he.1,he.2.trans (min_le_right _ _)⟩
  have ha (d : Grid) : OptimalAt r f c v p T a b ε d := by
    refine ⟨⟨⟨_,h₅ d⟩,?_⟩,⟨⟨_,h₄ d⟩,?_⟩⟩
    · rintro B ⟨F,hF⟩
      exact hlo d.m d.n d.j d.layers d.steps F B hF
    rintro B ⟨F,hF⟩
    exact hhi d F B hF
  let d : Grid := ⟨1,1,0,Nat.one_pos,Nat.one_pos⟩
  refine ⟨⟨⟨⟨_,h₅⟩,?_⟩,⟨⟨_,h₄⟩,?_⟩⟩,ha⟩
  · rintro B ⟨F,hF⟩
    exact (ha d).1.2 ⟨_,hF d⟩
  rintro B ⟨F,hF⟩
  exact (ha d).2.2 ⟨_,hF d⟩

theorem near (hp : 0 < p) (hb : Band c a b) {K : ℝ} (hK : globalFloor p < K) :
    ∃ n, ∃ hn : Fits n, ∀ ε, Simultaneous r f c v p T a b ε
      (synthesize T ∘ reconstruct v hn hp hb) (K*ε) :=
  choose_five f v hp hb ((max_lt_iff.mp hK).1.le) (max_lt_iff.mp hK).2

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.minimax
#print axioms Kasumi.Impact.Port.Optics.near
