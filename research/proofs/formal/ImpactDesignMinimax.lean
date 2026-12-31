import ImpactDesignTwins

/-! The optimal price is the same for the five scheduled readings and the complete countable set. The lower bound survives an inverse-square allowance on every numerical output. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

variable {t s : ℝ} {x : Heat} {e : Channel → ℝ}

def firstGrid : Grid := ⟨1,1,0,by decide,by decide⟩

theorem pair_bound (hp : 0 < p) (hb : Band c a b) (he : refined t s ≤ e)
    (h₁ : indistinct (r:=r) (c:=c) (T:=T) f v hp a b t s x (x+extreme p t s))
    (h₂ : indistinct (r:=r) (c:=c) (T:=T) f v hp a b t s x (x-extreme p t s))
    {F} (h : good (r:=r) (c:=c) (T:=T) f v (record f v hp a b) e a b F B) :
    ceiling p t s ≤ B := by
  obtain ⟨w,hw,hw'⟩ := h₁
  obtain ⟨u,hu,hu'⟩ := h₂
  have hPlus := h w (center T p x) (fun i => (hw' i).le.trans (he i)) firstGrid
  have hMinus := h u (center T p x) (fun i => (hu' i).le.trans (he i)) firstGrid
  rw [matched_full f v hb,hw] at hPlus
  rw [matched_full f v hb,hu] at hMinus
  let y := F (center T p x) firstGrid
  have h₀ : |y 0-(x 0+(t+2*t/p))| ≤ B := hPlus 0
  have h₄ : |y 4-(x 4+ -(2*t/p+16*s))| ≤ B := hPlus 4
  have k₀ : |y 0-(x 0-(t+2*t/p))| ≤ B := hMinus 0
  have k₄ : |y 4-(x 4- -(2*t/p+16*s))| ≤ B := hMinus 4
  rw [abs_le] at h₀ h₄ k₀ k₄
  exact max_le (by linarith only [h₀.1,k₀.2]) (by linarith only [h₄.2,k₄.1])

def market (r : Rig) (f : Profile) (c : Arc) (v : Vec) (hp : 0 < p) (T a b : ℝ)
    (e : Channel → ℝ) : Set ℝ :=
  {B | ∃ F, good (r:=r) (c:=c) (T:=T) f v (record f v hp a b) e a b F B}

def sampledMarket (r : Rig) (f : Profile) (c : Arc) (v : Vec) (hp : 0 < p) (T a b : ℝ)
    (e : Channel → ℝ) : Set ℝ :=
  {B | ∃ F, good (r:=r) (c:=c) (T:=T) f v (fun w => record f v hp a b w ∘ plan T)
    (e ∘ plan T) a b F B}

theorem includes (hp : 0 < p) (e : Channel → ℝ) :
    sampledMarket r f c v hp T a b e ⊆ market r f c v hp T a b e := by
  rintro B ⟨F,h⟩
  exact ⟨fun y => F (y ∘ plan T),fun w y hy => h w _ (fun i => hy (plan T i))⟩

theorem minimax (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t ≤ δ → s ≤ δ →
      ∀ e, refined t s ≤ e → e ≤ charge t s →
      IsLeast (sampledMarket r f c v hp T a b e) (ceiling p t s) ∧
      IsLeast (market r f c v hp T a b e) (ceiling p t s) := by
  obtain ⟨δ,hδ,hd⟩ := twins f v hp hr hb
  refine ⟨δ,hδ,fun t s ht hs htt hss e he he' => ?_⟩
  obtain ⟨h₁,h₂⟩ := hd t s ht hs htt hss
  have hu : ceiling p t s ∈ sampledMarket r f c v hp T a b e :=
    ⟨result T p,fun w y hy => finite_upper f v hp hb ht hs w y
      (fun i => (hy i).trans (he' (plan T i)))⟩
  have hl : ceiling p t s ∈ lowerBounds (market r f c v hp T a b e) := by
    rintro B ⟨F,h⟩
    exact pair_bound f v hp hb he h₁ h₂ h
  exact ⟨⟨hu,fun _ h => hl (includes f v hp e h)⟩,includes f v hp e hu,hl⟩

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.pair_bound
#print axioms Kasumi.Impact.Port.Design.includes
#print axioms Kasumi.Impact.Port.Design.minimax
