import ImpactPortRisk

/-! One noise threshold works simultaneously for every safe mesh and stopping index. Exact risk, four-channel risk with amplitude information and strict finite-attainment threshold. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

theorem joint (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0:ℝ) δ, ∀ m n j, 0 < m → 0 < n →
      Safe (meshStep T n) m n →
        let A := target c v T a b m n j
        IsLeast {B : ℝ | ∃ F, uniform r f c v p T a b ε A F B} (globalFloor p*ε) ∧
        IsLeast {B : ℝ | ∃ F, calibrated r f c v p T a b ε A F B} ((1+2/p)*ε) ∧
        ∀ l, finite r f c v p T a b ε A l (globalFloor p*ε) ↔
          2/contrast-2 < p ∧ 5 ≤ l := by
  obtain ⟨δ,hδ,h⟩ := (band_experiment f v hp hr hb).noisy
  refine ⟨δ,hδ,?_⟩
  intro ε hε m n j hm hn hs A
  obtain ⟨⟨⟨F,hF⟩,h₁⟩,⟨hG,h₂⟩,h₃⟩ := h ε hε n hn
  have fwd := from_control (r:=r) (T:=T) f v hb hm hn j
  have rev := to_control (r:=r) (T:=T) f v hb hm hn j
  have out := accurate_extend hr.start hm hn hs j
  have back := accurate_trim hr.start hn
  refine ⟨⟨⟨_,shift fwd out hF⟩,?_⟩,⟨shift_known fwd out hG,?_⟩,?_⟩
  · rintro B ⟨G,hg⟩
    exact h₁ ⟨_,shift rev back hg⟩
  · intro B hB
    exact h₂ (shift_known rev back hB)
  intro l
  rw [←h₃ l]
  exact ⟨shift_finite rev back,shift_finite fwd out⟩

theorem lower_all_steps (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ m n j, 0 < m → 0 < n →
      ∀ F B, uniform r f c v p T a b ε (target c v T a b m n j) F B →
        globalFloor p*ε ≤ B := by
  obtain ⟨δ,hδ,h⟩ := global_lower f v hp hr hb
  refine ⟨δ,hδ,fun ε hε m n j hm hn F B hF => ?_⟩
  exact h ε hε n (unitStop T n) _ B
    (shift (to_control f v hb hm hn j) (accurate_trim hr.start hn) hF)

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.joint
#print axioms Kasumi.Impact.Port.lower_all_steps
