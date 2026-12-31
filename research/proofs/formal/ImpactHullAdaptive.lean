import ImpactHullEvery

/-! Apply the unpadded branch bound on the local physical family of the five-reading protocol. The actual central trial can be observed with any permitted noise. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull.Acquisition
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

local notation "Sensor" => Design.Channel
variable {T p B : ℝ} {n : ℕ} {x z : Heat} {y w e : Sensor → ℝ}
variable {tree : Survey Sensor n} {Q : Type}


open Coupled
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec) {a b : ℝ}

theorem local_cover {d : Grid} {hp : 0 < p} (hb : Band c a b)
    (ht : Design.performs r f c v hp T a b d tree e B) :
    Covers T p {x | possible r f c v T a b x} e tree B := by
  rintro x ⟨q,g,hq,hx⟩ y hy j
  let w : Case r f c v T := ⟨(q,g),hq⟩
  have he : Design.heatOf f v a b w = x := hx
  have hu := ht w y (by rwa [Design.matched_record f v hp hb,he]) (j.castLE (by decide))
  rwa [Design.first_heat f v hb w d j,he] at hu

theorem adaptive (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n (tree : Survey Sensor n) d e B,
    Design.performs r f c v hp T a b d tree e B → 2*B < δ →
    ∀ y : Sensor → ℝ, (∀ i,
      |y i-Design.response T p (physicalChannels (Atlas.Cylinder.report r f c v T a b)) i| ≤ e i) →
      Required T p (used y tree) := by
  obtain ⟨δ,hδ,hw⟩ := unit_window f v hr hb
  refine ⟨δ,hδ,?_⟩
  intro n tr d e B ht hB y hy
  apply required (local_cover f v hb ht) _ _ hy
  · have hz := hw 0 (by simp) 0 (by simpa using hδ.le)
    simpa using hz
  intro z hz
  exact ⟨δ,by rwa [abs_of_pos hδ],hw z hz δ (abs_of_pos hδ).le⟩


theorem five (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → t ≤ δ → s ≤ δ →
      ∀ e, Design.refined t s ≤ e → e ≤ Design.charge t s →
      IsLeast (Design.market r f c v hp T a b e) (Design.ceiling p t s) ∧
      ∀ d, IsLeast {l | ∃ tree : Survey Sensor l,
        Design.performs r f c v hp T a b d tree e (Design.ceiling p t s)} 5 ∧
      ∀ l (tree : Survey Sensor l),
        Design.performs r f c v hp T a b d tree e (Design.ceiling p t s) →
        ∀ y : Sensor → ℝ, (∀ i,
          |y i-Design.response T p (physicalChannels (Atlas.Cylinder.report r f c v T a b)) i| ≤ e i) →
          Required T p (used y tree) := by
  obtain ⟨A,hA,ha⟩ := Design.five f v hp hr hb
  obtain ⟨D,hD,hd⟩ := adaptive f v hp hr hb
  refine ⟨min A (D/3/(17+2/p)),by positivity,?_⟩
  intro t s ht hs htt hss e he he'
  rw [le_min_iff] at htt hss
  obtain ⟨hl,hm⟩ := ha t s ht hs htt.1 hss.1 e he he'
  have hh : Design.ceiling p t s ≤ D/3 := Design.small hp (by positivity) htt.2 hss.2
  exact ⟨hl,fun d => ⟨(hm d).1,fun l tr h => hd l tr d e _ h (by linarith)⟩⟩

end Kasumi.Impact.Port.Hull.Acquisition
#print axioms Kasumi.Impact.Port.Hull.Acquisition.local_cover
#print axioms Kasumi.Impact.Port.Hull.Acquisition.adaptive
#print axioms Kasumi.Impact.Port.Hull.Acquisition.five
