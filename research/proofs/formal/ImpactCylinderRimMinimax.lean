import ImpactCylinderRimExposure

/-! Exact deterministic local minimax risk for every signed functional
of the five heat channels. Competing estimators may be nonlinear. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def heatRisk (p : ℝ) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc)
    (v : Vec) (T a b : ℝ) (w d : Channels) (F : Channels → ℝ) (R : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : Channels,
    (∀ j, |y j - capture p hp q g c v T a b j| ≤ d j) →
      |F y - target w (physicalChannels (report q g c v T a b))| ≤ R

variable {p : ℝ} (hp : 0 < p) {r c} {T a b : ℝ}

theorem risk_upper (hb : Band c a b) (w d : Channels) :
    heatRisk p hp r f c v T a b w d (target w ∘ recoverHeat p) (noiseCost p w d) := by
  intro q g hq y hy
  rw [Function.comp_apply,← target_sub]
  exact noisy_dual g v hp hq.admissible.fixed hb hq.admissible.start
    (hq.admissible.duration.le.trans (min_le_left _ _)) hy w

theorem exact_target (hb : Band c a b) (hr : InteriorRun r c T) (w : Channels) :
    target w (recoverHeat p (capture p hp r f c v T a b)) =
      target w (physicalChannels (report r f c v T a b)) := by
  rw [measured_heats f v hp hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _)),
    heat_inverse _ hp.ne']

theorem heat_minimax (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w d : Channels, 0 ≤ d → (∀ j, d j ≤ δ) →
      heatRisk p hp r f c v T a b w d (target w ∘ recoverHeat p) (noiseCost p w d) ∧
      ∀ F R, heatRisk p hp r f c v T a b w d F R → noiseCost p w d ≤ R := by
  obtain ⟨δ,hδ,hx⟩ := exposure f v hp hr hb
  refine ⟨δ,hδ,fun w d hd hv => ⟨risk_upper f v hp hb w d,?_⟩⟩
  intro F R hF
  let y := capture p hp r f c v T a b
  let z := worstSign p w d
  have h₁ (j : Fin 5) : |(y+z) j - y j| ≤ d j := by
    simp [z,sign_size p w hd]
  have h₂ (j : Fin 5) : |(y-z) j - y j| ≤ d j := by
    simp [z,sign_size p w hd]
  obtain ⟨q,g,hq,hg⟩ := hx (y+z) fun j => (h₁ j).trans (hv j)
  obtain ⟨q',g',hq',hg'⟩ := hx (y-z) fun j => (h₂ j).trans (hv j)
  have ha := hF q g hq y (fun j => by rw [abs_sub_comm,hg]; exact h₁ j)
  have hb' := hF q' g' hq' y (fun j => by rw [abs_sub_comm,hg']; exact h₂ j)
  have he : recoverHeat p (y+z) = recoverHeat p y + recoverHeat p z :=
    map_add (decoderMap p) _ _
  have hz : target w (recoverHeat p z) = noiseCost p w d := worst_exact p w d
  rw [← exact_target g v hp hb hq.admissible w,hg,he,target_add,hz,abs_le] at ha
  rw [← exact_target g' v hp hb hq'.admissible w,hg',recover_sub,target_sub,hz,abs_le] at hb'
  linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.risk_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.exact_target
#print axioms Kasumi.Impact.Atlas.Cylinder.heat_minimax
