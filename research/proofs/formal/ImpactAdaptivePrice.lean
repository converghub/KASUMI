import ImpactAdaptiveMixed

/-! An all-noise lower bound on two physical terms. On exact answers, even a small excess over the optimal risk limits bias at each sufficiently interior experiment. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
open Atlas.Realization (Admissible Tail)
open Design (Grid)
local notation "Channel" => Design.Channel
variable {T p a B t s : ℝ} {x v : Heat} {d : Grid} {n : ℕ} {R : EightVector}
variable {e y : Channel → ℝ} {tree : Survey Channel n}

open Coupled Atlas
open Crossing (Profile)
open Rail (Rig)
open Hull (Setting Trial)
open Realization (anchor Calibration visible all_integrals)
variable {S : Setting} {g : Profile} {r : Rig} {hp : 0 < p}


theorem entry (h : Guards S T hp d e tree B) (he : Design.refined t s ≤ e)
    (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hr : Room (goals T d) (realizable S T) x a) (ha : 0 < a) (hb : B < a)
    (i : Fin 5) :
    |Design.extreme p t s i| +
      |surveyRun (Design.response T p x) tree (i.castLE (by decide)) - x i| ≤ B := by
  have hi : Invisible (Design.scalar T p) e (used (Design.response T p x) tree)
      (Design.extreme p t s) := fun j _ =>
    (Design.saturation hp T ht hs j).le.trans (he j)
  have hh := exact_trade (guaranteed h) hr ha (fun _ => hb)
    (fun j => (Design.charge_pos ht hs j).trans (he j)) hi (i.castLE (by decide))
  rw [bias,initial,initial] at hh
  exact hh

theorem lower (hc : Configured S) (hT : 0 < T) (h : Guards S T hp d e tree B)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (he : Design.refined t s ≤ e) :
    Design.ceiling p t s ≤ B := by
  have ha : 0 < |B| + 1 := by positivity
  obtain ⟨x,hx⟩ := broad hc hT d _ ha
  have hi (i : Fin 5) : |Design.extreme p t s i| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (entry h he ht hs hx ha
      (lt_add_of_le_of_pos (le_abs_self _) one_pos) i)
  apply max_le
  · exact (le_abs_self _).trans (hi 0)
  have hz : |-(2*t/p+16*s)| ≤ B := hi 4
  rw [abs_neg] at hz
  exact (le_abs_self _).trans hz

theorem price (hc : Configured S) (hT : 0 < T) (hp : 0 < p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hl : Design.refined t s ≤ e)
    (hu : e ≤ Design.charge t s) (d : Grid) :
    IsLeast {B | ∃ n, ∃ tree : Survey Channel n, Guards S T hp d e tree B}
      (Design.ceiling p t s) := by
  refine ⟨⟨_,_,always S hT hp ht hs hu d⟩,?_⟩
  rintro B ⟨n,tree,h⟩
  exact lower hc hT h ht hs hl

theorem joint (hc : Configured S) (hT : 0 < T) (hp : 0 < p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hl : Design.refined t s ≤ e)
    (hu : e ≤ Design.charge t s) :
    IsLeast {B | ∃ n, ∃ tree : Grid → Survey Channel n, ∀ d, Guards S T hp d e (tree d) B}
      (Design.ceiling p t s) := by
  refine ⟨⟨5,Design.preset T p,always S hT hp ht hs hu⟩,?_⟩
  rintro B ⟨n,tree,h⟩
  exact lower hc hT (h Design.firstGrid) ht hs hl

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.entry
#print axioms Kasumi.Impact.Port.Adaptive.lower
#print axioms Kasumi.Impact.Port.Adaptive.price
#print axioms Kasumi.Impact.Port.Adaptive.joint
