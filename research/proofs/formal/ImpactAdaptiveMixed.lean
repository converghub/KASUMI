import ImpactAdaptiveInstrument

/-! Two chambers of any positive contrast and a menu of all finite meshes and all finite sweep counts. Both types of observations are defined on the physical fields. -/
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


def sensors (hp : 0 < p) (S : Setting) (T : ℝ) (r : Rig) (g : Profile) : Channel → ℝ
  | .flat => LensExact.readings LensExact.broad_legal hp r g S.arc S.boost T S.first S.last 0
  | .wide => LensExact.readings LensExact.broad_legal hp r g S.arc S.boost T S.first S.last 1
  | .output d => read r T S.first S.last d.m d.n d.j

theorem hardware (hp : 0 < p) (T : ℝ) :
    Calibrated T (sensors hp) (Design.scalar T p) := by
  intro S x r g h
  have hr := (show Realization.Experiment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ from h).field
  have hm := device_eq g S.boost hp hr.fixed hr.range hr.time
    (hr.valid.trans (min_le_left _ _)) Nat.one_pos Nat.one_pos 0
  rw [hr.heat] at hm
  funext i
  cases i with
  | flat => exact congrFun hm 0
  | wide => exact congrFun hm 1
  | output d => exact (Hull.response h (.delta d)).trans (total _ _ _ _ _)

def Guards (S : Setting) (T : ℝ) (hp : 0 < p) (d : Grid)
    (e : Channel → ℝ) (tree : Survey Channel n) (B : ℝ) :=
  Protects S T d Set.univ (sensors hp) e tree (fun _ => True) (fun _ => B)

theorem bound_iff :
    Guards S T hp d e tree B ↔
    Robust (Design.scalar T p) (goals T d) e (realizable S T) tree
      (fun _ => True) (fun _ => B) :=
  unrestricted (hardware hp T)

theorem guaranteed (h : Guards S T hp d e tree B) :
    Accurate (Design.scalar T p) (goals T d) e (realizable S T) tree (fun _ => B) :=
  (repeated (bound_iff.mp h)).2

theorem always (S : Setting) (hT : 0 < T) (hp : 0 < p) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (he : e ≤ Design.charge t s) (d : Grid) :
    Guards S T hp d e (Design.preset T p d) (Design.ceiling p t s) := by
  refine bound_iff.mpr ?_
  intro x _ qs z h
  obtain ⟨_,b,hb,rfl⟩ := inspect h
  exact ⟨trivial,Design.any_grid hT hp ht hs (fun i => (hb i).trans (he _)) d⟩

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.hardware
#print axioms Kasumi.Impact.Port.Adaptive.bound_iff
#print axioms Kasumi.Impact.Port.Adaptive.guaranteed
#print axioms Kasumi.Impact.Port.Adaptive.always
