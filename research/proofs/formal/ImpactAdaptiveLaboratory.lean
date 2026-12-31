import ImpactAdaptiveCone
import ImpactAdaptiveRobust

/-! The gas samples may fill the entire section. They constrain the minimum front heat, but leave room for arbitrarily large independent heat variations when the material law can vary. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
open Atlas.Realization (Admissible Tail)
open Design (Grid Channel)
variable {T p a B t s : ℝ} {x v : Heat} {d : Grid} {n : ℕ} {R : EightVector}
variable {e y : Channel → ℝ} {tree : Survey Channel n}

open Coupled Atlas
open Crossing (Profile)
open Rail (Rig)
open Hull (Setting Trial)
open Realization (anchor Calibration visible all_integrals)
variable {S : Setting} {g : Profile} {r : Rig} {hp : 0 < p}


structure Configured (S : Setting) : Prop where
  mach : 0 ≤ S.mach
  calibrated : Calibration S.gas S.template S.boost S.mach S.curl
  sample : anchor ∈ S.sites
  radius : Rim.gap S.arc < 1/S.gas.γ
  sectionBand : Band S.arc S.first S.last
  exchange : S.fraction ∈ Set.Ioo (0:ℝ) 1

theorem extend (h : Hull.Allowed S) : Configured S :=
  ⟨h.mach,h.calibrated,h.sample,h.radius,h.region,h.exchange⟩

def floorHeat (S : Setting) (T : ℝ) :=
  visible S.gas S.arc T S.first S.last S.sites S.template

def realizable (S : Setting) (T : ℝ) : Set Heat := {x | ∃ r g, Trial S T x r g}

theorem range_iff (hs : Configured S) (ht : 0 < T) :
    x ∈ realizable S T ↔ floorHeat S T < x 0 ∧ Tail x :=
  all_integrals S.gas S.baseline hs.mach hs.calibrated hs.sample hs.radius ht hs.sectionBand
    hs.exchange x

theorem in_lab (hs : Configured S) (ht : 0 < T) (ha : 0 < a)
    (hf : floorHeat S T < a) (hv : ∀ i, |v i| ≤ a) :
    core a + v ∈ realizable S T := by
  refine (range_iff hs ht).mpr ⟨?_,(cube ha hv).2⟩
  change floorHeat S T < 2*a+v 0
  linarith only [hf, (abs_le.mp (hv 0)).1]

theorem lab_room (hs : Configured S) (ht : 0 < T) (ha : 0 < a)
    (hf : floorHeat S T < a) (d : Grid) :
    Room (goals T d) (realizable S T) (core a) a := by
  intro v hv
  exact in_lab hs ht ha hf (fun i => (initial T d v i) ▸ hv (i.castLE (by decide)))

theorem broad (hs : Configured S) (ht : 0 < T) (d : Grid) :
    Thick (goals T d) (realizable S T) := by
  intro a ha
  let b := a + |floorHeat S T|
  have hb : 0 < b := by unfold b; positivity
  have hf : floorHeat S T < b := lt_add_of_pos_of_le ha (le_abs_self _)
  refine ⟨_,fun v hv => lab_room hs ht hb hf d _ (fun j => ?_)⟩
  exact (hv j).trans (le_add_of_nonneg_right (abs_nonneg _))

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.extend
#print axioms Kasumi.Impact.Port.Adaptive.range_iff
#print axioms Kasumi.Impact.Port.Adaptive.in_lab
#print axioms Kasumi.Impact.Port.Adaptive.lab_room
#print axioms Kasumi.Impact.Port.Adaptive.broad
