import ImpactPopulationSite

/-! Any chosen population of tagged solid fronts may share the constitutive law. Other components and joints are held fixed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {F G : Plane → ℝ} {S : Set Plane} {t : ℝ}
variable {x : X} {l r : Body} {g : Graph} {ν : Vec} {a b c h D : ℝ}

inductive Reading (S : Set Plane) (hf : Envelope.Stable F)
    (g : Graph) (x : X) (l r : Body) : Rates → Site → Prop
  | fixed {q : Rates} (ok : Joint g x l r q) :
      Reading S hf g x l r q inactive
  | solid {ν : Vec} {D c h a b : ℝ} (frame : Frame g x ν D c)
      (tag : 0 < h) (left : encode h (Interface.volume l x,a) ∈ S)
      (right : encode h (Interface.volume r x,b) ∈ S)
      (shock : Interface.SolidFront l r x ν D (tagged hf tag) a b) :
      Reading S hf g x l r (split l r x ν D c a b (tagged hf tag))
        (sample l r x ν D c h a b)

variable {hf : Envelope.Stable F} {q : Rates} {m : Site}

theorem read_physical (hm : Reading S hf g x l r q m) :
    Joint g x l r q ∧ 0 ≤ m.mass ∧ m.state ∈ positive := by
  cases hm with
  | fixed ok => exact ⟨ok,le_rfl,(one_pos : (0:ℝ)<1)⟩
  | solid fr hh _ _ hs =>
    have ht := positive_sample hf hh fr.area hs
    exact ⟨.moving fr (.solid hs),ht.1.le,ht.2⟩

theorem replacement (hg : CompatibleLaw t cone positive S F G)
    (hm : Reading S hf g x l r q m) :
    Reading S (fun p hp => (hg.stable p hp).1) g x l r
      (move q (m.mass*(G-F) m.state)) m := by
  cases hm with
  | fixed ok =>
    simpa [move,inactive] using
      (Reading.fixed (S := S) (hf := fun p hp => (hg.stable p hp).1) ok)
  | solid fr hh ha hb hs =>
    have h' := Interface.Germ.transfer_front hs (tagged_match hf hg hh ha)
      (tagged_match hf hg hh hb)
    rw [←gain hf (fun p hp => (hg.stable p hp).1) hh hs h']
    exact .solid fr hh ha hb h'

theorem right_eq (d : ℝ) :
    rightHand g x l r (move q d) = rightHand g x l r q := by
  funext k
  cases k <;> simp [move,rightHand]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.read_physical
#print axioms Kasumi.Impact.Atlas.Calorimetry.replacement
#print axioms Kasumi.Impact.Atlas.Calorimetry.right_eq
