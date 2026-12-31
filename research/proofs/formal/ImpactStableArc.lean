import ImpactStableJoint
import ImpactStableStrong
import ImpactRimEntropy

/-! A curved capillary interface and both stream entropy balances coexist with the solid ambiguity. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

variable (c : Rim.Arc)
open Control

def curved (r : Rig) (f : Profile) (c : Rim.Arc) (q : ℝ) :=
  replace r q (Rim.loads r f c)

theorem same_where_solid (r : Rig) (e : Flow.Face Bool) (h : solidWave e) (i : Bool) :
    Rim.loads r f c e i = Rail.loads r f e i := by
  have hl : ¬level (Rim.graph c) (point e) ≤ 0 := fun ht =>
    (zero_lt_one.trans h.2).asymm (Rim.below c _ ht)
  rw [Rim.loads,Rail.loads,if_pos h.1,if_pos h.1,Rim.wave,if_neg hl]

theorem curved_rhs (r : Rig) (q : ℝ) (i : Bool) (k : Flow.Qty) :
    Flow.rhs (curved r f c q) i k = Flow.rhs (Rim.loads r f c) i k := by
  funext e
  rw [Flow.rhs,Flow.rhs,curved,replace]
  split
  · rename_i h
    rw [same_where_solid f c r e h i,original f r e h i]
    cases k <;> simp [Flow.rightHand,rate,Flow.physical]
  rfl

theorem no_change {e : Flow.Face Bool} (q : ℝ) (h : ¬solidWave e)
    (hc : Flow.Contacts (Rim.loads r f c) e) :
    Flow.Contacts (curved r f c q) e := by
  refine ⟨hc.1,fun n => ?_⟩
  rw [curved,replace,if_neg h]
  exact hc.2 n

theorem curved_stack (q : ℝ) (j : Bool) {A : Set X} (ha : A ⊆ Rim.domain r c) :
    OnEdges (Flow.Contacts (curved r f c q)) (Rim.stack r f c j) A := by
  have h := Rim.stack_contacts r f c j ha
  refine ⟨⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩,?_⟩
  · exact h.1.2.2.mono fun _ he hz =>
      no_change f c q (fun he => (by decide : (2 : Slot) ≠ 1) he.1) (he hz)
  · exact h.2.1.2.2.mono fun _ he hz =>
      no_change f c q (fun he => (by decide : (2 : Slot) ≠ 1) he.1) (he hz)
  exact h.2.2.mono fun _ he hz =>
    no_change f c q (fun he => (by decide : (2 : Slot) ≠ 1) he.1) (he hz)

theorem curved_front (y : Vec) (hy : face (shock r.D) y 2 < 2) :
    Flow.Contacts (curved r f c (heat v)) (Rim.longitudinalFace r f c y) := by
  by_cases h : solidWave (Rim.longitudinalFace r f c y)
  · apply contacts (q := rate r (heat v)) _ (fun i => if_pos h)
    change Adjoins (shock r.D) (face (shock r.D) y)
      (near (shock r.D) (-1) (Rim.stack r f c false) y)
      (near (shock r.D) 1 (Rim.stack r f c true) y) _
    have he : 1 < face (shock r.D) y 2 := h.2
    have hn : ¬ level (Rim.graph c) (face (shock r.D) y) ≤ 0 := fun hl =>
      (zero_lt_one.trans he).asymm (Rim.below c _ hl)
    rw [Rim.adjacent,Rim.adjacent,if_neg hn,if_neg hn,adjacent,adjacent]
    simp only [if_neg (not_le.mpr he), if_neg (not_le.mpr (zero_lt_one.trans he))]
    exact material _ v hy
  exact no_change f c _ h (Rim.at_front r f c y hy)

theorem curved_solution {A : Set X} (ha : A ⊆ Rim.domain r c) :
    Flow.CoupledLaw (Rim.mesh r f c) (curved r f c (heat v)) A :=
  ⟨Eventually.of_forall fun z hz => Rim.actual r f c z (ha hz),
    curved_stack f c _ _ (inter_subset_left.trans ha),
    curved_stack f c _ _ (inter_subset_left.trans ha),
    Eventually.of_forall fun z hz => curved_front v f c z (ha hz).1.2.2⟩

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.same_where_solid
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_rhs
#print axioms Kasumi.Impact.Atlas.Rail.Stability.no_change
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_stack
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_front
#print axioms Kasumi.Impact.Atlas.Rail.Stability.curved_solution
