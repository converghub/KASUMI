import ImpactStableFront
import ImpactRailControl

/-! The reconstructed solid law preserves the full distributional system on every subdomain. -/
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

def solidWave (e : Flow.Face Bool) : Prop := e.g.n = 1 ∧ 1 < point e 2

instance (e : Flow.Face Bool) : Decidable (solidWave e) := by
  unfold solidWave
  infer_instance

def replace (r : Rig) (q : ℝ) (J : Flow.Loads Bool) : Flow.Loads Bool :=
  fun e i => if solidWave e then rate r q else J e i

def loads (r : Rig) (f : Profile) (q : ℝ) := replace r q (Rail.loads r f)

theorem original (r : Rig) (e : Flow.Face Bool) (h : solidWave e) (i : Bool) :
    Rail.loads r f e i = rate r (r.o.loss (r.material true).g.γ) := by
  rw [Rail.loads,if_pos h.1,wave,if_neg (not_le.mpr (zero_lt_one.trans h.2)),if_neg (not_le.mpr h.2)]
  rfl

theorem rhs (r : Rig) (q : ℝ) (i : Bool) (k : Flow.Qty) :
    Flow.rhs (loads r f q) i k = Flow.rhs (Rail.loads r f) i k := by
  funext e
  rw [Flow.rhs,Flow.rhs,loads,replace]
  split
  · rename_i h
    rw [original f r e h i]
    cases k <;> simp [Flow.rightHand,rate,Flow.physical]
  rfl

theorem unchanged {e : Flow.Face Bool} (q : ℝ) (h : ¬solidWave e)
    (hc : Flow.Contacts (Rail.loads r f) e) :
    Flow.Contacts (loads r f q) e := by
  refine ⟨hc.1,fun n => ?_⟩
  rw [loads,replace,if_neg h]
  exact hc.2 n

theorem contacts_stack (r : Rig) (q : ℝ) (j : Bool) (A : Set X) :
    OnEdges (Flow.Contacts (loads r f q)) (stack r f j) A := by
  refine ⟨trivial,⟨trivial,trivial,Eventually.of_forall fun y _ =>
    unchanged f q (fun h => ?_) (at_slip r f j y)⟩,Eventually.of_forall fun y _ =>
    unchanged f q (fun h => ?_) (at_free r f j y)⟩
  all_goals exact (by decide : (2 : Slot) ≠ 1) h.1

theorem contacts_front (y : Vec) (hy : face (shock r.D) y 2 < 2) :
    Flow.Contacts (loads r f (heat v)) (longitudinalFace r f y) := by
  by_cases h : solidWave (longitudinalFace r f y)
  · apply contacts (q := rate r (heat v)) _ (fun i => if_pos h)
    change Adjoins (shock r.D) (face (shock r.D) y)
      (near (shock r.D) (-1) (stack r f false) y)
      (near (shock r.D) 1 (stack r f true) y) _
    have he : 1 < face (shock r.D) y 2 := h.2
    rw [adjacent,adjacent]
    simp only [if_neg (not_le.mpr he), if_neg (not_le.mpr (zero_lt_one.trans he))]
    exact material _ v hy
  exact unchanged f _ h (at_front r f y hy)

theorem solved {A : Set X} (ha : A ⊆ domain r.d) :
    Flow.CoupledLaw (mesh r f) (loads r f (heat v)) A :=
  ⟨Eventually.of_forall fun z hz => actual r f z (ha hz),contacts_stack _ _ _ _ _,
    contacts_stack _ _ _ _ _,Eventually.of_forall fun z hz => contacts_front v f z (ha hz).2.2⟩

theorem distribution {A : Set X} (ha : A ⊆ domain r.d) :
    Flow.Distribution (mesh r f) (loads r f (heat v)) A :=
  Flow.distributional (smooth r f) (solved v f ha)

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.original
#print axioms Kasumi.Impact.Atlas.Rail.Stability.rhs
#print axioms Kasumi.Impact.Atlas.Rail.Stability.unchanged
#print axioms Kasumi.Impact.Atlas.Rail.Stability.contacts_stack
#print axioms Kasumi.Impact.Atlas.Rail.Stability.contacts_front
#print axioms Kasumi.Impact.Atlas.Rail.Stability.solved
#print axioms Kasumi.Impact.Atlas.Rail.Stability.distribution
