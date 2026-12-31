import ImpactRimTag

/-! The two constituents each carry the prescribed surface energy.
The visible force and power equal the two chart currents on the full mesh,
so the summed bulk and surface distributions conserve momentum and energy. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

def Matches (e : Flow.Face Bool) :=
  ∀ n, (∀ a, (loads r f c e n).force a =
    Surface.encoded (graph c) (fun z => Surface.force (energy c) z a) tag e) ∧
    (loads r f c e n).power =
      Surface.encoded (graph c) (Surface.power (energy c)) tag e

theorem arc_matches : Matches r f c (arcFace r f c j y) := by
  have he : project (graph c).n (point (arcFace r f c j y)) = y := projection c y
  intro n
  simp only [force,power,Surface.encoded,stamp_arc,he,one_mul,and_self,forall_const]

theorem off_sheet {e : Flow.Face Bool} (ht : Surface.stamp (graph c) tag e = 0)
    (h : ∀ n, (loads r f c e n).force = 0 ∧ (loads r f c e n).power = 0) :
    Matches r f c e := by
  intro n
  simp [Surface.encoded,ht,(h n).1,(h n).2]

theorem front_matches : Matches r f c (longitudinalFace r f c y) := by
  refine off_sheet _ _ _ (stamp_front r f c y) (fun n => ?_)
  rw [front_load,wave,Rail.wave]
  split_ifs <;> simp [Offset.waveRate,Curved.waveRate,Rail.frontRate,Flow.physical]

theorem stack_matches (A : Set X) : OnEdges (Matches r f c) (stack r f c j) A := by
  have hs (z : Vec) : Matches r f c (slipFace r j z) := by
    refine off_sheet _ _ _ (stamp_slip r c j z) (fun n => ?_)
    simp [slip_load,Rail.slipRate,Flow.physical]
  have hg (z : Vec) : Matches r f c (freeFace r f c j z) := by
    refine off_sheet _ _ _ (stamp_free r f c j z) (fun n => ?_)
    simp [free_load,Flow.silent]
  exact ⟨⟨trivial,trivial,Eventually.of_forall fun z _ => arc_matches r f c j z⟩,
    ⟨trivial,trivial,Eventually.of_forall fun z _ => hs z⟩,Eventually.of_forall fun z _ => hg z⟩

theorem matches_all (A : Set X) : OnEdges (Matches r f c) (mesh r f c) A :=
  ⟨stack_matches r f c false _,stack_matches r f c true _,
    Eventually.of_forall fun z _ => front_matches r f c z⟩

theorem attached (A : Set X) :
    OnEdges (Surface.Attached (loads r f c) (membranes c)) (mesh r f c) A := by
  refine edges_mono (matches_all r f c A) (fun e he => ?_)
  exact ⟨fun a => Finset.sum_congr rfl fun n _ => (he n).1 a,
    Finset.sum_congr rfl fun n _ => (he n).2⟩

theorem conservation_iff :
    Surface.Conserves (mesh r f c) (membranes c) (domain r c) ↔
      OnEdges (Surface.Attached (loads r f c) (membranes c)) (mesh r f c) (domain r c) :=
  Surface.conservation_iff (open_domain r c) (smooth r f c) (law r f c) (presents r f c _)

theorem conserved : Surface.Conserves (mesh r f c) (membranes c) (domain r c) :=
  (conservation_iff r f c).mpr (attached r f c _)

theorem summed {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ domain r c) :
    (∫ x, Wedge.work φ (readout (mesh r f c) (Flow.summed .mass)) x) = 0 ∧
    (∀ a, (∫ x, Wedge.work φ (readout (mesh r f c) (Flow.summed (.impulse a))) x) +
      2 * Surface.pairing (sheet c) (Surface.momentumFlow (energy c) a) φ = 0) ∧
    (∫ x, Wedge.work φ (readout (mesh r f c) (Flow.summed .energy)) x) +
      2 * Surface.pairing (sheet c) (Surface.energyFlow (energy c)) φ = 0 := by
  simpa only [membranes,Fintype.sum_bool,two_mul] using conserved r f c φ hp hs

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.arc_matches
#print axioms Kasumi.Impact.Atlas.Rim.off_sheet
#print axioms Kasumi.Impact.Atlas.Rim.front_matches
#print axioms Kasumi.Impact.Atlas.Rim.stack_matches
#print axioms Kasumi.Impact.Atlas.Rim.matches_all
#print axioms Kasumi.Impact.Atlas.Rim.attached
#print axioms Kasumi.Impact.Atlas.Rim.conservation_iff
#print axioms Kasumi.Impact.Atlas.Rim.conserved
#print axioms Kasumi.Impact.Atlas.Rim.summed
