import ImpactRailMesh

/-! A coupled distributional solution. All 18 equations are
proved for each stream without cutting out any neighbourhood of the two
intersection lines. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

theorem contacts {e : Flow.Face Bool} {L : Flow.Loads Bool} {q : Flow.Rates}
    (h : Adjoins e.g (point e) e.l e.r q) (he : ∀ n, L e n = q) :
    Flow.Contacts L e := by
  refine ⟨fun n => (h n).1,fun n => ?_⟩
  rw [he]
  exact (h n).2

variable (y : Vec)

theorem at_slip : Flow.Contacts (loads r f) (slipFace r j y) :=
  contacts (slip_join r j (face (plane 1) y) (plane_height _ _))
    (fun n => slip_load r f n j y)

theorem at_free : Flow.Contacts (loads r f) (freeFace r f j y) := by
  apply contacts _ (fun n => free_load r f n j y)
  change Adjoins (plane 0) (face (plane 0) y) (air r j f)
    (near (plane 0) 1 (top r j) y) Flow.silent
  rw [neighbour]
  exact free_join r f j _ (plane_height _ _)

theorem at_front (hy : face (shock r.D) y 2 < 2) :
    Flow.Contacts (loads r f) (longitudinalFace r f y) := by
  apply contacts _ (fun n => front_load r f n y)
  change Adjoins (shock r.D) (face (shock r.D) y)
    (near (shock r.D) (-1) (stack r f false) y)
    (near (shock r.D) 1 (stack r f true) y) _
  rw [adjacent,adjacent,wave]
  split
  · exact gas_join r f _
  split
  · exact material_join r false _ hy
  exact material_join r true _ hy

theorem stack_contacts (A : Set X) :
    OnEdges (Flow.Contacts (loads r f)) (stack r f j) A :=
  ⟨trivial,⟨trivial,trivial,Eventually.of_forall fun z _ => at_slip r f j z⟩,
    Eventually.of_forall fun z _ => at_free r f j z⟩

theorem regions {P : Flow.State Bool → Prop}
    (h : ∀ k, P (air r k f)) (hs : ∀ l k, P (layers r l k)) :
    Every P (mesh r f) :=
  ⟨⟨h _,hs _ _,hs _ _⟩,⟨h _,hs _ _,hs _ _⟩⟩

theorem smooth : Flow.SmoothFlux (mesh r f) :=
  fun n q => regions r f (fun _ => Curved.region_smooth f r.p _ r.D () q)
    (fun _ _ => pair_smooth _ _ _ _ _ n q)

theorem actual (hx : x ∈ domain r.d) : Flow.Interior (select (mesh r f) x) x :=
  every_select (regions r f (P := fun m => Flow.Interior m x)
    (fun _ => ⟨Film.mirror_system (Crossing.equations f r.p _ r.D x),
      fun _ h => False.elim (Bool.false_ne_true h)⟩) (fun _ _ => interior _ _ _ _ _ x hx)) x

theorem law : Flow.CoupledLaw (mesh r f) (loads r f) (domain r.d) :=
  ⟨Eventually.of_forall fun z hz => actual r f z hz,stack_contacts r f false _,
    stack_contacts r f true _,Eventually.of_forall fun z hz => at_front r f z hz.2.2⟩

theorem distribution : Flow.Distribution (mesh r f) (loads r f) (domain r.d) :=
  Flow.distributional (smooth r f) (law r f)

theorem conserved (q : Flow.Qty)
    (hq : q = .mass ∨ (∃ j, q = .impulse j) ∨ q = .energy)
    {φ : Scalar} (hφ : Test φ) (hs : tsupport φ ⊆ domain r.d) :
    (∫ x, Wedge.work φ (readout (mesh r f) (Flow.summed q)) x) = 0 := by
  have h := Flow.conservative_sum (smooth r f) (law r f) q hq φ hφ hs
  have e : Flow.combined (loads r f) q = 0 := by
    funext a
    apply Finset.sum_eq_zero
    intro n _
    rcases hq with rfl|⟨l,rfl⟩|rfl <;> simp only [Flow.rhs,Flow.rightHand,loads,wave] <;>
      split_ifs <;> simp [Flow.physical,Curved.waveRate,frontRate,Flow.silent]
  rwa [e,surface_zero,add_zero] at h

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.contacts
#print axioms Kasumi.Impact.Atlas.Rail.at_slip
#print axioms Kasumi.Impact.Atlas.Rail.at_free
#print axioms Kasumi.Impact.Atlas.Rail.at_front
#print axioms Kasumi.Impact.Atlas.Rail.stack_contacts
#print axioms Kasumi.Impact.Atlas.Rail.regions
#print axioms Kasumi.Impact.Atlas.Rail.smooth
#print axioms Kasumi.Impact.Atlas.Rail.actual
#print axioms Kasumi.Impact.Atlas.Rail.law
#print axioms Kasumi.Impact.Atlas.Rail.distribution
#print axioms Kasumi.Impact.Atlas.Rail.conserved
