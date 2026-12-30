import ImpactAtlasJoint

/-! All phases and components share the same open sets and orientation.
The interface laws are imposed only on the pieces reached by the flow. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

theorem edges_all {α ι : Type} [Countable ι]
    {P : ι → Edge α → Prop} {p : Patch α} {A : Set X} (h : ∀ i, OnEdges (P i) p A) :
    OnEdges (fun e => ∀ i, P i e) p A := by
  induction p generalizing A with
  | leaf => trivial
  | split g l r hl hr =>
    simp only [OnEdges] at h ⊢
    refine ⟨hl (fun i => (h i).1),hr (fun i => (h i).2.1),?_⟩
    filter_upwards [ae_all_iff.mpr (fun i => (h i).2.2)] with y hy hA i
    exact hy i hA

theorem edges_and {α : Type} {P Q : Edge α → Prop} {p : Patch α} {A : Set X}
    (hp : OnEdges P p A) (hq : OnEdges Q p A) : OnEdges (fun e => P e ∧ Q e) p A := by
  induction p generalizing A with
  | leaf => trivial
  | split g l r hl hr =>
    rw [OnEdges] at hp hq ⊢
    exact ⟨hl hp.1 hq.1,hr hp.2.1 hq.2.1,(hp.2.2.and hq.2.2).mono
      fun _ h ha => ⟨h.1 ha,h.2 ha⟩⟩

variable {I : Type}
abbrev Loads (I : Type) := Face I → I → Rates

def rhs (J : Loads I) (i : I) (q : Qty) (e : Face I) :=
  rightHand e.g (point e) (e.l.phase i) (e.r.phase i) (J e i) q

def Tags (e : Face I) :=
  ∀ i, SameMaterial e.g (point e) (e.l.phase i) (e.r.phase i)

def Matching (J : Loads I) (e : Face I) :=
  ∀ i, Transfer e.g (point e) (e.l.phase i) (e.r.phase i) (J e i) ∧
    Compatible e.g (point e) (e.l.phase i) (e.r.phase i)

def Contacts (J : Loads I) (e : Face I) :=
  Tags e ∧ ∀ i, Joint e.g (point e) (e.l.phase i) (e.r.phase i) (J e i) ∧
    Compatible e.g (point e) (e.l.phase i) (e.r.phase i)

def SmoothFlux (p : Mesh I) := ∀ i q, Smooth p (flux i q)

theorem matching_iff {e : Face I} (ht : Tags e) (J : Loads I) :
    (∀ i q, jump (flux i q) e = rhs J i q e) ↔ Matching J e :=
  forall_congr' fun i => transfer_iff (u := J e i) (ht i)

theorem matching {J : Loads I} {e : Face I} (h : Contacts J e) :
    Matching J e :=
  fun i => ⟨(joint_transfer (h.2 i).1).1,(h.2 i).2⟩

variable [Fintype I]

def Local (p : Mesh I) (J : Loads I) (A : Set X) :=
  OnBulk Interior p A ∧ OnEdges (Matching J) p A

def CoupledLaw (p : Mesh I) (J : Loads I) (A : Set X) :=
  OnBulk Interior p A ∧ OnEdges (Contacts J) p A

def Distribution (p : Mesh I) (J : Loads I) (A : Set X) :=
  ∀ i q, WeakOn A (readout p (flux i q)) (account (source i q) (rhs J i q) p)

variable {p : Mesh I} {J : Loads I} {A : Set X}

theorem phase_data (h : Local p J A) (ht : OnEdges Tags p A) (i : I) (q : Qty) :
    EqualData (density (flux i q)) (source i q) (jump (flux i q)) (rhs J i q) p A :=
  ⟨h.1.mono (fun _ hx ha => local_rate (hx ha) i q),
    edges_mono (edges_and ht h.2) fun _ he => (matching_iff he.1 J).mpr he.2 i q⟩

theorem localized (h : CoupledLaw p J A) : Local p J A :=
  ⟨h.1,edges_mono h.2 fun _ he => matching he⟩

theorem distributional (hc : SmoothFlux p) (h : CoupledLaw p J A) : Distribution p J A :=
  fun i q φ hp hs => assemble (hc i q)
    (phase_data (localized h) (edges_mono h.2 fun _ he => he.1) i q) hp
    ((subset_tsupport φ).trans hs)

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.edges_all
#print axioms Kasumi.Impact.Atlas.Flow.edges_and
#print axioms Kasumi.Impact.Atlas.Flow.matching_iff
#print axioms Kasumi.Impact.Atlas.Flow.matching
#print axioms Kasumi.Impact.Atlas.Flow.phase_data
#print axioms Kasumi.Impact.Atlas.Flow.localized
#print axioms Kasumi.Impact.Atlas.Flow.distributional
