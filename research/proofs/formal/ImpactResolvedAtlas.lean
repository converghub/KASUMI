import ImpactResolvedCases
import ImpactAtlasFive

/-! A single recovered rate vector on each visible edge works for every
probe at once. No intersection of null sets over probes, material laws
or real parameters is needed. Existence of compatible local witnesses
already suffices to construct a global load function. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine Flow MeasureTheory Set

variable {I : Type}

def decode (M : I → Model) : Loads I :=
  fun e i => recover (M i) e.g (point e) (e.l.phase i) (e.r.phase i)

def Labelled (M : I → Model) (J : Loads I) (e : Face I) : Prop :=
  ∀ i, GivenEOS (M i) e.g (point e) (e.l.phase i) (e.r.phase i) (J e i)

def Admits (M : I → Model) (e : Face I) : Prop :=
  ∀ i, ∃ u, GivenEOS (M i) e.g (point e) (e.l.phase i) (e.r.phase i) u

def Kinematics (e : Face I) : Prop :=
  Tags e ∧ ∀ i, Compatible e.g (point e) (e.l.phase i) (e.r.phase i)

variable {p : Mesh I} {M : I → Model} {J K : Loads I} {A : Set X} {e : Face I} {φ : Scalar}

theorem decoded_label (h : Admits M e) : Labelled M (decode M) e := by
  intro i
  obtain ⟨u,hu⟩ := h i
  rw [decode,recover_exact hu]
  exact hu

theorem label_exact (h : Labelled M J e) : decode M e = J e :=
  funext fun i => recover_exact (h i)

theorem edge_iff : OnEdges (Admits M) p A ↔ OnEdges (Labelled M (decode M)) p A :=
  ⟨fun h => edges_mono h fun _ he => decoded_label he,
   fun h => edges_mono h fun _ he i => ⟨_,he i⟩⟩

theorem edges_exact (h : OnEdges (Labelled M J) p A) :
    OnEdges (fun e => decode M e = J e) p A :=
  edges_mono h fun _ he => label_exact he

theorem edges_unique (h : OnEdges (Labelled M J) p A) (k : OnEdges (Labelled M K) p A) :
    OnEdges (fun e => J e = K e) p A :=
  edges_mono (edges_and (edges_exact h) (edges_exact k)) fun _ he => he.1.symm.trans he.2

theorem every_probe (h : OnEdges (fun e => J e = K e) p A)
    (f : Face I → (I → Rates) → ℝ) (hs : Function.support φ ⊆ A) :
    surface p (fun e => f e (J e)) φ = surface p (fun e => f e (K e)) φ :=
  agree_surface (edges_mono h fun e he => congrArg (f e) he) hs

variable [Fintype I]

theorem all_sources (h : OnEdges (fun e => J e = K e) p A)
    (hs : Function.support φ ⊆ A) (i : I) (q : Qty) :
    account (source i q) (rhs J i q) p φ = account (source i q) (rhs K i q) p φ := by
  refine account_congr ⟨Filter.Eventually.of_forall fun _ _ => rfl,edges_mono h ?_⟩ hs
  intro e he
  rw [rhs,rhs,he]

def AdmissibleField (M : I → Model) (p : Mesh I) (A : Set X) : Prop :=
  OnBulk Flow.Interior p A ∧ OnEdges (fun e => Kinematics e ∧ Admits M e) p A

theorem coupled_iff :
    AdmissibleField M p A ↔ CoupledLaw p (decode M) A ∧
      OnEdges (Labelled M (decode M)) p A := by
  constructor
  · rintro ⟨hb,he⟩
    have hl := edge_iff.mp (edges_mono he fun _ h => h.2)
    refine ⟨⟨hb,edges_mono (edges_and he hl) ?_⟩,hl⟩
    exact fun _ h => ⟨h.1.1.1,fun i => ⟨forget (h.2 i),h.1.1.2 i⟩⟩
  rintro ⟨⟨hb,he⟩,hl⟩
  refine ⟨hb,edges_mono (edges_and he (edge_iff.mpr hl)) ?_⟩
  exact fun _ h => ⟨⟨h.1.1,fun i => (h.1.2 i).2⟩,h.2⟩

theorem existence_iff :
    AdmissibleField M p A ↔ ∃ J, CoupledLaw p J A ∧ OnEdges (Labelled M J) p A := by
  refine ⟨fun h => ⟨decode M,coupled_iff.mp h⟩,?_⟩
  rintro ⟨J,⟨hb,he⟩,hl⟩
  refine ⟨hb,edges_mono (edges_and he hl) ?_⟩
  exact fun _ h => ⟨⟨h.1.1,fun i => (h.1.2 i).2⟩,fun i => ⟨_,h.2 i⟩⟩

theorem readings_agree (h : OnEdges (fun e => J e = K e) p A) (hs : Function.support φ ⊆ A) :
    heats p J φ = heats p K φ ∧ work p J φ = work p K φ := by
  have hf : surface p (front J) φ = surface p (front K) φ :=
    every_probe h (fun _ v => ∑ i, (v i).shock) hs
  have hj : surface p (sliding J) φ = surface p (sliding K) φ :=
    every_probe h (fun _ v => ∑ i, (v i).slip) hs
  have hw : surface p (pressure J) φ = surface p (pressure K) φ :=
    every_probe h (fun _ v => ∑ i, (v i).work) hs
  simp only [heats,work,hf,hj,hw,and_self]

theorem readings_exact (h : OnEdges (Labelled M J) p A) (hs : Function.support φ ⊆ A) :
    heats p (decode M) φ = heats p J φ ∧ work p (decode M) φ = work p J φ :=
  readings_agree (edges_exact h) hs

theorem readings_unique (h : OnEdges (Labelled M J) p A) (k : OnEdges (Labelled M K) p A)
    (hs : Function.support φ ⊆ A) :
    heats p J φ = heats p K φ ∧ work p J φ = work p K φ :=
  readings_agree (edges_unique h k) hs

theorem field_law (h : AdmissibleField M p A) (hc : SmoothFlux p) :
    Distribution p (decode M) A ∧
    (∀ φ, Function.support φ ⊆ A → 0 ≤ φ → ∀ i, 0 ≤ heats p (decode M) φ i) ∧
    ∀ J, OnEdges (Labelled M J) p A → ∀ φ, Function.support φ ⊆ A →
      heats p (decode M) φ = heats p J φ ∧ work p (decode M) φ = work p J φ := by
  have ht := (coupled_iff.mp h).1
  exact ⟨distributional hc ht,fun _ hs hn => five_nonneg ht hs hn,
    fun _ hj _ hs => readings_exact hj hs⟩

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.decoded_label
#print axioms Kasumi.Impact.Atlas.Resolved.label_exact
#print axioms Kasumi.Impact.Atlas.Resolved.edge_iff
#print axioms Kasumi.Impact.Atlas.Resolved.edges_exact
#print axioms Kasumi.Impact.Atlas.Resolved.edges_unique
#print axioms Kasumi.Impact.Atlas.Resolved.every_probe
#print axioms Kasumi.Impact.Atlas.Resolved.all_sources
#print axioms Kasumi.Impact.Atlas.Resolved.coupled_iff
#print axioms Kasumi.Impact.Atlas.Resolved.existence_iff
#print axioms Kasumi.Impact.Atlas.Resolved.readings_agree
#print axioms Kasumi.Impact.Atlas.Resolved.readings_exact
#print axioms Kasumi.Impact.Atlas.Resolved.readings_unique
#print axioms Kasumi.Impact.Atlas.Resolved.field_law
