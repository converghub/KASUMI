import ImpactDiffuseFrontSlice

/-! A stronger adaptive observer may inspect the complete constitutive germ at every entropy
on a chosen volume slice in one step. Choices of slices and single points may depend on all
previous replies. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry (GermAt)

inductive Sweep where
  | stop
  | scan (τ : ℝ) (next : Slice τ → Sweep)
  | probe (p : Plane) (next : GermAt p → Sweep)

abbrev Reply := (Σ τ, Slice τ) ⊕ (Σ p, GermAt p)

def transcript : Sweep → (Plane → ℝ) → List Reply
  | .stop, _ => []
  | .scan τ n, G => Sum.inl ⟨τ,profile τ G⟩ :: transcript (n (profile τ G)) G
  | .probe p n, G => Sum.inr ⟨p,G⟩ :: transcript (n G) G

def slices : Sweep → (Plane → ℝ) → List ℝ
  | .stop, _ => []
  | .scan τ n, G => τ :: slices (n (profile τ G)) G
  | .probe _ n, G => slices (n G) G

def points : Sweep → (Plane → ℝ) → List Plane
  | .stop, _ => []
  | .scan τ n, G => points (n (profile τ G)) G
  | .probe p n, G => p :: points (n G) G

theorem same_replies (Q : Sweep) (G F : Plane → ℝ) :
    transcript Q G = transcript Q F ↔
      (∀ τ ∈ slices Q F, profile τ G = profile τ F) ∧
      (∀ p ∈ points Q F, G =ᶠ[𝓝 p] F) := by
  induction Q with
  | stop => simp [transcript,slices,points]
  | scan τ n ih =>
    rw [transcript,transcript,List.cons.injEq,Sum.inl.injEq,Sigma.mk.injEq,heq_eq_eq,slices,points]
    by_cases he : profile τ G = profile τ F
    · rw [he,ih]
      simp [he]
    simp [he]
  | probe p n ih =>
    rw [transcript,transcript,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq,slices,points]
    by_cases he : (G : GermAt p) = F
    · rw [he,ih]
      simp [Filter.Germ.coe_eq.mp he]
    simp [Filter.Germ.coe_eq.not.mp he]

variable (D : Regime) (Q : Sweep)

def omitted : Set Plane := {p | p 0 ∉ slices Q (energy D)}

theorem open_omitted : IsOpen (omitted D Q) := by
  have h : Continuous (fun p : Plane => p 0) := (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
  exact (slices Q (energy D)).finite_toSet.isClosed.isOpen_compl.preimage h

def common (G : Plane → ℝ) :=
  Universal D.toMedium G ∧ transcript Q G = transcript Q (energy D)

theorem preserved {G : Plane → ℝ} {V : Set Plane} (hv : V ⊆ omitted D Q)
    (hg : ∀ p ∉ V, G =ᶠ[𝓝 p] energy D)
    (hp : ∀ p ∈ points Q (energy D), G =ᶠ[𝓝 p] energy D) :
    transcript Q G = transcript Q (energy D) := by
  refine (same_replies _ _ _).mpr ⟨fun τ h => (profile_iff _).mpr ?_,hp⟩
  intro p he
  exact hg p (fun hm => hv hm (he.symm ▸ h))

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.same_replies
#print axioms Kasumi.Impact.Atlas.DiffuseFront.open_omitted
#print axioms Kasumi.Impact.Atlas.DiffuseFront.preserved
