import ImpactAdaptiveLaboratory

/-! Transfer the budget problem from the physical readings and stopped energies to an exact linear observation problem, for any prior restriction on the five integrals. -/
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

variable {Q : Type} {A : Q → Heat →ₗ[ℝ] ℝ}
variable {V : Setting → ℝ → Rig → Profile → Q → ℝ} {U : Set Heat} {err : Q → ℝ}
variable {tr : Survey Q n} {accept : List Q → Prop}


def Calibrated (T : ℝ) (V : Setting → ℝ → Rig → Profile → Q → ℝ)
    (A : Q → Heat →ₗ[ℝ] ℝ) :=
  ∀ (S : Setting) (x : Heat) (r : Rig) (g : Profile), Trial S T x r g →
    V S T r g = Exact A x

def truth (S : Setting) (T : ℝ) (r : Rig) (g : Profile) (d : Grid) :=
  budget r g S.arc S.boost T S.first S.last d.m d.n d.j

theorem truth_eq (h : Trial S T x r g) (d : Grid) (j : Fin 8) :
    truth S T r g d j = goals T d j x :=
  Hull.response h (.slot d j)

open scoped Classical

def Protects (S : Setting) (T : ℝ) (d : Grid) (U : Set Heat)
    (V : Setting → ℝ → Rig → Profile → Q → ℝ) (err : Q → ℝ)
    (tr : Survey Q n) (accept : List Q → Prop) (R : EightVector) :=
  ∀ x ∈ U, ∀ r g, Trial S T x r g → ∀ qs z, Trace (V S T r g) err tr qs z →
    accept qs.dedup ∧ ∀ j, |z j - truth S T r g d j| ≤ R j

theorem transfer (hc : Calibrated T V A) :
    Protects S T d U V err tr accept R ↔
    Robust A (goals T d) err (realizable S T ∩ U) tr accept R := by
  constructor
  · rintro h x ⟨⟨r,g,ht⟩,hx⟩ qs z hz
    rw [←hc _ _ _ _ ht] at hz
    obtain ⟨ha,he⟩ := h _ hx r g ht qs z hz
    exact ⟨ha,fun j => by rw [←truth_eq ht]; exact he j⟩
  intro h x hx r g ht qs z hz
  rw [hc _ _ _ _ ht] at hz
  obtain ⟨ha,he⟩ := h x ⟨⟨r,g,ht⟩,hx⟩ qs z hz
  exact ⟨ha,fun j => by rw [truth_eq ht]; exact he j⟩

theorem unrestricted (hc : Calibrated T V A) :
    Protects S T d Set.univ V err tr accept R ↔
    Robust A (goals T d) err (realizable S T) tr accept R := by
  rw [transfer hc,Set.inter_univ]

theorem physical_frontier (hc : Calibrated T V A) (hs : Configured S)
    (ht : 0 < T) (he : ∀ i, 0 ≤ err i) (d : Grid) (n : ℕ)
    (accept : List Q → Prop) (R : EightVector) :
    (∃ m ≤ n, ∃ tr : Survey Q m, Protects S T d Set.univ V err tr accept R) ↔
    ∃ qs : List Q, qs.length ≤ n ∧ qs.Nodup ∧ accept qs ∧ Budget A (goals T d) err qs R := by
  simp only [unrestricted hc]
  exact fresh_frontier (broad hs ht d) he accept n R

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.truth_eq
#print axioms Kasumi.Impact.Port.Adaptive.transfer
#print axioms Kasumi.Impact.Port.Adaptive.unrestricted
#print axioms Kasumi.Impact.Port.Adaptive.physical_frontier
