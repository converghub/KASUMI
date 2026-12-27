import PencilRisk
import PressureScanWorst

/-! The reduced test also exactly characterizes simultaneous estimation of all six physical and discretization terms. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {U : Train a → Prop} {t s ε r : ℝ}

open SlipShock (I)
open Balanced

variable (D₀ : ℝ) (w : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0≤L i)

open Kasumi.PressureScan Kasumi.BuriedFV
variable {H : List ℝ}

def uniform (a : Range) (N : ℕ) (s ε : ℝ) (H : List ℝ) (U : Train a → Prop) (r : ℝ)
    (Z : History a (N-1) → ℝ → Components) :=
  ∀ S : Train a, S.points.length=N → U S → ∀ z, |scan D₀ w y α S s N-z|≤ε →
    Within r (exactTerms D₀ α L hL w y S H) (Z (history D₀ w y α L hL S (N-1)) z)

theorem six (g : Schedule a H) :
    (∃ Z, uniform D₀ w y α L hL a N s ε H U r Z) ↔
    (∃ E, reliable D₀ w y α L hL H.sum a s ε N U r E) := by
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨fun B z => (Z B z).shock,fun S hS hU z hz => (hZ S hS hU z hz).shock⟩
  rintro ⟨E,hE⟩
  refine ⟨matched a N H E,?_⟩
  intro S hS hU z hz
  rw [matched,exact_direct D₀ α L hL w y S g,hS]
  have hg : (∑ i, (history D₀ w y α L hL S (N-1)).internal H.sum i)-
      (∑ i, (history D₀ w y α L hL S (N-1)).internal 0 i) = gross S H.sum :=
    train_increase D₀ α L hL w y S H.sum
  rw [hg,ideal_error]
  exact hE S hS hU _ hz

theorem joint (hn : 2≤N) (hk : K<N) (hu : known K U) (g : Schedule a H)
    (hs : 0≤s) (hr : 0≤r) :
    (∃ Z, uniform D₀ w y α L hL a N s ε H U r Z) ↔ passes N K U s ε H.sum r :=
  (six D₀ w y α L hL g).trans (sharp D₀ w y α L hL hn hk hu (allowed_time g) hs hr)

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.six
#print axioms Kasumi.Buried.Moment.Pencil.joint
