import HigherRule

/-! The minimax radius is unaffected by including compression, friction and all three discretization errors in the requested output. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

open Kasumi.PressureScan Kasumi.BuriedFV
variable {τ m : ι → ℝ} {r t : ℝ} {H : List ℝ} {d : History a (N-1)}
variable (D₀ : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def uniform (a : Range) (N : ℕ) (F : ι → Jet) (τ : ι → ℝ) (U : Set (ι → ℝ)) (H : List ℝ)
    (r : ℝ) (Z : History a (N-1) → (ι → ℝ) → Components) :=
  ∀ T : Train a, ∀ d m, record D₀ g y₀ α L hL N F τ U T d m →
    Within r (exactTerms D₀ α L hL g y₀ T H) (Z d m)
def decode (N : ℕ) (H : List ℝ) (E : History a (N-1) → (ι → ℝ) → ℝ)
    (d : History a (N-1)) (m : ι → ℝ) :=
  assemble a N H (E d m) ((∑ i, d.internal H.sum i)-(∑ i, d.internal 0 i)) (changeExact a H.sum)

theorem lift (hs : Schedule a H) {E : History a (N-1) → (ι → ℝ) → ℝ}
    (he : honest D₀ g y₀ α L hL a N F τ U H.sum r E) :
    uniform D₀ g y₀ α L hL a N F τ U H r (decode N H E) := by
  intro T d m hT
  have hh : (∑ i, d.internal H.sum i)-(∑ i, d.internal 0 i)=gross T H.sum := by
    rw [←hT.2.1]
    exact train_increase D₀ α L hL g y₀ T H.sum
  rw [decode,exact_direct D₀ α L hL g y₀ T hs,hT.1,hh,ideal_error]
  exact he _ _ _ hT

theorem joint (ha : a.lo<a.hi) (hn : 2≤N) (h : ∀ i, Probe a N (F i)) (P : Noise U)
    (ht : ∀ i, 0≤τ i) (hs : Schedule a H) :
    (∃ Z, uniform D₀ g y₀ α L hL a N F τ U H r Z) ↔ cost a N F U H.sum≤r := by
  rw [←minimax D₀ g y₀ α L hL ha hn h P ht (allowed_time hs)]
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨fun d m => (Z d m).shock,fun T d m hT => (hZ T d m hT).shock⟩
  rintro ⟨E,hE⟩
  exact ⟨_,lift D₀ g y₀ α L hL hs hE⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.lift
#print axioms Kasumi.Buried.Moment.Higher.joint
