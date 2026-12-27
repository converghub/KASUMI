import PressureScanJoint

/-! The sharp scalar modulus also solves the joint minimax problem for one complete coarse FV calculation, including its three signed numerical errors. -/
namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
open BuriedFV
open SlipShock (I)
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {H : List ℝ} {A : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hn : 2 ≤ N) (hs : 0 ≤ s) (w : Schedule a H)

noncomputable def matched (a : Range) (N : ℕ) (H : List ℝ)
    (E : History a (N-1) → ℝ → ℝ) (B : History a (N-1)) (z : ℝ) :=
  assemble a N H (E B z) ((∑ i, B.internal H.sum i)-(∑ i, B.internal 0 i))
    (changeExact a H.sum)

def robust (a : Range) (N : ℕ) (s ε : ℝ) (H : List ℝ) (K : ℝ)
    (Z : History a (N-1) → ℝ → Components) :=
  ∀ S : Train a, S.points.length=N → ∀ z, |scan D b y α S s N-z| ≤ ε →
    Within K (exactTerms D α L hL b y S H) (Z (history D b y α L hL S (N-1)) z)

include w
theorem lift_estimate (E : History a (N-1) → ℝ → ℝ) (K : ℝ)
    (h : guarantee D b y α L hL H.sum a s ε N K E) :
    robust D b y α L hL a N s ε H K (matched a N H E) := by
  intro S hS z hz
  rw [matched,exact_direct D α L hL b y S w,hS]
  have hg : (∑ i, (history D b y α L hL S (N-1)).internal H.sum i)-
      (∑ i, (history D b y α L hL S (N-1)).internal 0 i) = gross S H.sum :=
    train_increase D α L hL b y S H.sum
  rw [hg,ideal_error]
  exact h S hS _ hz

include hn hs
theorem worst_joint (ha : a.lo < a.hi) (he : 0 ≤ ε) (K : ℝ) :
    (∃ Z, robust D b y α L hL a N s ε H K Z) ↔
      worstRadius (effective a s N ε hs he) N H.sum ≤ K := by
  rw [←minimax_noise D b y α L hL H.sum ha hn (allowed_time w) hs he]
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨fun B z => (Z B z).shock,fun S hS z hz => (hZ S hS z hz).shock⟩
  rintro ⟨E,hE⟩
  exact ⟨_,lift_estimate D b y α L hL w E K hE⟩

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.lift_estimate
#print axioms Kasumi.PressureScan.worst_joint
