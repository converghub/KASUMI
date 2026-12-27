import HigherFeedback

/-! Every positive finite query budget has the very same joint minimax risk. The lower bound holds without a cardinality assumption on the menu. -/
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

theorem adaptive [Finite ι] [Nonempty ι] (ha : a.lo<a.hi) (hn : 2≤N)
    (h : ∀ i, Probe a N (F i)) (he : ∀ i, 0≤e i)
    (ht : ∀ i, 0≤τ i) (hs : Schedule a H) (n : ℕ) :
    (∃ A Z, reliable D₀ g y₀ α L hL a N F τ e H (n+1) r A Z) ↔
      cost a N F (box e) H.sum≤r := by
  rw [←joint D₀ g y₀ α L hL ha hn h (box_noise he) ht hs]
  constructor
  · rintro ⟨A,Z,hz⟩
    exact ⟨_,emulate D₀ g y₀ α L hL hz⟩
  intro hZ
  obtain ⟨i,hi⟩ := one_suffices D₀ g y₀ α L hL ha hn h he
  obtain ⟨Z,hz⟩ := (hi τ ht H hs r).mp hZ
  exact ⟨_,_,repeat_one D₀ g y₀ α L hL i hz⟩

theorem lower (ha : a.lo<a.hi) (hn : 2≤N)
    (h : ∀ i, Probe a N (F i)) (he : ∀ i, 0≤e i)
    (ht : ∀ i, 0≤τ i) (hs : Schedule a H)
    {A : Plan a N ι} {Z : History a (N-1) → List ℝ → Components}
    (hZ : reliable D₀ g y₀ α L hL a N F τ e H n r A Z) :
    cost a N F (box e) H.sum≤r :=
  (joint D₀ g y₀ α L hL ha hn h (box_noise he) ht hs).mp
    ⟨_,emulate D₀ g y₀ α L hL hZ⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.adaptive
#print axioms Kasumi.Buried.Moment.Higher.lower
