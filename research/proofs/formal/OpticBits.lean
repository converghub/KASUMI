import OpticDyadic

/-! Find the minimum error-budget exponent for the best possible finite normalized power network by logarithmically many certified scalar decisions. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}

def EventuallyOn (P : ℕ → Bool) := ∃ l, P (2^l)=true
def minimal (P : ℕ → Bool) (he : EventuallyOn P) : ℕ := divide P (Nat.find he) 0

theorem stop {P : ℕ → Bool} (ha : ∃ j, ∀ l, P l=true ↔ j≤l) : EventuallyOn P := by
  obtain ⟨j,hj⟩ := ha
  exact ⟨j,(hj _).mpr Nat.lt_two_pow_self.le⟩

theorem minimum {P : ℕ → Bool} (ha : ∃ j, ∀ l, P l=true ↔ j≤l) (he : EventuallyOn P)
    (l : ℕ) : P l=true ↔ minimal P he≤l := by
  obtain ⟨j,hj⟩ := ha
  have hu := (hj _).mp (Nat.find_spec he)
  rw [minimal,divide_exact (fun i (_ : 0≤ i) => hj i) le_rfl (Nat.zero_le j) (by omega)]
  exact hj l

def precisionTest (i : ℕ) (j : ℕ) := goes I R₀ i (quantum j)

theorem useful (hv : valid I R₀=true) :
    I.n+2≤picked I R₀ hv := by
  obtain ⟨_,h⟩ := applies I R₀ hv
  exact (choice h (reachable I R₀ hv)).start

theorem can_stop (hv : valid I R₀=true) (hi : I.n+2≤ i) :
    EventuallyOn (precisionTest I R₀ i) := by
  obtain ⟨_,h⟩ := applies I R₀ hv
  exact stop (precision h hi)

def bits (hv : valid I R₀=true) (i : ℕ) (hi : I.n+2≤ i) :=
  minimal (precisionTest I R₀ i) (can_stop I R₀ hv hi)
def most (hv : valid I R₀=true) := bits I R₀ hv (picked I R₀ hv) (useful I R₀ hv)
def spec : Option (ℕ × ℕ) :=
  if hv : valid I R₀=true then some (picked I R₀ hv, most I R₀ hv) else none

theorem all_bits (hv : valid I R₀=true) (i : ℕ) (hi : I.n+2≤ i) (j : ℕ) :
    goes I R₀ i (quantum j)=true ↔ bits I R₀ hv i hi≤j := by
  obtain ⟨_,h⟩ := applies I R₀ hv
  exact minimum (P:=precisionTest I R₀ i) (precision h hi) _ _

theorem best_bits (hv : valid I R₀=true) (j : ℕ) :
    anyBank (domain I (of_decide_eq_true hv).1) (I.n+2) (quantum j) I.time R₀ ↔ most I R₀ hv≤j := by
  obtain ⟨_,_,c,hc⟩ := ready_ask I R₀ (of_decide_eq_true hv).1 (picked I R₀ hv)
    le_rfl (quantum_pos j).le
  rw [←can_any I R₀ hv (quantum_pos j).le hc,most,←all_bits]
  simp [goes,hc]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.stop
#print axioms Kasumi.Buried.Moment.Higher.Optic.minimum
#print axioms Kasumi.Buried.Moment.Higher.Optic.useful
#print axioms Kasumi.Buried.Moment.Higher.Optic.can_stop
#print axioms Kasumi.Buried.Moment.Higher.Optic.all_bits
#print axioms Kasumi.Buried.Moment.Higher.Optic.best_bits
