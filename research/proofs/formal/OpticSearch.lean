import OpticTrial

/-! Doubling and binary search find the first optimum without a degree cap or an approximate root. The alias walk evaluates all neighboring coefficients exactly. -/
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
variable (h : Trial a N b δ τ R v)

def divide (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,L => if ok L then L else L+1
  | j+1,L =>
    let z := L+2^j
    if ok z then divide ok j L else divide ok j z

theorem divide_exact {ok : ℕ → Bool} {d L : ℕ} (h : ∀ j, N≤j → (ok j=true ↔ k≤j))
    (hN : N≤L) (hl : L≤k) (hr : k≤L+2^d) : divide ok d L=k := by
  induction d generalizing L with
  | zero =>
    rw [divide]
    rw [pow_zero] at hr
    split
    · exact hl.antisymm ((h L hN).mp ‹_›)
    have he := (h L hN).not.mp ‹_›
    omega
  | succ d ih =>
    rw [divide]
    rw [pow_succ] at hr
    have ht := h (L+2^d) (by omega)
    split
    · exact ih hN hl (ht.mp ‹_›)
    have he := ht.not.mp ‹_›
    exact ih (by omega) (by omega) (by omega)

def quickTest (N : ℕ) (b δ τ R : ℚ) (J : ℕ) : Held (ℕ → Bool) :=
  let A := aliases N (J+1)
  ⟨fun j => decide (R≤32*τ*heatGap N b (δ*(4*(A.get j:ℚ)/(A.get (j+1):ℚ)))),J+1⟩

theorem rule (hn : 0<N) (b δ τ R : ℚ) (J : ℕ) :
    (quickTest N b δ τ R J).get=test N b δ τ R := by
  simp only [quickTest,aliases_eq hn];rfl

def double (N : ℕ) (b δ τ R : ℚ) (j : ℕ) :=
  let J := N+2^j
  (quickTest N b δ τ R J).get J

include h
theorem from_first (hc : First N (percent a v) k) (j : ℕ) (hj : N≤j) :
    test N b δ τ R j=true ↔ k≤j := by
  rw [test_exact h hj]
  exact ⟨fun he => not_lt.mp (fun hx => not_le.mpr (hc.past j hj hx) he),
    fun he => hc.reached.trans (by exact_mod_cast later h.order hc.start he)⟩

theorem end_double : ∃ j, double N b δ τ R j=true := by
  have hn : 0<N := lt_of_lt_of_le (by decide : (0:ℕ)<2) h.order
  obtain ⟨hx,hy⟩ := relative_width h.left h.right
  obtain ⟨k,hk⟩ := selected hn hx hy
  have hh : k<2^k := Nat.lt_two_pow_self
  exact ⟨k,by rw [double,rule hn,from_first h hk _ (by omega)];omega⟩

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.divide_exact
#print axioms Kasumi.Buried.Moment.Higher.Optic.rule
#print axioms Kasumi.Buried.Moment.Higher.Optic.from_first
#print axioms Kasumi.Buried.Moment.Higher.Optic.end_double
