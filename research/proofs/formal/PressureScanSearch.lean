import PressureScanExistence

/-! Endpoint roots and rational guesses speed up degenerate data. Every guess must pass the original domain and matrix tests. Failure always falls through to the complete decision. -/
namespace Kasumi.PressureScan
open Cut Finset

open Buried Buried.Hermite

variable (o : Data)

def rootTrial (p : ℚ) :=
  let v := (coefficients (powersQ o).get o.n).get
  (-(∑ i ∈ range o.n, v i*(-p-3)^(o.n-i)))

def guesses (c : ℚ) : List ℚ :=
  let I := limitsQ o
  [c,I.1,I.2,(readQ o 1/o.n+3)^o.n,rootTrial o o.lo,rootTrial o o.hi,⌊c⌋,⌈c⌉]

def probe : List ℚ → Option ℚ
  | [] => none
  | u::us => if candidate o u then some u else probe us

def locate (r : Report) : Fiber.Finding :=
  match probe o (guesses o r.coefficient) with
  | some c => ⟨true,0,(c,c)⟩
  | none => realize o r.rounds

theorem probed {us : List ℚ} {c : ℚ} (ht : probe o us=some c) : candidate o c=true := by
  induction us with
  | nil => contradiction
  | cons x us ih =>
    rw [probe] at ht
    split at ht
    · cases ht
      assumption
    exact ih ht

variable {a : Buried.Range} (h : On o a)
variable (hn : 0 < o.n) (hs : 0 ≤ o.s)
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (h₀ : o.raw 0=4*o.n)

include h hn hs h₀
theorem locate_iff (r : Report) :
    (locate o r).yes=true ↔ ∃ A : Train a, FitsScan D b y α A o.n o.s o.ε (realRow o.raw) := by
  rw [locate]
  split
  · rename_i c hc
    obtain ⟨A,hA,_⟩ := witness_valid o h c hn hs h₀ (probed o hc) D b y α
    exact iff_of_true rfl ⟨A,hA⟩
  exact realizable o h hn (by exact_mod_cast hs) D b y α _ (by simp [realRow,h₀])

theorem locate_inside (r : Report) (hy : (locate o r).yes=true) :
    ∃ A : Train a, FitsScan D b y α A o.n o.s o.ε (realRow o.raw) ∧
       product A ∈ Fiber.interval (locate o r).window := by
  rw [locate] at hy ⊢
  split at hy <;> rename_i he
  · obtain ⟨A,hA,hc⟩ := witness_valid o h _ hn hs h₀ (probed o he) D b y α
    exact ⟨A,hA,by rw [←hc]; exact ⟨le_rfl,le_rfl⟩⟩
  exact realize_window o h hn (by exact_mod_cast hs) D b y α _ (by simp [realRow,h₀]) hy

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.probed
#print axioms Kasumi.PressureScan.locate_iff
#print axioms Kasumi.PressureScan.locate_inside
