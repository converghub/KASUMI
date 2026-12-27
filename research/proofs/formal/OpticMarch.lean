import OpticKernel
import PressureScanMemo

/-! Integer execution. One measured antipodal coefficient per pass over N+1 entries. The proof ties every pass to the binomial formula. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open PressureScan
abbrev Walk (n : ℕ) := Fin (n+1) → ℕ

def beginWalk (N : ℕ) : Walk N := fun i => if i.val=0 then 2*N else 0
def advance (W : Walk N) : Walk N := fun i =>
  let x := W ⟨i.val-1,by omega⟩
  let y := W ⟨min N (i.val+1),by omega⟩
  if i.val=0 then 2*W i+2*y else if i.val=N then 2*x+2*W i else x+2*W i+y

def Located (N k : ℕ) (W : Walk N) := ∀ i : Fin (N+1), (W i:ℝ)=U N k i.val

theorem zero (N : ℕ) : Located N 0 (beginWalk N) := by
  intro i
  rw [U,beginWalk]
  split
  · rename_i he;rw [he,Nat.cast_zero,home]
  rename_i he
  rw [silent (by omega : 0< i.val) (by omega)]

theorem advance_correct (hn : 0<N) {W : Walk N} (h : Located N k W) :
    Located N (k+1) (advance W) := by
  intro i
  unfold advance
  dsimp only
  by_cases he : i.val=0
  · rw [if_pos he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,h,h]
    simp [he,first,min_eq_right (show 1≤N by omega)]
  rw [if_neg he]
  split
  · rename_i hl
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,h,h];simp [hl,last hn]
  rename_i hl
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,h,h,h,middle N k (Nat.pos_of_ne_zero he)]
  simp [min_eq_right (by omega : i.val+1≤N)]

theorem measured {W : Walk N} (h : Located N k W) : W (Fin.last N)=coefficient N k := by
  apply Nat.cast_injective (R:=ℝ)
  rw [h,Fin.val_last,antipode]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.zero
#print axioms Kasumi.Buried.Moment.Higher.Optic.advance_correct
#print axioms Kasumi.Buried.Moment.Higher.Optic.measured
