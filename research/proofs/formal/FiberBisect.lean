import FiberNegative

/-! The same monotone bisection can be run on inconsistent data. In every case it preserves the existence predicate and halves the width. -/
namespace Kasumi.Fiber
open Cut Finset

open PressureScan
variable {n : ℕ} (L : System n) {I : Box ℚ}

def bis (I : Box ℚ) (k : ℕ) := bisect (checkAll L) false k I
def halve (I : Box ℚ) :=
  if moveRight false (checkAll L (mid I)) then (mid I,I.2) else (I.1,mid I)

theorem bis_succ (I : Box ℚ) (k : ℕ) :
    bis L I (k+1) = halve L (bis L I k) := by
  rw [bis,bisect]
  rfl

theorem halves (h : I.1 ≤ I.2) :
    I.1 ≤ (halve L I).1 ∧ (halve L I).1 ≤ (halve L I).2 ∧ (halve L I).2 ≤ I.2 ∧
    width (halve L I) = width I/2 := by
  unfold halve
  split <;> simp only [width,mid] <;> constructor <;> repeat' first | constructor | linarith

theorem preserves (I : Box ℚ) : Solvable L (halve L I) ↔ Solvable L I := by
  have hp := group_exact (↑(mid I):ℝ) (L.map lr)
  rw [group_real,←same_check] at hp
  have hm : (↑(mid I):ℝ)=((I.1:ℝ)+I.2)/2 := by simp [mid]
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨x,?_,hy⟩
    unfold interval halve at hx
    split at hx <;> simp only [interval,Set.mem_Icc] at hx ⊢ <;>
      constructor <;> linarith only [hx.1,hx.2,hm]
  rintro ⟨x,hx,hy⟩
  cases he : checkAll L (mid I) with
  | lt =>
    rw [he] at hp
    rw [halve,he,if_pos (by decide)]
    exact ⟨x,⟨(hp x hy).le,hx.2⟩,hy⟩
  | eq =>
    rw [he] at hp
    rw [halve,he,if_neg (by decide)]
    exact ⟨(↑(mid I):ℝ),⟨by change (I.1:ℝ) ≤ ↑(mid I); linarith only [hm,hx.1,hx.2],le_rfl⟩,hp⟩
  | gt =>
    rw [he] at hp
    rw [halve,he,if_neg (by decide)]
    exact ⟨x,⟨hx.1,(hp x hy).le⟩,hy⟩

theorem invariant (I : Box ℚ) (k : ℕ) :
    Solvable L (bis L I k) ↔ Solvable L I := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bis_succ,preserves,ih]

variable (hi : I.1 ≤ I.2)
include hi
theorem ordered (k : ℕ) : (bis L I k).1 ≤ (bis L I k).2 := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [bis_succ]; exact (halves L ih).2.1

theorem narrows (k : ℕ) : (width (bis L I k):ℝ)=(width I:ℝ)/2^k := by
  induction k with
  | zero => simp [bis,bisect]
  | succ k ih =>
    rw [bis_succ,(halves L (ordered L hi k)).2.2.2,Rat.cast_div,Rat.cast_ofNat,ih,pow_succ]
    ring

end Kasumi.Fiber
#print axioms Kasumi.Fiber.bis_succ
#print axioms Kasumi.Fiber.halves
#print axioms Kasumi.Fiber.preserves
#print axioms Kasumi.Fiber.invariant
#print axioms Kasumi.Fiber.ordered
#print axioms Kasumi.Fiber.narrows
