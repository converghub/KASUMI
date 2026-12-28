import Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A closed n by w grid. Row coordinate first. Positive directions point
to increasing indices. A terminal self-loop contributes to neither the
cut nor the divergence; this keeps the two face arrays rectangular. -/
noncomputable section
namespace Kasumi.Grid
abbrev Cell (n w : ℕ) := Fin n × Fin w
abbrev Face (n w : ℕ) := Cell n w ⊕ Cell n w

def next {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

def mesh (n w : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Net (Cell n w) (Face n w) where
  src := Sum.elim id id
  dst := Sum.elim (fun p => (p.1, next p.2)) (fun p => (next p.1, p.2))
  cap := Sum.elim (fun _ => x) (fun _ => y)
  nonneg := by rintro (p|p); exact hx; exact hy

def slab (n w m : ℕ) : Finset (Cell n w) :=
  Finset.univ.filter (fun p => p.2.val < m)

def rect (n w a b : ℕ) : Finset (Cell n w) :=
  Finset.univ.filter (fun p => p.1.val < a ∧ p.2.val < b)

@[simp] theorem mem_slab {n w m : ℕ} {p : Cell n w} :
    p ∈ slab n w m ↔ p.2.val < m := by simp [slab]
@[simp] theorem mem_rect {n w a b : ℕ} {p : Cell n w} :
    p ∈ rect n w a b ↔ p.1.val < a ∧ p.2.val < b := by simp [rect]

theorem cut_split {n w : ℕ} {x y : ℝ} {hx : 0 ≤ x} {hy : 0 ≤ y}
    (B : Finset (Cell n w)) :
    cut (mesh n w x y hx hy) B =
       (∑ i : Fin n, ∑ j : Fin w,
         if ((i,j) ∈ B ↔ (i,next j) ∈ B) then (0 : ℝ) else x) +
       (∑ j : Fin w, ∑ i : Fin n,
         if ((i,j) ∈ B ↔ (next i,j) ∈ B) then (0 : ℝ) else y) := by
  unfold cut
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_comm

end Kasumi.Grid
