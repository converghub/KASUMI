import CutRay

namespace Kasumi.Cut
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

abbrev Box (F : Type*) := F × F
def mid (I : Box F) := (I.1+I.2)/2
def moveRight (upper : Bool) : Ordering → Bool
  | .lt => true
  | .gt => false
  | .eq => upper

def bisect (W : F → Ordering) (upper : Bool) : ℕ → Box F → Box F
  | 0, I => I
  | k+1, I =>
    let B := bisect W upper k I
    if moveRight upper (W (mid B)) then (mid B,B.2) else (B.1,mid B)

structure Resolves (W : F → Ordering) (I : Box F) (l u : F) : Prop where
  left : I.1 ≤ l
  ordered : l ≤ u
  right : u ≤ I.2
  atPoint : ∀ x, I.1 ≤ x → x ≤ I.2 →
    match W x with
    | .lt => x < l
    | .gt => u < x
    | .eq => l ≤ x ∧ x ≤ u

structure Bracket (I : Box F) (z : F) (k : ℕ) (B : Box F) : Prop where
  left : I.1 ≤ B.1
  lower : B.1 ≤ z
  upper : z ≤ B.2
  right : B.2 ≤ I.2
  width : B.2-B.1=(I.2-I.1)/2^k

variable {W : F → Ordering} {I : Box F} {l u : F} (h : Resolves W I l u)
include h

theorem guided (x : F) (hx : I.1 ≤ x) (hy : x ≤ I.2) (upper : Bool) :
    let z := if upper then u else l
    if moveRight upper (W x) then x ≤ z else z ≤ x := by
  have he := h.atPoint x hx hy
  have hu := h.ordered
  cases hp : W x <;> simp only [hp] at he <;> cases upper <;>
    simp only [moveRight,Bool.false_eq_true,if_true,if_false] <;> linarith

theorem located (k : ℕ) (upper : Bool) :
    Bracket I (if upper then u else l) k (bisect W upper k I) := by
  induction k with
  | zero =>
    rw [bisect]
    refine ⟨le_rfl,?_,?_,le_rfl,by simp⟩
    · split_ifs
      · exact h.left.trans h.ordered
      exact h.left
    split_ifs
    · exact h.right
    exact h.ordered.trans h.right
  | succ k ih =>
    let B := bisect W upper k I
    obtain ⟨h₁,h₂,h₃,h₄,hw⟩ : Bracket I (if upper then u else l) k B := ih
    have hx : B.1 ≤ mid B := by unfold mid; linarith only [h₂,h₃]
    have hy : mid B ≤ B.2 := by unfold mid; linarith only [h₂,h₃]
    have hg := guided h _ (h₁.trans hx) (hy.trans h₄) upper
    rw [bisect]
    change Bracket _ _ _ (if moveRight upper (W (mid B)) then (mid B,B.2) else (B.1,mid B))
    have hd : (I.2-I.1)/2^(k+1) = (B.2-B.1)/2 := by rw [hw,pow_succ]; field_simp
    dsimp only at hg
    by_cases he : moveRight upper (W (mid B)) = true
    · rw [if_pos he] at hg ⊢
      exact ⟨h₁.trans hx,hg,h₃,h₄,by rw [hd]; simp only [mid]; ring⟩
    rw [if_neg he] at hg ⊢
    exact ⟨h₁,h₂,hg,hy.trans h₄,by rw [hd]; simp only [mid]; ring⟩

end Kasumi.Cut
#print axioms Kasumi.Cut.guided
#print axioms Kasumi.Cut.located
