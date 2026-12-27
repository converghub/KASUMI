import PressureExactEndpoint

/-! Rational finite vectors with an optional verified table layer. The finite-index implementation stores arrays so repeated row accesses do not expand recursive arithmetic. -/
namespace Kasumi.PressureExact
open Finset PressureWork

abbrev QVec (I : Type*) := I → ℚ

structure Table (I : Type*) where
  get : QVec I
  count : ℕ

structure Cache (I : Type*) where
  save : QVec I → Table I
  law : ∀ x, (save x).get=x

def direct (I : Type*) : Cache I where
  save x := ⟨x,0⟩
  law _ := rfl

def tabulate (n : ℕ) : Cache (Fin n) where
  save x :=
    let a := Array.ofFn x
    ⟨fun i => a[i.val]'(by rw [Array.size_ofFn]; exact i.isLt),n⟩
  law x := by funext i; simp

variable {I : Type*}

def doubleCache (c : Cache I) : Cache (I ⊕ I) where
  save x :=
    let a := c.save (fstVec x)
    let b := c.save (sndVec x)
    ⟨Sum.elim a.get b.get,a.count+b.count⟩
  law x := by
    simp only [c.law]
    funext i
    cases i <;> rfl

noncomputable def embed (x : QVec I) : Vec I := fun i => x i

theorem embed_at (x : QVec I) (i : I) : embed x i=x i := rfl

theorem embed_zero : embed (0 : QVec I)=0 := by
  funext i
  exact Rat.cast_zero

theorem embed_add (x y : QVec I) : embed (x+y) = embed x + embed y := by
  funext i
  simp [embed]

theorem embed_sub (x y : QVec I) : embed (x-y) = embed x - embed y := by
  funext i
  simp [embed]

theorem embed_smul (a : ℚ) (x : QVec I) : embed (a • x) = (a:ℝ) • embed x := by
  funext i
  simp [embed]

variable [Fintype I]

def innerQ (x y : QVec I) := ∑ i, x i*y i

theorem inner_embed (x y : QVec I) : (innerQ x y:ℝ) = dot I (embed x) (embed y) := by
  rw [innerQ,dot_sum]
  simp [embed]

theorem inner_zero (x : QVec I) : innerQ x x=0 ↔ embed x=0 := by
  constructor
  · intro he
    by_contra hn
    have hx := dot_pos (embed x) hn
    rw [←inner_embed,he,Rat.cast_zero] at hx
    exact (lt_irrefl _ hx)
  intro he
  have hx := inner_embed x x
  rw [he,map_zero] at hx
  exact_mod_cast hx

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.embed_at
#print axioms Kasumi.PressureExact.embed_zero
#print axioms Kasumi.PressureExact.embed_add
#print axioms Kasumi.PressureExact.embed_sub
#print axioms Kasumi.PressureExact.embed_smul
#print axioms Kasumi.PressureExact.inner_embed
#print axioms Kasumi.PressureExact.inner_zero
