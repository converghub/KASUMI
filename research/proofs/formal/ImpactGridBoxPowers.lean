import ImpactGridBoxJet

/-!
Three enclosures from a single binary powering scheme. The last is the polynomial
divided difference. A single proof covers coincident and distinct bases.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

structure Powers where
  left : Box
  right : Box
  slope : Box
  deriving DecidableEq

def powers (p n : ℕ) (A B : Box) : Powers :=
  let a := jet false p (base false p A.lo B.lo) n n
  let b := jet true p (base true p A.hi B.hi) n n
  ⟨endpoints p a.x b.x, endpoints p a.y b.y, endpoints p a.d b.d⟩

def allowance (p : ℕ) (A B : Box) := max (width A) (width B) + 4/scale p

structure PowerBounds (n : ℕ) (s : Powers) (x y : ℝ) (w : ℚ) : Prop where
  left : Holds s.left (x^n)
  right : Holds s.right (y^n)
  slope : Holds s.slope (divided x y n)
  nonneg : 0 ≤ s.slope.lo
  limit : s.slope.hi ≤ n
  error : width s.slope ≤ (n:ℚ)*(n-1)*w

variable {p n m l u : ℕ} {x y t cost : ℝ} {A B : Box}

theorem increase (h : PowerBand p 1 l u x cost) (hle : cost ≤ t) :
    PowerBand p 1 l u x t := by
  refine ⟨h.lower,h.upper,h.unit,h.gap.trans ?_⟩
  simpa only [Nat.cast_one,one_mul] using hle

theorem powers_valid (p n : ℕ) (hx : Holds A x) (hy : Holds B y)
    (hl : 0 ≤ A.lo) (hu : A.hi ≤ 1) (hl' : 0 ≤ B.lo) (hu' : B.hi ≤ 1) :
    PowerBounds n (powers p n A B) x y (allowance p A B) := by
  by_cases hn : n = 0
  · subst n
    have hs : (scale p:ℚ) ≠ 0 := (Nat.cast_pos.mpr (scale_pos p)).ne'
    constructor <;> simp [powers,jet,endpoints,divided,Holds,width,div_self hs]
  have hc : (allowance p A B:ℝ) = max (width A:ℝ) (width B:ℝ) + 4 * tick p := by
    rw [allowance,Rat.cast_add,Rat.cast_max,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_ofNat,tick]
    ring
  have h : JetBand p 1 (base false p A.lo B.lo) (base true p A.hi B.hi)
      x y (allowance p A B) := by
    rw [hc]
    exact jet_base (increase (base_band p hx hl hu) (add_le_add_right (le_max_left _ _) _))
      (increase (base_band p hy hl' hu') (add_le_add_right (le_max_right _ _) _)) rfl rfl
  have h' := jet_valid h n n (Nat.pos_of_ne_zero hn) Nat.lt_two_pow_self
  refine ⟨endpoints_holds.mpr ⟨h'.first.lower,h'.first.upper⟩,
    endpoints_holds.mpr ⟨h'.second.lower,h'.second.upper⟩,endpoints_holds.mpr ⟨h'.lo,h'.hi⟩,
    ?_,?_,?_⟩
  · simp only [powers,endpoints]
    positivity
  · apply (Rat.cast_le (K:=ℝ)).mp
    simp only [powers,endpoints,Rat.cast_div,Rat.cast_natCast]
    exact h'.limit
  · apply (Rat.cast_le (K:=ℝ)).mp
    rw [powers,endpoints_width,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,
      Rat.cast_one]
    exact h'.bound

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.increase
#print axioms Kasumi.Impact.Port.GridBox.powers_valid
