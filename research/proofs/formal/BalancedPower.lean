import BalancedNested

/-! The possible gain from variance is paid for by loss of signed Nth moment under a checkable contrast condition. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem chord (hx : 0≤x) (hy : x≤y) (n : ℕ) :
    (n:ℝ)*x^n*(y-x)≤ x*(y^n-x^n) := by
  have h := hx.trans hy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih h,
      mul_nonneg (show 0≤(n:ℝ)*x^n by positivity) (sq_nonneg (y-x))]

variable {c : Range}
theorem width_cost (h : span c≤span b) (N : ℕ) :
    N*amplitude c N*(span b-span c)≤span c*(amplitude b N-amplitude c N) := by
  have hc : 0≤span c/2 := by unfold span;linarith only [c.valid]
  have hh : span c/2≤span b/2 := by linarith only [h]
  have ht := mul_le_mul_of_nonneg_left (chord hc hh N) (by positivity : 0≤8*(N:ℝ))
  unfold amplitude
  linarith only [ht]

theorem square_cost (h : span c≤span b) (N : ℕ) :
    N*amplitude c N*(span b^2/2-span c^2/2)≤span b^2*(amplitude b N-amplitude c N) := by
  have hc : 0≤span c := by unfold span;linarith only [c.valid]
  have hb := hc.trans h
  have ha := sub_nonneg.mpr (amplitude_mono h N)
  have ht := mul_le_mul_of_nonneg_right (width_cost h N) (add_nonneg hb hc)
  have hs : span c*(span b+span c)≤2*span b^2 := by
    have hv := mul_le_mul h (add_le_add le_rfl h) (add_nonneg hb hc) hb
    linarith only [hv]
  linarith only [ht,mul_le_mul_of_nonneg_right hs ha]

def resolved (a b : Range) (N : ℕ) :=
  ((N:ℝ)+2)*span b^2*pole (N+2) a.lo≤2*N*pole N b.hi

theorem pole_pos (i : ℕ) (hx : 1<x) : 0<pole i x := by
  unfold pole;positivity

theorem compensated (hn : 2≤N) (h : span c≤span b) (hr : resolved a b N) :
    coefficient N c (span b^2/2)*pole (N+2) a.lo≤
      (amplitude b N-amplitude c N)*pole N b.hi := by
  have hv := (pole_pos (N+2) a.strong).le
  have h₁ := mul_le_mul_of_nonneg_right (square_cost h N)
    (show 0≤((N:ℝ)+2)*pole (N+2) a.lo by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (amplitude_mono h N))
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*(N:ℝ))
  unfold coefficient
  linarith only [h₁,h₂]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.chord
#print axioms Kasumi.Buried.Moment.Balanced.width_cost
#print axioms Kasumi.Buried.Moment.Balanced.square_cost
#print axioms Kasumi.Buried.Moment.Balanced.pole_pos
#print axioms Kasumi.Buried.Moment.Balanced.compensated
