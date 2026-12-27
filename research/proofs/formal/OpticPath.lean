import OpticReflect

/-! Reflected rows of the walk, scaled by 4^k. The left and right boundary rules include their doubled neighbors. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

def U (N k i : ℕ) := (weightAt N k i:ℝ)
def inner (f : ℕ → ℝ) (c : ℝ) (l i r : ℕ) := c*f l+2*f i+(2-c)*f r
def leftMass (i : ℕ) : ℝ := if i=0 then 0 else 1
def rightMass (N j : ℕ) : ℝ := if j=N then 0 else 1

theorem middle (N k : ℕ) (hi : 0< i) :
    U N (k+1) i=U N k (i-1)+2*U N k i+U N k (i+1) := by
  unfold U
  rw [twice,Nat.cast_sub hi]
  push_cast;ring

theorem first (N k : ℕ) :
    U N (k+1) 0=2*U N k 0+2*U N k 1 := by
  unfold U
  rw [twice]
  push_cast
  rw [minus N k 1];ring

theorem last (hn : 0<N) (k : ℕ) :
    U N (k+1) N=2*U N k (N-1)+2*U N k N := by
  rw [middle N k hn]
  have he : U N k (N+1)=U N k (N-1) := by
    rw [U,U,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn,Nat.cast_one,mirror]
  rw [he];ring

theorem lower_row (k i N : ℕ) :
    U N (k+1) i=inner (U N k) (leftMass i) (i-1) i (i+1) := by
  by_cases hi : i=0
  · rw [hi,first];simp [inner,leftMass]
  rw [middle N k (Nat.pos_of_ne_zero hi)]
  simp [inner,leftMass,hi];ring

theorem upper_row (hj : 0<j) (hj' : j≤N) (k : ℕ) :
    U N (k+1) j=inner (U N k) (rightMass N j) (min (j+1) N) j (j-1) := by
  rcases hj'.eq_or_lt with h|h
  · subst j
    rw [last hj];simp [inner,rightMass];ring
  rw [middle N k hj,min_eq_left (by omega)]
  simp [inner,rightMass,h.ne];ring

theorem nonneg (N k i : ℕ) : 0≤U N k i := Nat.cast_nonneg _
theorem antipode (N k : ℕ) : U N k N=(coefficient N k:ℝ) := by rw [U,target]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.middle
#print axioms Kasumi.Buried.Moment.Higher.Optic.first
#print axioms Kasumi.Buried.Moment.Higher.Optic.last
#print axioms Kasumi.Buried.Moment.Higher.Optic.lower_row
#print axioms Kasumi.Buried.Moment.Higher.Optic.upper_row
#print axioms Kasumi.Buried.Moment.Higher.Optic.nonneg
#print axioms Kasumi.Buried.Moment.Higher.Optic.antipode
