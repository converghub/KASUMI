import RectLaw
import Mathlib.Data.Nat.Sqrt

/-! Closed, unit-capacity grids with n ≤ 2m ≤ w. The critical budgets
are integers. No passage to a continuum limit is needed. -/
noncomputable section
namespace Kasumi.Grid
variable {n w m k p : ℕ} {D : ℝ}

/-- Smallest nonnegative integer whose square is at least 4q. -/
def corner (q : ℕ) : ℕ := if q = 0 then 0 else (4*q-1).sqrt + 1

theorem corner_le {q p : ℕ} : corner q ≤ p ↔ 4*q ≤ p*p := by
  by_cases h : q = 0
  · simp [corner,h]
  rw [corner,if_neg h,Nat.add_one_le_iff,Nat.sqrt_lt]
  omega

private theorem split_size (p : ℕ) : 4 * (p - p/2) * (p/2) + 1 ≥ p*p := by
  have t : p = 2*(p/2) ∨ p = 2*(p/2)+1 := by omega
  rcases t with h|h
  · have u : p - p/2 = p/2 := by omega
    rw [u,show p*p = (2*(p/2))*(2*(p/2)) from congrArg₂ (· * ·) h h]
    linarith
  · have u : p - p/2 = p/2+1 := by omega
    rw [u,show p*p = (2*(p/2)+1)*(2*(p/2)+1) from congrArg₂ (· * ·) h h]
    linarith

def unitGrid (n w : ℕ) := mesh n w 1 1 zero_le_one zero_le_one

/-- Exact minimax error, including all real tolerances. -/
theorem radius_iff (hm : 0 < m) (hw : 2*m ≤ w) (hn : n ≤ 2*m) :
    Can (unitGrid n w) (slab n w m) (fun _ => 0) k D ↔
      ((min n (corner (n*m-k)) : ℕ) : ℝ) ≤ D := by
  unfold unitGrid
  rw [section_iff hm hw zero_le_one zero_le_one le_rfl]
  simp only [Profile,mul_one,mul_zero,add_zero]
  constructor
  · rintro (h|⟨a,b,_,_,hd,h⟩)
    · exact (Nat.cast_le.mpr (min_le_left _ _)).trans h
    have hq : n*m-k ≤ a*b := by omega
    have ham : 4*(a*b) ≤ (a+b)*(a+b) := by
      have hz : 4*((a:ℤ)*b) ≤ ((a:ℤ)+b)*(a+b) := by
        linarith only [sq_nonneg ((a:ℤ)-b)]
      exact_mod_cast hz
    have hq' := corner_le.mpr ((Nat.mul_le_mul_left 4 hq).trans ham)
    have hcast : ((a+b : ℕ) : ℝ) ≤ D := by simpa using h
    exact (Nat.cast_le.mpr ((min_le_right n _).trans hq')).trans hcast
  · intro h
    by_cases hp : n ≤ corner (n*m-k)
    · exact Or.inl (by rwa [min_eq_left hp] at h)
    let p := corner (n*m-k)
    have hpn : p < n := Nat.lt_of_not_ge hp
    have hq : 4*(n*m-k) ≤ p*p := corner_le.mp le_rfl
    have h' : (p : ℝ) ≤ D := by rwa [min_eq_right hpn.le] at h
    refine Or.inr ⟨p-p/2,p/2,by omega,by omega,?_,?_⟩
    · have hh := split_size p
      rw [Nat.mul_assoc] at hh
      omega
    · rw [← Nat.cast_add, Nat.sub_add_cancel (show p/2 ≤ p by omega)]
      exact h'

theorem radius (hm : 0 < m) (hw : 2*m ≤ w) (hn : n ≤ 2*m) (k : ℕ) :
    IsLeast {D | Can (unitGrid n w) (slab n w m) (fun _ => 0) k D}
      ((min n (corner (n*m-k)) : ℕ) : ℝ) :=
  ⟨(radius_iff hm hw hn).mpr le_rfl, fun _ h => (radius_iff hm hw hn).mp h⟩

theorem tolerance_budget (hm : 0 < m) (hw : 2*m ≤ w) (hn : n ≤ 2*m) (hp : p < n) :
    Can (unitGrid n w) (slab n w m) (fun _ => 0) k (p:ℝ) ↔ n*m - p*p/4 ≤ k := by
  rw [radius_iff hm hw hn, Nat.cast_le, min_le_iff, corner_le]
  omega

theorem strict_improvement (hm : 0 < m) (hw : 2*m ≤ w) (hn : n ≤ 2*m) (hn0 : 0 < n) :
    (∃ D : ℝ, D < n ∧ Can (unitGrid n w) (slab n w m) (fun _ => 0) k D) ↔
      n*m - (n-1)*(n-1)/4 ≤ k := by
  rw [← tolerance_budget hm hw hn (show n-1 < n by omega)]
  constructor
  · rintro ⟨D,hD,h⟩
    have hlt := ((radius_iff hm hw hn).mp h).trans_lt hD
    rw [Nat.cast_lt] at hlt
    exact (radius_iff hm hw hn).mpr (Nat.cast_le.mpr (by omega))
  · exact fun h => ⟨_,Nat.cast_lt.mpr (by omega),h⟩

end Kasumi.Grid
#print axioms Kasumi.Grid.corner_le
#print axioms Kasumi.Grid.radius_iff
#print axioms Kasumi.Grid.radius
#print axioms Kasumi.Grid.tolerance_budget
#print axioms Kasumi.Grid.strict_improvement
