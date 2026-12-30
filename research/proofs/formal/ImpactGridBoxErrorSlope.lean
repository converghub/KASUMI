import ImpactGridBoxErrorLoss

/-!
The damping numerator uses no division by the power gap. Its width grows at most
quadratically in the panel count and linearly in the sweep count.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def dropSize (p : ℕ) (T : ℚ) (d : Grid) :=
  mul (correction p d.j (step T d)) (secant p T d)

theorem slope_bound (p : ℕ) (ht : 0 < T) (d : Grid) : (secant p T d).hi ≤ 2*d.n := by
  have h := (states_bound p ht d).limit
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

theorem drop_quotient (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    attenuation p T d ht = neg (quotient (dropSize p T d) (released p T)) := by
  have h := step_pos ht d
  have hs := (correction_bounds p d.j h).1
  have hg := ordered (correction_holds p d.j h)
  have hp := (secant_positive p ht hu d).le
  have hy := ordered (secant_holds p ht hu d)
  have hw := ordered (mul_holds (correction_holds p d.j h) (secant_holds p ht hu d))
  have hl : 0 ≤ (dropSize p T d).lo := by
    rw [dropSize,mul_ends hs hp hg hy]
    exact mul_nonneg hs hp
  unfold dropSize at hl
  rw [attenuation,div_ends hl (released_pos p ht) hw (ordered (released_holds p ht hu))]
  rfl

theorem drop_product {A B : Box} {n : ℚ} (hl : 0 ≤ A.lo) (hs : 0 ≤ B.lo)
    (ha : A.lo ≤ A.hi) (hb : B.lo ≤ B.hi) (hu : A.hi ≤ 1) (hn : B.hi ≤ n) :
    width (mul A B) ≤ width B + n*width A := by
  rw [mul_ends hl hs ha hb]
  have h₁ := mul_le_of_le_one_left (sub_nonneg.mpr hb) (ha.trans hu)
  have h₂ := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr ha)
  simp only [width]
  linarith only [h₁,h₂]

theorem drop_control (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (dropSize p T d) ≤ trajectoryScale d * roundoff p := by
  have h := step_pos ht d
  obtain ⟨ha,hb⟩ := correction_bounds p d.j h
  have hm := drop_product ha (secant_positive p ht hu d).le
    (ordered (correction_holds p d.j h)) (ordered (secant_holds p ht hu d))
    (hb.trans (retained_range h).2.le) (slope_bound p ht d)
  have hw : width (correction p d.j (step T d)) ≤ ((d.j:ℚ)+1) * roundoff p :=
    (correction_control p d.j h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (roundoff_pos p).le)
  refine hm.trans ((add_le_add (slope_control p ht d)
    (mul_le_mul_of_nonneg_left hw (by positivity))).trans (le_of_eq ?_))
  unfold trajectoryScale
  ring

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.slope_bound
#print axioms Kasumi.Impact.Port.GridBox.drop_quotient
#print axioms Kasumi.Impact.Port.GridBox.drop_product
#print axioms Kasumi.Impact.Port.GridBox.drop_control
