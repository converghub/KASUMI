import ImpactGridBoxSlope

/-!
Iteration attenuation is obtained by multiplying the divided-difference enclosure by
the gap. Within the recorded sweep range its upper endpoint stays strictly negative
at every precision.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def attenuation (p : ℕ) (T : ℚ) (d : Grid) (ht : 0 < T) :=
  neg (Bracket.div (mul (correction p d.j (step T d)) (secant p T d))
    (released p T) (Or.inl (released_pos p ht)))

theorem elapsed_release (T : ℚ) (d : Grid) :
    release 1 (Relax.grid 0 (meshStep T d.n) d.n) = 1-Real.exp (-2*(T:ℝ)) := by
  rw [last_step d.steps,release,square_decay,one_pow,one_mul]

theorem real_drop {h : ℝ} (hh : 0 < h) (n j : ℕ) :
    unfinished 1 h n j = -(Relax.fraction h ^ (j+1) *
      divided (Relax.factor h (eps h j)) (1/(1+h)) (2*n)) := by
  have hg : Relax.fraction h ^ (j+1) = Relax.factor h (eps h j) - 1/(1+h) := by
    rw [fractional hh,add_sub_cancel_left]
  rw [unfinished,be_square,stop_square,hg,difference,neg_sub]

theorem attenuation_holds (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Holds (attenuation p T d ht) (damping (meshStep T d.n) d.n d.j) := by
  have h := correction_holds p d.j (step_pos ht d)
  rw [cast_step] at h
  rw [damping,elapsed_release,real_drop (cast_pos ht d),neg_div]
  exact neg_holds (div_holds (mul_holds h (secant_holds p ht hu d)) (released_holds p ht hu) _)

theorem ordered {A : Box} {x : ℝ} (h : Holds A x) : A.lo ≤ A.hi :=
  Rat.cast_le.mp (h.1.trans h.2)

theorem mul_ends {A B : Box} (ha : 0 ≤ A.lo) (hb : 0 ≤ B.lo)
    (hu : A.lo ≤ A.hi) (hv : B.lo ≤ B.hi) :
    mul A B = ⟨A.lo*B.lo,A.hi*B.hi⟩ := by
  have hy := ha.trans hu
  have hx := hb.trans hv
  rw [mul,min_eq_left (mul_le_mul_of_nonneg_left hv ha),
    min_eq_left (mul_le_mul_of_nonneg_left hv hy),min_eq_left (mul_le_mul_of_nonneg_right hu hb),
    max_eq_right (mul_le_mul_of_nonneg_left hv ha),
    max_eq_right (mul_le_mul_of_nonneg_left hv hy),max_eq_right (mul_le_mul_of_nonneg_right hu hx)]

theorem div_ends {A B : Box} (ha : 0 ≤ A.lo) (hb : 0 < B.lo)
    (hu : A.lo ≤ A.hi) (hv : B.lo ≤ B.hi) (h : Away B) :
    Bracket.div A B h = ⟨A.lo/B.hi,A.hi/B.lo⟩ := by
  rw [Bracket.div,mul_ends ha (inv_nonneg.mpr (hb.le.trans hv)) hu (inv_anti₀ hb hv),
    inv,div_eq_mul_inv,div_eq_mul_inv]

theorem attenuation_formula (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid)
    (hj : d.j ≤ 32) :
    let g := retained (step T d)^(d.j+1)
    let y := secant p T d
    let z := released p T
    attenuation p T d ht = ⟨-(g*y.hi/z.lo),-(g*y.lo/z.hi)⟩ := by
  intro g y z
  have hg : 0 < g := pow_pos (retained_range (step_pos ht d)).1 _
  have hp := secant_positive p ht hu d
  have hs := ordered (secant_holds p ht hu d)
  rw [attenuation,correction,if_pos hj,mul_ends (A:=point g) hg.le hp.le le_rfl hs,
    div_ends (mul_nonneg hg.le hp.le) (released_pos p ht)
      (mul_le_mul_of_nonneg_left hs hg.le) (ordered (released_holds p ht hu))]
  rfl

theorem attenuation_negative (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid)
    (hj : d.j ≤ 32) : (attenuation p T d ht).hi < 0 := by
  rw [attenuation_formula p ht hu d hj]
  exact neg_neg_of_pos (div_pos (mul_pos (pow_pos (retained_range (step_pos ht d)).1 _)
    (secant_positive p ht hu d)) ((released_pos p ht).trans_le (ordered (released_holds p ht hu))))

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.elapsed_release
#print axioms Kasumi.Impact.Port.GridBox.real_drop
#print axioms Kasumi.Impact.Port.GridBox.attenuation_holds
#print axioms Kasumi.Impact.Port.GridBox.ordered
#print axioms Kasumi.Impact.Port.GridBox.mul_ends
#print axioms Kasumi.Impact.Port.GridBox.div_ends
#print axioms Kasumi.Impact.Port.GridBox.attenuation_formula
#print axioms Kasumi.Impact.Port.GridBox.attenuation_negative
