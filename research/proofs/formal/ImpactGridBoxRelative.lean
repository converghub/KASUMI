import ImpactGridBoxFactored

/-!
A common relative error budget for the two positive terms in the symbolic
coefficient. The potentially tiny sweep power does not occur in the required bit
count.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def dampingScale (T : ℚ) (d : Grid) :=
  (2*d.n:ℚ)*(d.j+1)*10^89 + amplification T

def relativeBits (ε T : ℚ) (d : Grid) := bitsFor (min (ε/3) 1) (dampingScale T d)

theorem dampingScale_pos (ht : 0 < T) (d : Grid) : 0 < dampingScale T d :=
  add_pos_of_nonneg_of_pos (by positivity) (amplification_pos ht)

theorem slope_floor (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    (2*d.n:ℚ)/10^89 ≤ (secant p T d).lo := by
  rw [div_eq_mul_one_div]
  exact le_trans (mul_le_mul_of_nonneg_left (decay_floor (warmed hp) ht hu) (by positivity))
    (le_max_left _ _)

theorem slope_proportional (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (secant p T d) ≤ dampingScale T d * roundoff p * (secant p T d).lo := by
  let n := (2*d.n:ℚ)
  let a := n*(d.j+1)*10^89
  have hn : 0 ≤ n := by unfold n; positivity
  have hr := (roundoff_pos p).le
  have hg : a ≤ dampingScale T d := le_add_of_nonneg_right (amplification_pos ht).le
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self n zero_le_one) hn) (mul_nonneg (by positivity : (0:ℚ) ≤ d.j+1) hr)
  refine (slope_control p ht d).trans (h₁.trans (le_trans (b:=a*roundoff p*(n/10^89)) (le_of_eq ?_) ?_))
  · unfold a
    ring
  exact mul_le_mul (mul_le_mul_of_nonneg_right hg hr) (slope_floor hp ht hu d)
    (by positivity) (mul_nonneg (dampingScale_pos ht d).le hr)

theorem release_proportional (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    width (released p T) ≤ dampingScale T d * roundoff p * (released p T).lo := by
  have h := (roundoff_pos p).le
  have hg : amplification T ≤ dampingScale T d := le_add_of_nonneg_left (by positivity)
  refine (release_control hp ht hu).trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left h ((amplification_release p ht).trans
    (mul_le_mul_of_nonneg_right hg (released_pos p ht).le))

theorem multiplier_relative {ε : ℚ} (hε : 0 < ε) (ht : 0 < T) (hu : T ≤ 100)
    (hp : relativeBits ε T d ≤ p) :
    width (multiplier p T d) ≤ ε * (multiplier p T d).lo := by
  have hx := (bitsFor_min _ _).trans hp
  have hq := bitsFor_spec (lt_min (by positivity : 0 < ε/3) zero_lt_one)
    (dampingScale_pos ht d).le hp
  have ha := (mul_pos (dampingScale_pos ht d) (roundoff_pos p)).le
  have hc := quotient_width (secant_positive p ht hu d).le (released_pos p ht)
    (ordered (released_holds p ht hu)) ha (slope_proportional hx ht hu d)
    (release_proportional hx ht hu d)
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (multiplier_positive p ht hu d).le)
  obtain ⟨hl,hr⟩ := le_min_iff.mp hq
  rw [compound]
  linarith only [hl,mul_le_of_le_one_right ha hr]

theorem factored_relative {ε : ℚ} (hε : 0 < ε) (ht : 0 < T) (hu : T ≤ 100)
    (hp : relativeBits ε T d ≤ p) :
    let s := expanded (factoredDamping p T d)
    Holds s (damping (meshStep T d.n) d.n d.j) ∧ s.hi < 0 ∧ width s ≤ ε * -s.hi :=
  ⟨factored_holds p ht hu d,factored_negative p ht hu d,
    expanded_control (retained_range (step_pos ht d)).1.le (multiplier_relative hε ht hu hp)⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.dampingScale_pos
#print axioms Kasumi.Impact.Port.GridBox.slope_floor
#print axioms Kasumi.Impact.Port.GridBox.slope_proportional
#print axioms Kasumi.Impact.Port.GridBox.release_proportional
#print axioms Kasumi.Impact.Port.GridBox.multiplier_relative
#print axioms Kasumi.Impact.Port.GridBox.factored_relative
