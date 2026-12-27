import FiniteWidthSpacing

/-! Uniform separation of the extrema. Only the two outermost half-intervals can be narrower than the working width. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem cosine_gap (x y : ℝ) :
    (1-cos y)/2-(1-cos x)/2=sin ((y+x)/2)*sin ((y-x)/2) := by
  have h := cos_sub_cos y x
  linarith only [h]

theorem whole_gap (n i : ℕ) :
    gate n (i+1)-gate n i=sin ((4*i+2)*pitch n)*sin (2*pitch n) := by
  rw [gate,gate,cosine_gap,pitch_angle,pitch_angle]
  push_cast
  ring_nf

theorem gap_first (hi : i<n) :
    gate n 1≤gate n (i+1)-gate n i := by
  have hn : 1≤n := by omega
  have hi' : (i:ℝ)+1≤n := by exact_mod_cast hi
  have hx := pitch_pos hn
  have hh := pitch_mul hn
  have h₁ : 2*pitch n≤(4*i+2)*pitch n := by
    nlinarith only [Nat.cast_nonneg (α:=ℝ) i,hx]
  have h₂ : (4*i+2)*pitch n≤π-2*pitch n := by
    nlinarith only [hi',hx,hh]
  rw [sine_square,whole_gap,pow_two]
  exact mul_le_mul_of_nonneg_right (symmetric_floor (by positivity) h₁ h₂)
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith only [h₁,h₂,hx]))

theorem first_half (n i : ℕ) :
    hollow n i-gate n i=sin ((4*i+1)*pitch n)*sin (pitch n) := by
  rw [hollow,gate,cosine_gap,pitch_angle,pitch_angle]
  ring_nf

theorem second_half (n i : ℕ) :
    gate n (i+1)-hollow n i=sin ((4*i+3)*pitch n)*sin (pitch n) := by
  rw [gate,hollow,cosine_gap,pitch_angle,pitch_angle]
  push_cast
  ring_nf

theorem inner_floor (hn : 2≤n) (hx : 3*pitch n≤x) (hy : x≤π-3*pitch n) :
    (4:ℝ)/3 < (n:ℝ)^2*(sin x*sin (pitch n)) := by
  have hp := pitch_pos (n:=n) (by omega)
  apply (inner_lower hn).trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (symmetric_floor (by positivity) hx hy)
    (sin_nonneg_of_nonneg_of_le_pi hp.le (by linarith only [hx,hy,hp]))

theorem first_interval (hi : 0< i) (h : i<n) :
    (4:ℝ)/3 < (n:ℝ)^2*(hollow n i-gate n i) := by
  have hp := pitch_pos (n:=n) (by omega)
  have hi' : (1:ℝ)≤ i := by exact_mod_cast hi
  have h' : (i:ℝ)+1≤n := by exact_mod_cast h
  rw [first_half]
  apply inner_floor (by omega)
  · nlinarith only [hi',hp]
  nlinarith only [h',hp,pitch_mul (n:=n) (by omega)]

theorem second_interval (h : i+1<n) :
    (4:ℝ)/3 < (n:ℝ)^2*(gate n (i+1)-hollow n i) := by
  have hp := pitch_pos (n:=n) (by omega)
  have h' : (i:ℝ)+1+1≤n := by exact_mod_cast h
  rw [second_half]
  apply inner_floor (by omega)
  · nlinarith only [Nat.cast_nonneg (α:=ℝ) i,hp]
  nlinarith only [h',hp,pitch_mul (n:=n) (by omega)]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cosine_gap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.whole_gap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gap_first
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.first_half
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.second_half
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.inner_floor
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.first_interval
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.second_interval
