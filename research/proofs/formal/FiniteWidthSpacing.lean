import FiniteWidthSine

/-! The first extremal site scales between two and four, and the innermost half-gap is uniformly larger than four thirds, after multiplication by the squared degree. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def pitch (n : ℕ) := π/(4*n)

theorem pitch_pos (hn : 1≤n) : 0<pitch n := by unfold pitch;positivity

theorem pitch_mul (hn : 1≤n) : 4*n*pitch n=π := by
  rw [pitch,mul_div_cancel₀ _ (by positivity)]

theorem pitch_angle (n : ℕ) (x : ℝ) : angle n x = (4*x)*pitch n := by
  unfold angle pitch
  ring

theorem pitch_cap (hn : 1≤n) : pitch n≤π/4 := by
  have hh : (1:ℝ)≤n := by exact_mod_cast hn
  nlinarith only [hh,pitch_pos hn,pitch_mul hn]

theorem sine_square (n : ℕ) : gate n 1=sin (2*pitch n)^2 := by
  rw [gate,pitch_angle,Nat.cast_one,sin_sq_eq_half_sub]
  ring_nf

theorem gate_bounds (hn : 1≤n) : (n:ℝ)^2*gate n 1≤4 := by
  have hx : 0<2*pitch n := by have := pitch_pos hn;positivity
  have hy := (sine_beginning hx (by linarith [pitch_cap hn,pi_pos])).2
  have hz := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ)≤n)
  have hl : 0≤(n:ℝ)*sin (2*pitch n) :=
    mul_nonneg (by positivity)
      (sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [pitch_cap hn,pi_pos]))
  have hm : (n:ℝ)*sin (2*pitch n)≤2 := by linarith [pitch_mul hn,pi_cap]
  rw [sine_square n,←mul_pow]
  nlinarith only [hl,hm]

theorem gate_lower (hn : 2≤n) : 2≤(n:ℝ)^2*gate n 1 := by
  have h₁ := two_chord hn (by positivity : 0<π/4) (by linarith [pi_pos])
  rw [sin_pi_div_four,show 2*(π/4)/(n:ℝ)=2*pitch n by unfold pitch;ring] at h₁
  rw [sine_square n,←mul_pow]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)] at h₂
  linarith only [h₂]

theorem inner_lower (hn : 2≤n) :
    (4:ℝ)/3 < (n:ℝ)^2*(sin (3*pitch n)*sin (pitch n)) := by
  have h₁ := two_chord hn (by positivity : 0<π/8) (by linarith [pi_pos])
  have h₂ := two_chord hn (by positivity : 0<3*π/8) (by linarith [pi_pos])
  rw [show 2*(π/8)/(n:ℝ)=pitch n by unfold pitch;ring] at h₁
  rw [show 2*(3*π/8)/(n:ℝ)=3*pitch n by unfold pitch;ring] at h₂
  have h₃ := mul_le_mul h₂ h₁ (mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])))
    ((mul_nonneg zero_le_two (sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by linarith [pi_pos]))).trans h₂)
  rw [show 3*π/8=π/2-π/8 by ring,sin_pi_div_two_sub] at h₃
  have hs := sin_two_mul (π/8)
  rw [show 2*(π/8)=π/4 by ring,sin_pi_div_four] at hs
  have ht : (4:ℝ)/3 < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  linarith only [h₃,hs,ht]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pitch_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pitch_mul
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pitch_angle
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pitch_cap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sine_square
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gate_bounds
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gate_lower
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.inner_lower
