import FiniteWidthGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Elementary bounds for the spacing of trigonometric nodes, obtained from the mean value theorem. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem sine_chords (hx : 0<x) (h : x≤y) (hy : y≤π) :
    cos y*(y-x)≤sin y-sin x ∧ sin y-sin x≤cos x*(y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
    (fun c _ => hasDerivAt_sin c)
  rw [←(eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right
    (cos_le_cos_of_nonneg_of_le_pi (hx.trans hc.1).le hy hc.2.le) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right
      (cos_le_cos_of_nonneg_of_le_pi hx.le (hc.2.le.trans hy) hc.1.le) (sub_nonneg.mpr h.le)⟩

theorem sine_beginning (hx : 0<x) (h : x≤π) :
    cos x*x≤sin x ∧ sin x≤x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope sin cos hx continuous_sin.continuousOn
    (fun c _ => hasDerivAt_sin c)
  rw [sin_zero,sub_zero,sub_zero] at he
  rw [←(eq_div_iff hx.ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (cos_le_cos_of_nonneg_of_le_pi hc.1.le h hc.2.le) hx.le,
    mul_le_of_le_one_left hx.le (cos_le_one _)⟩

theorem sine_ratio (hx : 0<x) (h : x≤y) (hy : y≤π) :
    sin y*x≤sin x*y := by
  have hc := mul_le_mul_of_nonneg_right (sine_chords hx h hy).2 hx.le
  have hs := mul_le_mul_of_nonneg_right (sine_beginning hx (h.trans hy)).1 (sub_nonneg.mpr h)
  linarith only [hc,hs]

theorem pi_cap : π≤4 := by
  have hh := (sine_beginning (by positivity : 0<π/4) (by linarith [pi_pos])).1
  rw [cos_pi_div_four,sin_pi_div_four] at hh
  have hs : 0<√2/2 := by positivity
  have h₁ := le_of_mul_le_mul_left (show √2/2*(π/4)≤√2/2*1 by simpa using hh) hs
  linarith

theorem two_chord (hn : 2≤n) (hx : 0<x) (h : x≤π) :
    2*sin x ≤ n*sin (2*x/n) := by
  have h₂ : (2:ℝ)≤n := by exact_mod_cast hn
  have hc := sine_ratio (by positivity : 0<2*x/n)
    ((div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
       (by nlinarith only [hx,h₂])) h
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<n)] at hc
  apply le_of_mul_le_mul_right _ hx
  linarith only [hc]

theorem symmetric_floor (h₁ : 0≤x) (h₂ : x≤y) (h₃ : y≤π-x) : sin x≤sin y := by
  rcases le_total y (π/2) with hy|hy
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy h₂
  rw [←sin_pi_sub y]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith only [hy]) (by linarith only [h₃])

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sine_chords
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sine_beginning
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sine_ratio
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.pi_cap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.two_chord
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.symmetric_floor
